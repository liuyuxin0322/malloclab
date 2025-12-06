/*
 * mm.c - 内存分配器实现
 * 
 * 实现方案：显式空闲链表 + 边界标签 + 立即合并
 * 分配策略：首次适配
 * 块结构：使用边界标签（头部+脚部），空闲块包含前后指针
 */

#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <unistd.h>
#include <string.h>

#include "mm.h"
#include "memlib.h"

/*********************************************************
 * 团队信息 - 请修改为你自己的信息
 ********************************************************/
team_t team = {
    /* 团队名 */
    "TJU_CS",
    /* 成员1姓名 */
    "LIU YuXin",
    /* 成员1邮箱 */
    "xinghan830@qq.com",
    /* 成员2姓名（如果没有则留空） */
    "",
    /* 成员2邮箱（如果没有则留空） */
    ""
};

/* 基本常量定义 */
#define WSIZE       4       /* 字大小（字节） */
#define DSIZE       8       /* 双字大小（字节） */
#define CHUNKSIZE  (1<<12)  /* 堆扩展大小：4KB */

#define MAX(x, y) ((x) > (y)? (x) : (y))

/* 将大小和分配位打包到一个字中 */
#define PACK(size, alloc)  ((size) | (alloc))

/* 读写内存中的字 */
#define GET(p)       (*(unsigned int *)(p))
#define PUT(p, val)  (*(unsigned int *)(p) = (val))

/* 从头部/脚部读取大小和分配位 */
#define GET_SIZE(p)  (GET(p) & ~0x7)
#define GET_ALLOC(p) (GET(p) & 0x1)

/* 块指针操作宏 */
#define HDRP(bp)       ((char *)(bp) - WSIZE)
#define FTRP(bp)       ((char *)(bp) + GET_SIZE(HDRP(bp)) - DSIZE)
#define NEXT_BLKP(bp)  ((char *)(bp) + GET_SIZE(HDRP(bp)))
#define PREV_BLKP(bp)  ((char *)(bp) - GET_SIZE((char *)(bp) - DSIZE))

/* 空闲块指针操作（空闲块额外包含两个指针） */
#define GET_PRED(bp)   (*(void **)(bp))
#define GET_SUCC(bp)   (*(void **)((char *)(bp) + WSIZE))
#define SET_PRED(bp, val) (GET_PRED(bp) = (val))
#define SET_SUCC(bp, val) (GET_SUCC(bp) = (val))

/* 全局变量 - 显式空闲链表头指针 */
static void *free_listp = NULL;

/* 私有辅助函数声明 */
static void *extend_heap(size_t words);
static void *coalesce(void *bp);
static void *find_fit(size_t asize);
static void place(void *bp, size_t asize);
static void insert_free_block(void *bp);  /* 注意：这里应该是 void 返回类型 */
static void delete_free_block(void *bp);

/* 
 * mm_init - 初始化内存分配器
 * 成功返回0，失败返回-1
 */
int mm_init(void)
{
    /* 创建初始空堆：序言块 + 结尾块 */
    if ((free_listp = mem_sbrk(4*WSIZE)) == (void *)-1)
        return -1;
    
    /* 设置对齐填充和序言块 */
    PUT(free_listp, 0);                           /* 对齐填充 */
    PUT(free_listp + (1*WSIZE), PACK(DSIZE, 1));  /* 序言头 */
    PUT(free_listp + (2*WSIZE), PACK(DSIZE, 1));  /* 序言尾 */
    PUT(free_listp + (3*WSIZE), PACK(0, 1));      /* 结尾块 */
    
    free_listp += (2*WSIZE);  /* 指向第一个有效块 */
    
    /* 初始堆为空闲链表，插入初始空闲块 */
    if (extend_heap(CHUNKSIZE/WSIZE) == NULL)
        return -1;
    
    return 0;
}

/* 
 * extend_heap - 扩展堆并初始化新空闲块
 * 修正：正确处理返回值
 */
static void *extend_heap(size_t words)
{
    char *bp;
    size_t size;
    
    /* 对齐到偶数个字 */
    size = (words % 2) ? (words + 1) * WSIZE : words * WSIZE;
    if ((bp = mem_sbrk(size)) == (void *)-1)
        return NULL;
    
    /* 初始化空闲块头部和脚部 */
    PUT(HDRP(bp), PACK(size, 0));        /* 空闲块头部 */
    PUT(FTRP(bp), PACK(size, 0));        /* 空闲块脚部 */
    PUT(HDRP(NEXT_BLKP(bp)), PACK(0, 1)); /* 新结尾块 */
    
    /* 合并前面的空闲块（如果有） */
    bp = coalesce(bp);
    
    /* 插入空闲链表并返回块指针 */
    insert_free_block(bp);
    return bp;
}

/* 
 * mm_malloc - 分配至少size字节的内存
 * 返回对齐到8字节的指针
 */
void *mm_malloc(size_t size)
{
    size_t asize;      /* 调整后的块大小 */
    size_t extendsize; /* 需要扩展堆的大小 */
    char *bp;
    
    /* 忽略大小为0的请求 */
    if (size == 0)
        return NULL;
    
    /* 调整块大小，包含开销和对齐 */
    if (size <= DSIZE)
        asize = 2 * DSIZE;  /* 最小块：16字节（头部+脚部+对齐） */
    else
        asize = DSIZE * ((size + DSIZE + (DSIZE-1)) / DSIZE);
    
    /* 在空闲链表中搜索合适的块 */
    if ((bp = find_fit(asize)) != NULL) {
        place(bp, asize);
        return bp;
    }
    
    /* 没有找到合适块，扩展堆 */
    extendsize = MAX(asize, CHUNKSIZE);
    if ((bp = extend_heap(extendsize/WSIZE)) == NULL)
        return NULL;
    
    place(bp, asize);
    return bp;
}

/*
 * find_fit - 在空闲链表中寻找合适块（首次适配）
 */
static void *find_fit(size_t asize)
{
    void *bp;
    
    /* 遍历空闲链表 */
    for (bp = free_listp; bp != NULL; bp = GET_SUCC(bp)) {
        if (GET_SIZE(HDRP(bp)) >= asize) {
            return bp;
        }
    }
    return NULL; /* 没有找到合适块 */
}

/*
 * place - 将分配块放置在空闲块中，必要时分割
 */
static void place(void *bp, size_t asize)
{
    size_t csize = GET_SIZE(HDRP(bp));
    
    /* 从空闲链表中移除该块 */
    delete_free_block(bp);
    
    /* 如果剩余空间足够大，则分割 */
    if ((csize - asize) >= (2*DSIZE)) {
        /* 设置已分配块的头部和脚部 */
        PUT(HDRP(bp), PACK(asize, 1));
        PUT(FTRP(bp), PACK(asize, 1));
        
        /* 创建剩余的空闲块 */
        void *next_bp = NEXT_BLKP(bp);
        PUT(HDRP(next_bp), PACK(csize - asize, 0));
        PUT(FTRP(next_bp), PACK(csize - asize, 0));
        
        /* 将剩余块插入空闲链表 */
        insert_free_block(next_bp);
    } else {
        /* 使用整个块 */
        PUT(HDRP(bp), PACK(csize, 1));
        PUT(FTRP(bp), PACK(csize, 1));
    }
}

/* 
 * mm_free - 释放内存块
 */
void mm_free(void *ptr)
{
    if (ptr == NULL)
        return;
    
    size_t size = GET_SIZE(HDRP(ptr));
    
    /* 标记为空闲 */
    PUT(HDRP(ptr), PACK(size, 0));
    PUT(FTRP(ptr), PACK(size, 0));
    
    /* 合并相邻空闲块 */
    ptr = coalesce(ptr);
    
    /* 插入空闲链表 */
    insert_free_block(ptr);
}

/*
 * coalesce - 合并相邻的空闲块
 */
static void *coalesce(void *bp)
{
    void *prev_bp = PREV_BLKP(bp);
    void *next_bp = NEXT_BLKP(bp);
    
    size_t prev_alloc = GET_ALLOC(FTRP(prev_bp));
    size_t next_alloc = GET_ALLOC(HDRP(next_bp));
    size_t size = GET_SIZE(HDRP(bp));
    
    /* 情况1：前后都已分配，无需合并 */
    if (prev_alloc && next_alloc) {
        return bp;
    }
    
    /* 情况2：前已分配，后空闲 */
    else if (prev_alloc && !next_alloc) {
        delete_free_block(next_bp);
        size += GET_SIZE(HDRP(next_bp));
        PUT(HDRP(bp), PACK(size, 0));
        PUT(FTRP(bp), PACK(size, 0));
    }
    
    /* 情况3：前空闲，后已分配 */
    else if (!prev_alloc && next_alloc) {
        delete_free_block(prev_bp);
        size += GET_SIZE(HDRP(prev_bp));
        PUT(FTRP(bp), PACK(size, 0));
        PUT(HDRP(prev_bp), PACK(size, 0));
        bp = prev_bp;
    }
    
    /* 情况4：前后都空闲 */
    else {
        delete_free_block(prev_bp);
        delete_free_block(next_bp);
        size += GET_SIZE(HDRP(prev_bp)) + GET_SIZE(HDRP(next_bp));
        PUT(HDRP(prev_bp), PACK(size, 0));
        PUT(FTRP(next_bp), PACK(size, 0));
        bp = prev_bp;
    }
    
    return bp;
}

/*
 * insert_free_block - 将空闲块插入链表头部
 * 修正：改为 void 返回类型，与声明一致
 */
static void insert_free_block(void *bp)
{
    /* 设置前驱和后继指针 */
    SET_PRED(bp, NULL);
    SET_SUCC(bp, free_listp);
    
    /* 更新原链表头的前驱指针 */
    if (free_listp != NULL) {
        SET_PRED(free_listp, bp);
    }
    
    /* 更新链表头指针 */
    free_listp = bp;
}

/*
 * delete_free_block - 从空闲链表中删除块
 */
static void delete_free_block(void *bp)
{
    if (bp == NULL) return;
    
    void *pred = GET_PRED(bp);
    void *succ = GET_SUCC(bp);
    
    /* 更新前驱块的后继指针 */
    if (pred != NULL) {
        SET_SUCC(pred, succ);
    } else {
        /* bp是链表头 */
        free_listp = succ;
    }
    
    /* 更新后继块的前驱指针 */
    if (succ != NULL) {
        SET_PRED(succ, pred);
    }
}

/* 
 * mm_realloc - 重新分配内存块
 */
void *mm_realloc(void *ptr, size_t size)
{
    void *oldptr = ptr;
    void *newptr;
    size_t copySize;
    
    /* 特殊情况处理 */
    if (ptr == NULL) {
        return mm_malloc(size);
    }
    
    if (size == 0) {
        mm_free(ptr);
        return NULL;
    }
    
    /* 获取旧块大小 */
    size_t oldsize = GET_SIZE(HDRP(oldptr));
    
    /* 如果当前块足够大，直接返回 */
    if (oldsize >= size + DSIZE) {
        return oldptr;
    }
    
    /* 检查是否可以与后面的空闲块合并 */
    void *next_bp = NEXT_BLKP(oldptr);
    if (!GET_ALLOC(HDRP(next_bp)) && 
        (oldsize + GET_SIZE(HDRP(next_bp))) >= (size + DSIZE)) {
        delete_free_block(next_bp);
        size_t combined_size = oldsize + GET_SIZE(HDRP(next_bp));
        PUT(HDRP(oldptr), PACK(combined_size, 1));
        PUT(FTRP(oldptr), PACK(combined_size, 1));
        return oldptr;
    }
    
    /* 需要分配新块并复制数据 */
    newptr = mm_malloc(size);
    if (newptr == NULL)
        return NULL;
    
    /* 计算需要复制的字节数 */
    copySize = oldsize - DSIZE;  /* 减去头部大小 */
    if (size < copySize)
        copySize = size;
    
    memcpy(newptr, oldptr, copySize);
    mm_free(oldptr);
    
    return newptr;
}

/*
 * mm_check - 堆一致性检查器
 * 返回1表示堆一致，0表示不一致
 */
int mm_check(void)
{
    int errors = 0;
    
    /* 检查1: 空闲链表中的块都标记为空闲 */
    void *bp;
    for (bp = free_listp; bp != NULL; bp = GET_SUCC(bp)) {
        if (GET_ALLOC(HDRP(bp))) {
            printf("错误: 空闲链表中的块 %p 标记为已分配\n", bp);
            errors++;
        }
    }
    
    /* 检查2: 没有相邻的空闲块（应该被合并） */
    for (bp = (char *)mem_heap_lo() + 2*WSIZE; 
         GET_SIZE(HDRP(bp)) > 0; 
         bp = NEXT_BLKP(bp)) {
        void *next_bp = NEXT_BLKP(bp);
        if (!GET_ALLOC(HDRP(bp)) && !GET_ALLOC(HDRP(next_bp))) {
            printf("错误: 相邻的空闲块 %p 和 %p 未被合并\n", bp, next_bp);
            errors++;
        }
    }
    
    /* 检查3: 边界标签一致性 */
    for (bp = (char *)mem_heap_lo() + 2*WSIZE;
         GET_SIZE(HDRP(bp)) > 0;
         bp = NEXT_BLKP(bp)) {
        if (GET(HDRP(bp)) != GET(FTRP(bp))) {
            printf("错误: 块 %p 的头部和脚部不一致\n", bp);
            errors++;
        }
    }
    
    /* 检查4: 堆边界 */
    if (GET((char *)mem_heap_lo() + WSIZE) != PACK(DSIZE, 1)) {
        printf("错误: 序言块头部损坏\n");
        errors++;
    }
    
    if (GET_ALLOC(HDRP((char *)mem_heap_hi() - 3*WSIZE)) != 1) {
        printf("错误: 结尾块损坏\n");
        errors++;
    }
    
    if (errors == 0) {
        printf("堆检查通过: 所有检查项正常\n");
        return 1;
    } else {
        printf("堆检查失败: 发现 %d 个错误\n", errors);
        return 0;
    }
}