/*
 * mm.c - 基于分离空闲链表的高效内存分配器
 * 
 * 使用隐式边界标记和分离适配策略
 * 空闲块按大小分类到不同的链表中
 */

#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <unistd.h>
#include <string.h>

#include "memlib.h"
#include "mm.h"

/* 团队信息 */
team_t team = {
    "TJU Memory Allocator",
    "Student",
    "student@tju.edu.cn",
    "",
    ""
};

/* 基本常数和宏定义 */
#define WSIZE       4       /* 字大小（字节） */
#define DSIZE       8       /* 双字大小（字节） */
#define CHUNKSIZE  (1<<12)  /* 扩展堆时的初始块大小 */

#define MAX(x, y) ((x) > (y)? (x) : (y))

/* 将大小向上舍入到最近的8的倍数 */
#define ALIGN(size) (((size) + (DSIZE-1)) & ~(DSIZE-1))

/* 包大小和已分配位到字中 */
#define PACK(size, alloc)  ((size) | (alloc))

/* 在地址p处读写一个字 */
#define GET(p)       (*(unsigned int *)(p))
#define PUT(p, val)  (*(unsigned int *)(p) = (val))

/* 从地址p处读取大小和已分配位 */
#define GET_SIZE(p)  (GET(p) & ~0x7)
#define GET_ALLOC(p) (GET(p) & 0x1)

/* 给定块指针bp，计算其头部和尾部地址 */
#define HDRP(bp)       ((char *)(bp) - WSIZE)
#define FTRP(bp)       ((char *)(bp) + GET_SIZE(HDRP(bp)) - DSIZE)

/* 给定块指针bp，计算下一个和上一个块的地址 */
#define NEXT_BLKP(bp)  ((char *)(bp) + GET_SIZE(((char *)(bp) - WSIZE)))
#define PREV_BLKP(bp)  ((char *)(bp) - GET_SIZE(((char *)(bp) - DSIZE)))

/* 分离空闲链表相关定义 */
#define SEGLIST_SIZE 12  /* 分离链表数量 */
#define MIN_BLOCK_SIZE 16 /* 最小块大小 */

/* 获取对应大小的链表索引 */
#define GET_SEGLIST_INDEX(size) \
    ((size) <= 32 ? 0 : \
     (size) <= 64 ? 1 : \
     (size) <= 128 ? 2 : \
     (size) <= 256 ? 3 : \
     (size) <= 512 ? 4 : \
     (size) <= 1024 ? 5 : \
     (size) <= 2048 ? 6 : \
     (size) <= 4096 ? 7 : \
     (size) <= 8192 ? 8 : \
     (size) <= 16384 ? 9 : \
     (size) <= 32768 ? 10 : 11)

/* 全局变量 */
static char *heap_listp = NULL;  /* 指向序言块 */
static void *segregated_free_lists[SEGLIST_SIZE] = {NULL};  /* 分离空闲链表 */

/* 函数原型 */
static void *extend_heap(size_t words);
static void *coalesce(void *bp);
static void *find_fit(size_t asize);
static void place(void *bp, size_t asize);
static void add_to_free_list(void *bp);
static void remove_from_free_list(void *bp);
static void print_free_lists(void);

/*
 * mm_init - 初始化内存分配器
 * 成功返回0，失败返回-1
 */
int mm_init(void)
{
    int i;
    
    /* 创建初始的空堆 */
    if ((heap_listp = mem_sbrk(4*WSIZE)) == (void *)-1)
        return -1;
    
    PUT(heap_listp, 0);                             /* 对齐填充 */
    PUT(heap_listp + (1*WSIZE), PACK(DSIZE, 1));    /* 序言头 */
    PUT(heap_listp + (2*WSIZE), PACK(DSIZE, 1));    /* 序言尾 */
    PUT(heap_listp + (3*WSIZE), PACK(0, 1));        /* 结尾块 */
    
    /* 初始化分离空闲链表 */
    for (i = 0; i < SEGLIST_SIZE; i++)
        segregated_free_lists[i] = NULL;
    
    heap_listp += (2*WSIZE);  /* 指向第一个块（序言块之后） */
    
    /* 用空闲块扩展空堆 */
    if (extend_heap(CHUNKSIZE/WSIZE) == NULL)
        return -1;
    
    return 0;
}

/*
 * mm_malloc - 分配指定大小的内存块
 * 总是返回8字节对齐的地址
 */
void *mm_malloc(size_t size)
{
    size_t asize;      /* 调整后的块大小 */
    size_t extendsize; /* 扩展堆的大小 */
    char *bp;
    
    /* 忽略大小为0的请求 */
    if (size == 0)
        return NULL;
    
    /* 调整块大小以包括开销和对齐要求 */
    if (size <= DSIZE)
        asize = 2*DSIZE;  /* 最小块大小 */
    else
        asize = DSIZE * ((size + (DSIZE) + (DSIZE-1)) / DSIZE);
    
    /* 在空闲链表中搜索合适的块 */
    if ((bp = find_fit(asize)) != NULL) {
        place(bp, asize);
        return bp;
    }
    
    /* 没有找到合适的块，扩展堆 */
    extendsize = MAX(asize, CHUNKSIZE);
    if ((bp = extend_heap(extendsize/WSIZE)) == NULL)
        return NULL;
    
    place(bp, asize);
    return bp;
}

/*
 * mm_free - 释放之前分配的块
 */
void mm_free(void *bp)
{
    size_t size = GET_SIZE(HDRP(bp));
    
    /* 标记块为空闲 */
    PUT(HDRP(bp), PACK(size, 0));
    PUT(FTRP(bp), PACK(size, 0));
    
    /* 添加到空闲链表 */
    add_to_free_list(bp);
    
    /* 尝试合并相邻的空闲块 */
    coalesce(bp);
}

/*
 * mm_realloc - 重新分配内存块
 * 实现策略：如果可能，原地扩展；否则分配新块并复制数据
 */
void *mm_realloc(void *ptr, size_t size)
{
    void *oldptr = ptr;
    void *newptr;
    size_t copySize;
    size_t asize;
    
    /* 特殊情况处理 */
    if (ptr == NULL)
        return mm_malloc(size);
    
    if (size == 0) {
        mm_free(ptr);
        return NULL;
    }
    
    /* 计算调整后的大小 */
    if (size <= DSIZE)
        asize = 2*DSIZE;
    else
        asize = DSIZE * ((size + (DSIZE) + (DSIZE-1)) / DSIZE);
    
    size_t oldsize = GET_SIZE(HDRP(oldptr));
    
    /* 如果新大小小于等于旧大小，可能可以原地缩小 */
    if (asize <= oldsize) {
        /* 如果剩余空间足够大，可以分割 */
        if (oldsize - asize >= 2*DSIZE) {
            PUT(HDRP(oldptr), PACK(asize, 1));
            PUT(FTRP(oldptr), PACK(asize, 1));
            
            void *new_block = NEXT_BLKP(oldptr);
            PUT(HDRP(new_block), PACK(oldsize - asize, 0));
            PUT(FTRP(new_block), PACK(oldsize - asize, 0));
            
            add_to_free_list(new_block);
            coalesce(new_block);
        }
        return oldptr;
    }
    
    /* 尝试向后合并（与后面的空闲块合并） */
    size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(oldptr)));
    size_t next_size = GET_SIZE(HDRP(NEXT_BLKP(oldptr)));
    
    if (!next_alloc && (oldsize + next_size >= asize)) {
        /* 从空闲链表中移除下一个块 */
        remove_from_free_list(NEXT_BLKP(oldptr));
        
        /* 合并两个块 */
        PUT(HDRP(oldptr), PACK(oldsize + next_size, 1));
        PUT(FTRP(oldptr), PACK(oldsize + next_size, 1));
        
        /* 如果合并后仍有剩余空间，分割 */
        if (oldsize + next_size - asize >= 2*DSIZE) {
            PUT(HDRP(oldptr), PACK(asize, 1));
            PUT(FTRP(oldptr), PACK(asize, 1));
            
            void *new_block = NEXT_BLKP(oldptr);
            PUT(HDRP(new_block), PACK(oldsize + next_size - asize, 0));
            PUT(FTRP(new_block), PACK(oldsize + next_size - asize, 0));
            
            add_to_free_list(new_block);
            coalesce(new_block);
        }
        return oldptr;
    }
    
    /* 尝试向前合并（与前面的空闲块合并） */
    size_t prev_alloc = GET_ALLOC(HDRP(PREV_BLKP(oldptr)));
    size_t prev_size = GET_SIZE(HDRP(PREV_BLKP(oldptr)));
    
    if (!prev_alloc && (prev_size + oldsize >= asize)) {
        void *prev_block = PREV_BLKP(oldptr);
        
        /* 从空闲链表中移除前一个块 */
        remove_from_free_list(prev_block);
        
        /* 将数据前移 */
        memmove(prev_block, oldptr, oldsize - DSIZE);
        
        /* 合并两个块 */
        PUT(HDRP(prev_block), PACK(prev_size + oldsize, 1));
        PUT(FTRP(prev_block), PACK(prev_size + oldsize, 1));
        
        /* 如果合并后仍有剩余空间，分割 */
        if (prev_size + oldsize - asize >= 2*DSIZE) {
            PUT(HDRP(prev_block), PACK(asize, 1));
            PUT(FTRP(prev_block), PACK(asize, 1));
            
            void *new_block = NEXT_BLKP(prev_block);
            PUT(HDRP(new_block), PACK(prev_size + oldsize - asize, 0));
            PUT(FTRP(new_block), PACK(prev_size + oldsize - asize, 0));
            
            add_to_free_list(new_block);
            coalesce(new_block);
        }
        return prev_block;
    }
    
    /* 无法原地扩展，分配新块并复制数据 */
    newptr = mm_malloc(size);
    if (newptr == NULL)
        return NULL;
    
    copySize = oldsize - DSIZE;  /* 排除头部开销 */
    if (size < copySize)
        copySize = size;
    
    memcpy(newptr, oldptr, copySize);
    mm_free(oldptr);
    
    return newptr;
}

/*
 * mm_check - 堆一致性检查器
 * 检查各种一致性条件
 */
int mm_check(void)
{
    int errors = 0;
    char *bp = heap_listp;
    size_t prev_alloc = 1;  /* 序言块是已分配的 */
    
    /* 检查1: 堆边界 */
    if (GET_SIZE(HDRP(heap_listp)) != DSIZE || !GET_ALLOC(HDRP(heap_listp))) {
        printf("错误: 序言块损坏\n");
        errors++;
    }
    
    /* 检查2: 块连续性 */
    while (GET_SIZE(HDRP(bp)) > 0) {
        size_t size = GET_SIZE(HDRP(bp));
        size_t alloc = GET_ALLOC(HDRP(bp));
        
        /* 检查头部和尾部是否匹配 */
        if (GET(HDRP(bp)) != GET(FTRP(bp))) {
            printf("错误: 块在%p处头部/尾部不匹配\n", bp);
            errors++;
        }
        
        /* 检查对齐 */
        if (size % DSIZE != 0) {
            printf("错误: 块在%p处大小未对齐\n", bp);
            errors++;
        }
        
        /* 检查是否有连续的空闲块（应该被合并） */
        if (!alloc && !prev_alloc) {
            printf("错误: 在%p处有相邻的空闲块（应该被合并）\n", bp);
            errors++;
        }
        
        prev_alloc = alloc;
        bp = NEXT_BLKP(bp);
    }
    
    /* 检查结尾块 */
    if (GET_SIZE(HDRP(bp)) != 0 || !GET_ALLOC(HDRP(bp))) {
        printf("错误: 结尾块损坏\n");
        errors++;
    }
    
    /* 检查3: 空闲链表一致性 */
    int i;
    for (i = 0; i < SEGLIST_SIZE; i++) {
        void *current = segregated_free_lists[i];
        while (current != NULL) {
            /* 检查块是否标记为空闲 */
            if (GET_ALLOC(HDRP(current))) {
                printf("错误: 空闲链表中的块在%p处标记为已分配\n", current);
                errors++;
            }
            
            /* 检查下一个指针是否有效 */
            char *next = *((char **)current);
            if (next != NULL && (next < (char *)mem_heap_lo() || next > (char *)mem_heap_hi())) {
                printf("错误: 在%p处的空闲块有无效的next指针\n", current);
                errors++;
            }
            
            current = *((void **)current);
        }
    }
    
    return errors == 0;
}

/*========== 辅助函数 ==========*/

/*
 * extend_heap - 扩展堆并返回新空闲块的指针
 */
static void *extend_heap(size_t words)
{
    char *bp;
    size_t size;
    
    /* 为对齐分配偶数个words */
    size = (words % 2) ? (words+1) * WSIZE : words * WSIZE;
    
    if ((long)(bp = mem_sbrk(size)) == -1)
        return NULL;
    
    /* 初始化空闲块头部/尾部和结尾块 */
    PUT(HDRP(bp), PACK(size, 0));          /* 空闲块头部 */
    PUT(FTRP(bp), PACK(size, 0));          /* 空闲块尾部 */
    PUT(HDRP(NEXT_BLKP(bp)), PACK(0, 1));  /* 新的结尾块 */
    
    /* 合并前面的块（如果是空闲的） */
    return coalesce(bp);
}

/*
 * coalesce - 合并相邻的空闲块
 */
static void *coalesce(void *bp)
{
    size_t prev_alloc = GET_ALLOC(HDRP(PREV_BLKP(bp)));
    size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(bp)));
    size_t size = GET_SIZE(HDRP(bp));
    
    if (prev_alloc && next_alloc) {          /* 情况1: 前后都已分配 */
        add_to_free_list(bp);
        return bp;
    }
    else if (prev_alloc && !next_alloc) {    /* 情况2: 前面已分配，后面空闲 */
        remove_from_free_list(NEXT_BLKP(bp));
        size += GET_SIZE(HDRP(NEXT_BLKP(bp)));
        PUT(HDRP(bp), PACK(size, 0));
        PUT(FTRP(bp), PACK(size, 0));
        add_to_free_list(bp);
    }
    else if (!prev_alloc && next_alloc) {    /* 情况3: 前面空闲，后面已分配 */
        remove_from_free_list(PREV_BLKP(bp));
        size += GET_SIZE(HDRP(PREV_BLKP(bp)));
        PUT(FTRP(bp), PACK(size, 0));
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, 0));
        bp = PREV_BLKP(bp);
        add_to_free_list(bp);
    }
    else {                                   /* 情况4: 前后都空闲 */
        remove_from_free_list(PREV_BLKP(bp));
        remove_from_free_list(NEXT_BLKP(bp));
        size += GET_SIZE(HDRP(PREV_BLKP(bp))) + GET_SIZE(HDRP(NEXT_BLKP(bp)));
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, 0));
        PUT(FTRP(NEXT_BLKP(bp)), PACK(size, 0));
        bp = PREV_BLKP(bp);
        add_to_free_list(bp);
    }
    
    return bp;
}

/*
 * find_fit - 在空闲链表中寻找合适的块
 * 使用首次适配策略
 */
static void *find_fit(size_t asize)
{
    int index = GET_SEGLIST_INDEX(asize);
    
    /* 在当前及更大的链表中搜索 */
    int i;
    for (i = index; i < SEGLIST_SIZE; i++) {
        void *current = segregated_free_lists[i];
        
        while (current != NULL) {
            if (GET_SIZE(HDRP(current)) >= asize)
                return current;
            
            current = *((void **)current);
        }
    }
    
    return NULL;  /* 未找到合适块 */
}

/*
 * place - 在块bp处分配大小为asize的内存
 * 如果剩余空间足够大，分割块
 */
static void place(void *bp, size_t asize)
{
    size_t csize = GET_SIZE(HDRP(bp));
    
    /* 从空闲链表中移除 */
    remove_from_free_list(bp);
    
    if ((csize - asize) >= (2*DSIZE)) {
        /* 分割块 */
        PUT(HDRP(bp), PACK(asize, 1));
        PUT(FTRP(bp), PACK(asize, 1));
        
        void *new_bp = NEXT_BLKP(bp);
        PUT(HDRP(new_bp), PACK(csize - asize, 0));
        PUT(FTRP(new_bp), PACK(csize - asize, 0));
        
        /* 将剩余部分添加到空闲链表 */
        add_to_free_list(new_bp);
        coalesce(new_bp);
    } else {
        /* 分配整个块 */
        PUT(HDRP(bp), PACK(csize, 1));
        PUT(FTRP(bp), PACK(csize, 1));
    }
}

/*
 * add_to_free_list - 将空闲块添加到分离链表中
 */
static void add_to_free_list(void *bp)
{
    size_t size = GET_SIZE(HDRP(bp));
    int index = GET_SEGLIST_INDEX(size);
    
    /* 将bp插入到链表头部 */
    *((void **)bp) = segregated_free_lists[index];
    segregated_free_lists[index] = bp;
}

/*
 * remove_from_free_list - 从分离链表中移除空闲块
 */
static void remove_from_free_list(void *bp)
{
    size_t size = GET_SIZE(HDRP(bp));
    int index = GET_SEGLIST_INDEX(size);
    
    void *current = segregated_free_lists[index];
    void *prev = NULL;
    
    while (current != NULL) {
        if (current == bp) {
            if (prev == NULL) {
                /* 要移除的是链表头 */
                segregated_free_lists[index] = *((void **)current);
            } else {
                *((void **)prev) = *((void **)current);
            }
            return;
        }
        prev = current;
        current = *((void **)current);
    }
}

/*
 * print_free_lists - 打印所有空闲链表（调试用）
 */
static void print_free_lists(void)
{
#ifdef DEBUG
    for (int i = 0; i < SEGLIST_SIZE; i++) {
        printf("链表%d: ", i);
        void *current = segregated_free_lists[i];
        while (current != NULL) {
            printf("[%p: size=%zu] -> ", current, GET_SIZE(HDRP(current)));
            current = *((void **)current);
        }
        printf("NULL\n");
    }
#endif
}