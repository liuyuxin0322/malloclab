/*
 * mm.c - 隐式空闲链表内存分配器
 * 
 * 基于CS:APP教材中的实现，添加了简单的优化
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

/* 基本常数和宏 */
#define WSIZE       4       /* 字大小（字节） */
#define DSIZE       8       /* 双字大小（字节） */
#define CHUNKSIZE  (1<<12)  /* 初始堆大小和扩展堆时的默认大小 */

#define MAX(x, y) ((x) > (y)? (x) : (y))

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

/* 全局变量 */
static char *heap_listp;  /* 指向第一个块 */

/* 函数原型 */
static void *extend_heap(size_t words);
static void *coalesce(void *bp);
static void *find_fit(size_t asize);
static void place(void *bp, size_t asize);

/* 
 * mm_init - 初始化内存分配器
 */
int mm_init(void)
{
    /* 创建初始的空堆 */
    if ((heap_listp = mem_sbrk(4*WSIZE)) == (void *)-1)
        return -1;
    
    PUT(heap_listp, 0);                             /* 对齐填充 */
    PUT(heap_listp + (1*WSIZE), PACK(DSIZE, 1));    /* 序言头 */
    PUT(heap_listp + (2*WSIZE), PACK(DSIZE, 1));    /* 序言尾 */
    PUT(heap_listp + (3*WSIZE), PACK(0, 1));        /* 结尾块 */
    
    heap_listp += (2*WSIZE);  /* 指向第一个块（序言块之后） */
    
    /* 用空闲块扩展空堆 */
    if (extend_heap(CHUNKSIZE/WSIZE) == NULL)
        return -1;
    
    return 0;
}

/* 
 * mm_malloc - 分配一个至少size字节的块
 * 总是返回8字节对齐的指针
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
        asize = 2*DSIZE;
    else
        asize = DSIZE * ((size + (DSIZE-1) + DSIZE) / DSIZE);
    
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
 * mm_free - 释放一个块
 */
void mm_free(void *bp)
{
    size_t size = GET_SIZE(HDRP(bp));
    
    PUT(HDRP(bp), PACK(size, 0));
    PUT(FTRP(bp), PACK(size, 0));
    coalesce(bp);
}

/*
 * mm_realloc - 实现realloc
 */
void *mm_realloc(void *ptr, size_t size)
{
    if (ptr == NULL)
        return mm_malloc(size);
    
    if (size == 0) {
        mm_free(ptr);
        return NULL;
    }
    
    void *oldptr = ptr;
    void *newptr;
    size_t copySize;
    
    newptr = mm_malloc(size);
    if (newptr == NULL)
        return NULL;
    
    size_t oldsize = GET_SIZE(HDRP(oldptr));
    copySize = oldsize - DSIZE;  /* 排除头部开销 */
    if (size < copySize)
        copySize = size;
    
    memcpy(newptr, oldptr, copySize);
    mm_free(oldptr);
    
    return newptr;
}

/*
 * mm_check - 堆一致性检查器
 */
int mm_check(void)
{
    char *bp = heap_listp;
    
    /* 检查序言块 */
    if (GET_SIZE(HDRP(heap_listp)) != DSIZE || !GET_ALLOC(HDRP(heap_listp))) {
        printf("序言块错误\n");
        return 0;
    }
    
    /* 遍历所有块 */
    while (GET_SIZE(HDRP(bp)) > 0) {
        /* 检查头部和尾部是否匹配 */
        if (GET(HDRP(bp)) != GET(FTRP(bp))) {
            printf("块头部/尾部不匹配在 %p\n", bp);
            return 0;
        }
        
        /* 检查大小是否对齐 */
        if (GET_SIZE(HDRP(bp)) % DSIZE != 0) {
            printf("块大小未对齐在 %p\n", bp);
            return 0;
        }
        
        bp = NEXT_BLKP(bp);
    }
    
    /* 检查结尾块 */
    if (GET_SIZE(HDRP(bp)) != 0 || !GET_ALLOC(HDRP(bp))) {
        printf("结尾块错误\n");
        return 0;
    }
    
    return 1;
}

/* 辅助函数 */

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
    size_t prev_alloc = GET_ALLOC(FTRP(PREV_BLKP(bp))) || (PREV_BLKP(bp) == bp);
    size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(bp)));
    size_t size = GET_SIZE(HDRP(bp));
    
    if (prev_alloc && next_alloc) {          /* 情况1 */
        return bp;
    }
    else if (prev_alloc && !next_alloc) {    /* 情况2 */
        size += GET_SIZE(HDRP(NEXT_BLKP(bp)));
        PUT(HDRP(bp), PACK(size, 0));
        PUT(FTRP(bp), PACK(size, 0));
    }
    else if (!prev_alloc && next_alloc) {    /* 情况3 */
        size += GET_SIZE(HDRP(PREV_BLKP(bp)));
        PUT(FTRP(bp), PACK(size, 0));
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, 0));
        bp = PREV_BLKP(bp);
    }
    else {                                   /* 情况4 */
        size += GET_SIZE(HDRP(PREV_BLKP(bp))) + GET_SIZE(FTRP(NEXT_BLKP(bp)));
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, 0));
        PUT(FTRP(NEXT_BLKP(bp)), PACK(size, 0));
        bp = PREV_BLKP(bp);
    }
    
    return bp;
}

/*
 * find_fit - 首次适配搜索
 */
static void *find_fit(size_t asize)
{
    void *bp;
    
    for (bp = heap_listp; GET_SIZE(HDRP(bp)) > 0; bp = NEXT_BLKP(bp)) {
        if (!GET_ALLOC(HDRP(bp)) && (asize <= GET_SIZE(HDRP(bp)))) {
            return bp;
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
    
    if ((csize - asize) >= (2*DSIZE)) {
        PUT(HDRP(bp), PACK(asize, 1));
        PUT(FTRP(bp), PACK(asize, 1));
        
        void *new_bp = NEXT_BLKP(bp);
        PUT(HDRP(new_bp), PACK(csize - asize, 0));
        PUT(FTRP(new_bp), PACK(csize - asize, 0));
    } else {
        PUT(HDRP(bp), PACK(csize, 1));
        PUT(FTRP(bp), PACK(csize, 1));
    }
}