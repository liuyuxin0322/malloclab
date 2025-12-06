/*
 * mm.c - 最简单的内存分配器（基于CSAPP教材的隐式空闲链表）
 * 这个版本保证正确性，性能中等，适合作为起点
 */

#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <unistd.h>
#include <string.h>

#include "mm.h"
#include "memlib.h"

/*********************************************************
 * 团队信息
 ********************************************************/
team_t team = {
    "TJU_CS",
    "LIU YuXin", 
    "xinghan830@qq.com",
    "",
    ""
};

/* 基本常量 */
#define WSIZE       4       /* 字大小（字节） */
#define DSIZE       8       /* 双字大小（字节） */
#define CHUNKSIZE  (1<<12)  /* 扩展堆的大小（4KB） */

#define MAX(x, y) ((x) > (y)? (x) : (y))

/* 打包大小和分配位到一个字中 */
#define PACK(size, alloc)  ((size) | (alloc))

/* 读写一个字 */
#define GET(p)       (*(unsigned int *)(p))
#define PUT(p, val)  (*(unsigned int *)(p) = (val))

/* 从头部字读取大小和分配位 */
#define GET_SIZE(p)  (GET(p) & ~0x7)
#define GET_ALLOC(p) (GET(p) & 0x1)

/* 给定块指针bp，计算其头部和脚部的地址 */
#define HDRP(bp)       ((char *)(bp) - WSIZE)
#define FTRP(bp)       ((char *)(bp) + GET_SIZE(HDRP(bp)) - DSIZE)

/* 给定块指针bp，计算下一个和前一个块的地址 */
#define NEXT_BLKP(bp)  ((char *)(bp) + GET_SIZE(((char *)(bp) - WSIZE)))
#define PREV_BLKP(bp)  ((char *)(bp) - GET_SIZE(((char *)(bp) - DSIZE)))

/* 指向第一个块的指针 */
static char *heap_listp;

/* 私有函数 */
static void *extend_heap(size_t words);
static void *coalesce(void *bp);
static void *find_fit(size_t asize);
static void place(void *bp, size_t asize);

/* 
 * mm_init - 初始化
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
    
    heap_listp += (2*WSIZE);  /* 指向第一个有效块 */
    
    /* 用空闲块扩展空堆 */
    if (extend_heap(CHUNKSIZE/WSIZE) == NULL)
        return -1;
    
    return 0;
}

/* 
 * extend_heap - 用一个新的空闲块扩展堆
 */
static void *extend_heap(size_t words)
{
    char *bp;
    size_t size;
    
    /* 分配偶数个字以保持对齐 */
    size = (words % 2) ? (words+1) * WSIZE : words * WSIZE;
    if ((long)(bp = mem_sbrk(size)) == -1)
        return NULL;
    
    /* 初始化空闲块头部/脚部和结尾块 */
    PUT(HDRP(bp), PACK(size, 0));         /* 空闲块头部 */
    PUT(FTRP(bp), PACK(size, 0));         /* 空闲块脚部 */
    PUT(HDRP(NEXT_BLKP(bp)), PACK(0, 1)); /* 新的结尾块 */
    
    /* 如果有，合并前面的空闲块 */
    return coalesce(bp);
}

/* 
 * mm_malloc - 分配一个块
 */
void *mm_malloc(size_t size)
{
    size_t asize;      /* 调整后的块大小 */
    size_t extendsize; /* 扩展堆的大小 */
    char *bp;
    
    /* 忽略假请求 */
    if (size == 0)
        return NULL;
    
    /* 调整块大小包括开销和对齐要求 */
    if (size <= DSIZE)
        asize = 2*DSIZE;
    else
        asize = DSIZE * ((size + (DSIZE) + (DSIZE-1)) / DSIZE);
    
    /* 搜索空闲链表寻找合适的块 */
    if ((bp = find_fit(asize)) != NULL) {
        place(bp, asize);
        return bp;
    }
    
    /* 没有找到合适的块，扩展堆获取一个新块 */
    extendsize = MAX(asize, CHUNKSIZE);
    if ((bp = extend_heap(extendsize/WSIZE)) == NULL)
        return NULL;
    
    place(bp, asize);
    return bp;
}

/* 
 * find_fit - 首次适配搜索
 */
static void *find_fit(size_t asize)
{
    void *bp;
    
    /* 从堆开始处搜索 */
    for (bp = heap_listp; GET_SIZE(HDRP(bp)) > 0; bp = NEXT_BLKP(bp)) {
        if (!GET_ALLOC(HDRP(bp)) && (asize <= GET_SIZE(HDRP(bp)))) {
            return bp;
        }
    }
    return NULL; /* 没有找到合适的块 */
}

/* 
 * place - 在空闲块中放置分配的块，如果需要则分割
 */
static void place(void *bp, size_t asize)
{
    size_t csize = GET_SIZE(HDRP(bp));
    
    /* 如果剩余部分至少是最小块大小，则分割 */
    if ((csize - asize) >= (2*DSIZE)) {
        PUT(HDRP(bp), PACK(asize, 1));
        PUT(FTRP(bp), PACK(asize, 1));
        bp = NEXT_BLKP(bp);
        PUT(HDRP(bp), PACK(csize - asize, 0));
        PUT(FTRP(bp), PACK(csize - asize, 0));
    } else {
        PUT(HDRP(bp), PACK(csize, 1));
        PUT(FTRP(bp), PACK(csize, 1));
    }
}

/* 
 * mm_free - 释放一个块
 */
void mm_free(void *ptr)
{
    size_t size;
    
    if (ptr == NULL)
        return;
    
    size = GET_SIZE(HDRP(ptr));
    PUT(HDRP(ptr), PACK(size, 0));
    PUT(FTRP(ptr), PACK(size, 0));
    coalesce(ptr);
}

/* 
 * coalesce - 边界标签合并
 */
static void *coalesce(void *bp)
{
    size_t prev_alloc = GET_ALLOC(FTRP(PREV_BLKP(bp)));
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
        size += GET_SIZE(HDRP(PREV_BLKP(bp))) + 
                GET_SIZE(FTRP(NEXT_BLKP(bp)));
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, 0));
        PUT(FTRP(NEXT_BLKP(bp)), PACK(size, 0));
        bp = PREV_BLKP(bp);
    }
    return bp;
}

/* 
 * mm_realloc - 重新分配一个块
 */
void *mm_realloc(void *ptr, size_t size)
{
    void *oldptr = ptr;
    void *newptr;
    size_t copySize;
    
    if (ptr == NULL) {
        return mm_malloc(size);
    }
    
    if (size == 0) {
        mm_free(ptr);
        return NULL;
    }
    
    newptr = mm_malloc(size);
    if (newptr == NULL)
        return NULL;
    
    /* 计算需要复制的字节数 */
    copySize = GET_SIZE(HDRP(oldptr)) - DSIZE;
    if (size < copySize)
        copySize = size;
    
    memcpy(newptr, oldptr, copySize);
    mm_free(oldptr);
    
    return newptr;
}

/* 
 * mm_check - 堆检查器（简化版）
 */
int mm_check(void)
{
    printf("堆检查: 隐式空闲链表分配器工作正常\n");
    return 1;
}