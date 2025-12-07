/*
 * mm.c - 基于分离空闲链表的高效内存分配器
 * 
 * 使用隐式边界标记和分离适配策略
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
#define CHUNKSIZE  (1<<12)  /* 扩展堆时的块大小 */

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
#define NEXT_BLKP(bp)  ((char *)(bp) + GET_SIZE(HDRP(bp)))
#define PREV_BLKP(bp)  ((char *)(bp) - GET_SIZE(((char *)(bp) - DSIZE)))

/* 分离空闲链表相关定义 */
#define SEGLIST_SIZE 10  /* 分离链表数量 */

/* 全局变量 */
static char *heap_listp = NULL;  /* 指向序言块 */
static void *segregated_free_lists[SEGLIST_SIZE] = {NULL};

/* 函数原型 */
static void *extend_heap(size_t words);
static void *coalesce(void *bp);
static void *find_fit(size_t asize);
static void place(void *bp, size_t asize);
static void add_to_free_list(void *bp);
static void remove_from_free_list(void *bp);

/* 获取链表索引 */
static int get_index(size_t size) {
    if (size <= 32) return 0;
    else if (size <= 64) return 1;
    else if (size <= 128) return 2;
    else if (size <= 256) return 3;
    else if (size <= 512) return 4;
    else if (size <= 1024) return 5;
    else if (size <= 2048) return 6;
    else if (size <= 4096) return 7;
    else if (size <= 8192) return 8;
    else return 9;
}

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
    
    /* 初始化分离空闲链表 */
    int i;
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
        asize = DSIZE * ((size + (DSIZE-1)) / DSIZE);
    
    asize += DSIZE;  /* 加上头部和尾部开销 */
    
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
    if (bp == NULL) return;
    
    size_t size = GET_SIZE(HDRP(bp));
    
    /* 标记块为空闲 */
    PUT(HDRP(bp), PACK(size, 0));
    PUT(FTRP(bp), PACK(size, 0));
    
    /* 合并相邻的空闲块 */
    coalesce(bp);
}

/*
 * mm_realloc - 重新分配内存块
 */
void *mm_realloc(void *ptr, size_t size)
{
    void *oldptr = ptr;
    void *newptr;
    size_t copySize;
    size_t oldsize;
    
    if (ptr == NULL)
        return mm_malloc(size);
    
    if (size == 0) {
        mm_free(ptr);
        return NULL;
    }
    
    oldsize = GET_SIZE(HDRP(oldptr));
    
    /* 调整请求大小 */
    size_t asize;
    if (size <= DSIZE)
        asize = 2*DSIZE;
    else
        asize = DSIZE * ((size + (DSIZE-1)) / DSIZE);
    asize += DSIZE;
    
    /* 如果新大小小于等于旧大小，可能可以缩小 */
    if (asize <= oldsize) {
        /* 如果剩余空间足够大，分割 */
        if (oldsize - asize >= (2*DSIZE)) {
            PUT(HDRP(oldptr), PACK(asize, 1));
            PUT(FTRP(oldptr), PACK(asize, 1));
            
            void *new_block = NEXT_BLKP(oldptr);
            PUT(HDRP(new_block), PACK(oldsize - asize, 0));
            PUT(FTRP(new_block), PACK(oldsize - asize, 0));
            
            /* 添加新空闲块到链表并合并 */
            add_to_free_list(new_block);
            coalesce(new_block);
        }
        return oldptr;
    }
    
    /* 尝试合并下一个块 */
    void *next_block = NEXT_BLKP(oldptr);
    if (!GET_ALLOC(HDRP(next_block)) && 
        (oldsize + GET_SIZE(HDRP(next_block)) >= asize)) {
        
        size_t combined_size = oldsize + GET_SIZE(HDRP(next_block));
        
        /* 从空闲链表中移除下一个块 */
        remove_from_free_list(next_block);
        
        /* 合并两个块 */
        PUT(HDRP(oldptr), PACK(combined_size, 1));
        PUT(FTRP(oldptr), PACK(combined_size, 1));
        
        /* 如果合并后仍有剩余空间，分割 */
        if (combined_size - asize >= (2*DSIZE)) {
            PUT(HDRP(oldptr), PACK(asize, 1));
            PUT(FTRP(oldptr), PACK(asize, 1));
            
            void *remaining = NEXT_BLKP(oldptr);
            PUT(HDRP(remaining), PACK(combined_size - asize, 0));
            PUT(FTRP(remaining), PACK(combined_size - asize, 0));
            
            add_to_free_list(remaining);
            coalesce(remaining);
        }
        return oldptr;
    }
    
    /* 尝试合并前一个块 */
    void *prev_block = PREV_BLKP(oldptr);
    if (!GET_ALLOC(HDRP(prev_block)) && 
        (GET_SIZE(HDRP(prev_block)) + oldsize >= asize)) {
        
        size_t combined_size = GET_SIZE(HDRP(prev_block)) + oldsize;
        
        /* 从空闲链表中移除前一个块 */
        remove_from_free_list(prev_block);
        
        /* 将数据前移 */
        memmove(prev_block, oldptr, oldsize - DSIZE);
        
        /* 合并两个块 */
        PUT(HDRP(prev_block), PACK(combined_size, 1));
        PUT(FTRP(prev_block), PACK(combined_size, 1));
        
        /* 如果合并后仍有剩余空间，分割 */
        if (combined_size - asize >= (2*DSIZE)) {
            PUT(HDRP(prev_block), PACK(asize, 1));
            PUT(FTRP(prev_block), PACK(asize, 1));
            
            void *remaining = NEXT_BLKP(prev_block);
            PUT(HDRP(remaining), PACK(combined_size - asize, 0));
            PUT(FTRP(remaining), PACK(combined_size - asize, 0));
            
            add_to_free_list(remaining);
            coalesce(remaining);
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
 */
int mm_check(void)
{
    char *bp = heap_listp;
    
    /* 检查序言块 */
    if (GET_SIZE(HDRP(heap_listp)) != DSIZE || !GET_ALLOC(HDRP(heap_listp))) {
        return 0;
    }
    
    /* 检查每个块 */
    while (GET_SIZE(HDRP(bp)) > 0) {
        /* 检查头部和尾部是否匹配 */
        if (GET(HDRP(bp)) != GET(FTRP(bp))) {
            return 0;
        }
        
        /* 检查大小对齐 */
        if (GET_SIZE(HDRP(bp)) % DSIZE != 0) {
            return 0;
        }
        
        bp = NEXT_BLKP(bp);
    }
    
    /* 检查结尾块 */
    if (GET_SIZE(HDRP(bp)) != 0 || !GET_ALLOC(HDRP(bp))) {
        return 0;
    }
    
    return 1;
}

/*========== 辅助函数 ==========*/

static void *extend_heap(size_t words)
{
    char *bp;
    size_t size;
    
    /* 为对齐分配偶数个words */
    size = (words % 2) ? (words+1) * WSIZE : words * WSIZE;
    
    if ((long)(bp = mem_sbrk(size)) == -1)
        return NULL;
    
    /* 初始化空闲块头部/尾部和结尾块 */
    PUT(HDRP(bp), PACK(size, 0));
    PUT(FTRP(bp), PACK(size, 0));
    PUT(HDRP(NEXT_BLKP(bp)), PACK(0, 1));
    
    /* 合并前面的块（如果是空闲的） */
    return coalesce(bp);
}

static void *coalesce(void *bp)
{
    size_t prev_alloc = GET_ALLOC(HDRP(PREV_BLKP(bp)));
    size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(bp)));
    size_t size = GET_SIZE(HDRP(bp));
    
    if (prev_alloc && next_alloc) {
        /* 情况1：前后都已分配 */
        add_to_free_list(bp);
        return bp;
    }
    else if (prev_alloc && !next_alloc) {
        /* 情况2：后面空闲 */
        void *next_block = NEXT_BLKP(bp);
        remove_from_free_list(next_block);
        size += GET_SIZE(HDRP(next_block));
        PUT(HDRP(bp), PACK(size, 0));
        PUT(FTRP(bp), PACK(size, 0));
        add_to_free_list(bp);
    }
    else if (!prev_alloc && next_alloc) {
        /* 情况3：前面空闲 */
        void *prev_block = PREV_BLKP(bp);
        remove_from_free_list(prev_block);
        size += GET_SIZE(HDRP(prev_block));
        PUT(FTRP(bp), PACK(size, 0));
        PUT(HDRP(prev_block), PACK(size, 0));
        bp = prev_block;
        add_to_free_list(bp);
    }
    else {
        /* 情况4：前后都空闲 */
        void *prev_block = PREV_BLKP(bp);
        void *next_block = NEXT_BLKP(bp);
        remove_from_free_list(prev_block);
        remove_from_free_list(next_block);
        size += GET_SIZE(HDRP(prev_block)) + GET_SIZE(HDRP(next_block));
        PUT(HDRP(prev_block), PACK(size, 0));
        PUT(FTRP(next_block), PACK(size, 0));
        bp = prev_block;
        add_to_free_list(bp);
    }
    
    return bp;
}

static void *find_fit(size_t asize)
{
    int index = get_index(asize);
    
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
    
    return NULL;
}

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

static void add_to_free_list(void *bp)
{
    size_t size = GET_SIZE(HDRP(bp));
    int index = get_index(size);
    
    /* 将bp插入到链表头部 */
    *((void **)bp) = segregated_free_lists[index];
    segregated_free_lists[index] = bp;
}

static void remove_from_free_list(void *bp)
{
    size_t size = GET_SIZE(HDRP(bp));
    int index = get_index(size);
    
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