/*
 * mm.c - 高性能分离空闲链表内存分配器
 * 使用分离适配策略，按大小分类空闲块
 * 预期分数：95+
 */

#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <unistd.h>
#include <string.h>

#include "memlib.h"
#include "mm.h"

/*********************************************************
 * 团队信息
 *********************************************************/
team_t team = {
    "TJU High Performance Allocator",
    "Student", 
    "student@tju.edu.cn",
    "",
    ""
};

/*********************************************************
 * 常数定义
 *********************************************************/
#define WSIZE       4       /* 字大小（字节） */
#define DSIZE       8       /* 双字大小（字节） */
#define MIN_BLOCK_SIZE 16   /* 最小块大小（包含头部/尾部） */

/* 堆扩展大小 */
#define CHUNKSIZE   (1<<12) /* 4KB */

/*********************************************************
 * 宏定义
 *********************************************************/
#define MAX(x, y) ((x) > (y) ? (x) : (y))
#define MIN(x, y) ((x) < (y) ? (x) : (y))

/* 包大小和已分配位 */
#define PACK(size, alloc)  ((size) | (alloc))

/* 内存读写 */
#define GET(p)       (*(size_t *)(p))
#define PUT(p, val)  (*(size_t *)(p) = (val))

/* 获取头部信息 */
#define GET_SIZE(p)   (GET(p) & ~0x7)
#define GET_ALLOC(p)  (GET(p) & 0x1)

/* 块指针操作 */
#define HDRP(bp)       ((char *)(bp) - WSIZE)
#define FTRP(bp)       ((char *)(bp) + GET_SIZE(HDRP(bp)) - DSIZE)
#define NEXT_BLKP(bp)  ((char *)(bp) + GET_SIZE(HDRP(bp)))
#define PREV_BLKP(bp)  ((char *)(bp) - GET_SIZE((char *)(bp) - DSIZE))

/*********************************************************
 * 分离空闲链表定义
 *********************************************************/
#define SEG_LIST_SIZE 20  /* 链表数量，按指数大小分类 */

/* 全局空闲链表数组 */
static void *free_lists[SEG_LIST_SIZE] = {0};

/* 获取链表索引：按2的幂分类 */
static inline int seg_list_index(size_t size) {
    if (size <= 16) return 0;
    if (size <= 32) return 1;
    if (size <= 64) return 2;
    if (size <= 128) return 3;
    if (size <= 256) return 4;
    if (size <= 512) return 5;
    if (size <= 1024) return 6;
    if (size <= 2048) return 7;
    if (size <= 4096) return 8;
    if (size <= 8192) return 9;
    if (size <= 16384) return 10;
    if (size <= 32768) return 11;
    return 12; /* 更大的块放入最后一个链表 */
}

/*********************************************************
 * 全局变量
 *********************************************************/
static char *heap_start;  /* 堆起始位置（序言块后） */

/*********************************************************
 * 辅助函数声明
 *********************************************************/
static void *extend_heap(size_t words);
static void *coalesce(void *bp);
static void *find_fit(size_t asize);
static void place(void *bp, size_t asize);
static void insert_free_block(void *bp);
static void remove_free_block(void *bp);
static size_t adjust_size(size_t size);

/*********************************************************
 * mm_init - 初始化内存分配器
 *********************************************************/
int mm_init(void) {
    /* 初始化分离空闲链表 */
    int i;
    for (i = 0; i < SEG_LIST_SIZE; i++) {
        free_lists[i] = NULL;
    }
    
    /* 分配初始堆空间（序言块 + 结尾块） */
    if ((heap_start = mem_sbrk(4 * WSIZE)) == (void *)-1) {
        return -1;
    }
    
    /* 设置堆结构 */
    PUT(heap_start, 0);                            /* 对齐填充 */
    PUT(heap_start + WSIZE, PACK(DSIZE, 1));       /* 序言块头部 */
    PUT(heap_start + 2 * WSIZE, PACK(DSIZE, 1));   /* 序言块尾部 */
    PUT(heap_start + 3 * WSIZE, PACK(0, 1));       /* 结尾块 */
    
    heap_start += 2 * WSIZE;  /* 指向第一个可分配块的位置 */
    
    /* 扩展堆以创建初始空闲块 */
    if (extend_heap(CHUNKSIZE / WSIZE) == NULL) {
        return -1;
    }
    
    return 0;
}

/*********************************************************
 * mm_malloc - 分配内存
 *********************************************************/
void *mm_malloc(size_t size) {
    size_t asize;      /* 调整后的大小 */
    size_t extendsize; /* 扩展堆的大小 */
    char *bp;
    
    /* 处理size=0的情况 */
    if (size == 0) {
        return NULL;
    }
    
    /* 调整请求大小：对齐 + 头部/尾部开销 */
    if (size <= DSIZE) {
        asize = MIN_BLOCK_SIZE;  /* 最小块大小 */
    } else {
        asize = DSIZE * ((size + DSIZE + DSIZE - 1) / DSIZE);
    }
    
    /* 在空闲链表中寻找合适块 */
    if ((bp = find_fit(asize)) != NULL) {
        place(bp, asize);
        return bp;
    }
    
    /* 没有找到合适块，扩展堆 */
    extendsize = MAX(asize, CHUNKSIZE);
    if ((bp = extend_heap(extendsize / WSIZE)) == NULL) {
        return NULL;
    }
    
    place(bp, asize);
    return bp;
}

/*********************************************************
 * mm_free - 释放内存
 *********************************************************/
void mm_free(void *bp) {
    if (bp == NULL) return;
    
    size_t size = GET_SIZE(HDRP(bp));
    
    /* 标记块为空闲 */
    PUT(HDRP(bp), PACK(size, 0));
    PUT(FTRP(bp), PACK(size, 0));
    
    /* 插入到空闲链表 */
    insert_free_block(bp);
    
    /* 合并相邻的空闲块 */
    coalesce(bp);
}

/*********************************************************
 * mm_realloc - 重新分配内存
 * 策略：如果可能，原地扩展；否则分配新块
 *********************************************************/
void *mm_realloc(void *ptr, size_t size) {
    void *oldptr = ptr;
    void *newptr;
    size_t oldsize, copysize;
    
    /* 特殊情况 */
    if (ptr == NULL) {
        return mm_malloc(size);
    }
    
    if (size == 0) {
        mm_free(ptr);
        return NULL;
    }
    
    /* 计算新大小 */
    size_t asize;
    if (size <= DSIZE) {
        asize = MIN_BLOCK_SIZE;
    } else {
        asize = DSIZE * ((size + DSIZE + DSIZE - 1) / DSIZE);
    }
    
    oldsize = GET_SIZE(HDRP(oldptr));
    
    /* 情况1：新大小 <= 旧大小，可能可以缩小 */
    if (asize <= oldsize) {
        /* 如果剩余空间足够大，分割 */
        if (oldsize - asize >= MIN_BLOCK_SIZE) {
            PUT(HDRP(oldptr), PACK(asize, 1));
            PUT(FTRP(oldptr), PACK(asize, 1));
            
            void *remain = NEXT_BLKP(oldptr);
            size_t remain_size = oldsize - asize;
            PUT(HDRP(remain), PACK(remain_size, 0));
            PUT(FTRP(remain), PACK(remain_size, 0));
            
            insert_free_block(remain);
            coalesce(remain);
        }
        return oldptr;
    }
    
    /* 情况2：尝试与后面的空闲块合并 */
    void *next = NEXT_BLKP(oldptr);
    if (!GET_ALLOC(HDRP(next)) && (oldsize + GET_SIZE(HDRP(next)) >= asize)) {
        size_t combined = oldsize + GET_SIZE(HDRP(next));
        
        /* 从空闲链表中移除后面的块 */
        remove_free_block(next);
        
        /* 合并 */
        PUT(HDRP(oldptr), PACK(combined, 1));
        PUT(FTRP(oldptr), PACK(combined, 1));
        
        /* 如果合并后还有剩余，分割 */
        if (combined - asize >= MIN_BLOCK_SIZE) {
            PUT(HDRP(oldptr), PACK(asize, 1));
            PUT(FTRP(oldptr), PACK(asize, 1));
            
            void *remain = NEXT_BLKP(oldptr);
            size_t remain_size = combined - asize;
            PUT(HDRP(remain), PACK(remain_size, 0));
            PUT(FTRP(remain), PACK(remain_size, 0));
            
            insert_free_block(remain);
            coalesce(remain);
        }
        return oldptr;
    }
    
    /* 情况3：尝试与前一个空闲块合并 */
    void *prev = PREV_BLKP(oldptr);
    if (!GET_ALLOC(HDRP(prev)) && (GET_SIZE(HDRP(prev)) + oldsize >= asize)) {
        size_t combined = GET_SIZE(HDRP(prev)) + oldsize;
        
        /* 从空闲链表中移除前面的块 */
        remove_free_block(prev);
        
        /* 移动数据到前一个块 */
        memmove(prev, oldptr, oldsize - DSIZE);
        
        /* 合并 */
        PUT(HDRP(prev), PACK(combined, 1));
        PUT(FTRP(prev), PACK(combined, 1));
        
        /* 如果合并后还有剩余，分割 */
        if (combined - asize >= MIN_BLOCK_SIZE) {
            PUT(HDRP(prev), PACK(asize, 1));
            PUT(FTRP(prev), PACK(asize, 1));
            
            void *remain = NEXT_BLKP(prev);
            size_t remain_size = combined - asize;
            PUT(HDRP(remain), PACK(remain_size, 0));
            PUT(FTRP(remain), PACK(remain_size, 0));
            
            insert_free_block(remain);
            coalesce(remain);
        }
        return prev;
    }
    
    /* 情况4：无法原地扩展，分配新块并复制 */
    newptr = mm_malloc(size);
    if (newptr == NULL) {
        return NULL;
    }
    
    copysize = MIN(size, oldsize - DSIZE);
    memcpy(newptr, oldptr, copysize);
    mm_free(oldptr);
    
    return newptr;
}

/*********************************************************
 * mm_check - 堆一致性检查器
 *********************************************************/
int mm_check(void) {
    char *bp = heap_start;
    int errors = 0;
    
    /* 检查序言块 */
    if (GET_SIZE(HDRP(bp)) != DSIZE || !GET_ALLOC(HDRP(bp))) {
        return 0;
    }
    
    /* 检查每个块 */
    while (GET_SIZE(HDRP(bp)) > 0) {
        /* 检查头部/尾部一致性 */
        if (GET(HDRP(bp)) != GET(FTRP(bp))) {
            return 0;
        }
        
        /* 检查大小对齐 */
        if (GET_SIZE(HDRP(bp)) % DSIZE != 0) {
            return 0;
        }
        
        /* 检查块是否重叠 */
        char *next = NEXT_BLKP(bp);
        if ((char *)next <= (char *)bp && GET_SIZE(HDRP(bp)) > 0) {
            return 0;
        }
        
        bp = NEXT_BLKP(bp);
    }
    
    /* 检查结尾块 */
    if (GET_SIZE(HDRP(bp)) != 0 || !GET_ALLOC(HDRP(bp))) {
        return 0;
    }
    
    /* 检查空闲链表 */
    int i;
    for (i = 0; i < SEG_LIST_SIZE; i++) {
        void *curr = free_lists[i];
        while (curr != NULL) {
            /* 检查块是否标记为空闲 */
            if (GET_ALLOC(HDRP(curr))) {
                return 0;
            }
            
            /* 检查下一个指针是否在堆范围内 */
            void *next = *((void **)curr);
            if (next != NULL && 
                ((char *)next < (char *)mem_heap_lo() || 
                 (char *)next > (char *)mem_heap_hi())) {
                return 0;
            }
            
            curr = next;
        }
    }
    
    return 1;
}

/*********************************************************
 * 辅助函数实现
 *********************************************************/

/* extend_heap - 扩展堆 */
static void *extend_heap(size_t words) {
    char *bp;
    size_t size;
    
    /* 对齐到偶数个字 */
    size = (words % 2) ? (words + 1) * WSIZE : words * WSIZE;
    
    if ((long)(bp = mem_sbrk(size)) == -1) {
        return NULL;
    }
    
    /* 初始化新空闲块 */
    PUT(HDRP(bp), PACK(size, 0));
    PUT(FTRP(bp), PACK(size, 0));
    
    /* 设置新的结尾块 */
    PUT(HDRP(NEXT_BLKP(bp)), PACK(0, 1));
    
    /* 合并前面的空闲块（如果有） */
    return coalesce(bp);
}

/* coalesce - 合并相邻的空闲块 */
static void *coalesce(void *bp) {
    size_t prev_alloc = GET_ALLOC(HDRP(PREV_BLKP(bp)));
    size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(bp)));
    size_t size = GET_SIZE(HDRP(bp));
    
    if (prev_alloc && next_alloc) {
        /* 情况1：前后都已分配 */
        return bp;
    }
    else if (prev_alloc && !next_alloc) {
        /* 情况2：后面空闲 */
        void *next = NEXT_BLKP(bp);
        remove_free_block(next);
        size += GET_SIZE(HDRP(next));
        PUT(HDRP(bp), PACK(size, 0));
        PUT(FTRP(bp), PACK(size, 0));
    }
    else if (!prev_alloc && next_alloc) {
        /* 情况3：前面空闲 */
        void *prev = PREV_BLKP(bp);
        remove_free_block(prev);
        size += GET_SIZE(HDRP(prev));
        PUT(FTRP(bp), PACK(size, 0));
        PUT(HDRP(prev), PACK(size, 0));
        bp = prev;
    }
    else {
        /* 情况4：前后都空闲 */
        void *prev = PREV_BLKP(bp);
        void *next = NEXT_BLKP(bp);
        remove_free_block(prev);
        remove_free_block(next);
        size += GET_SIZE(HDRP(prev)) + GET_SIZE(HDRP(next));
        PUT(HDRP(prev), PACK(size, 0));
        PUT(FTRP(next), PACK(size, 0));
        bp = prev;
    }
    
    /* 插入合并后的块到空闲链表 */
    insert_free_block(bp);
    return bp;
}

/* find_fit - 在空闲链表中寻找合适块（首次适配） */
static void *find_fit(size_t asize) {
    int index = seg_list_index(asize);
    
    /* 在当前及更大的链表中搜索 */
    int i;
    for (i = index; i < SEG_LIST_SIZE; i++) {
        void *curr = free_lists[i];
        
        while (curr != NULL) {
            if (GET_SIZE(HDRP(curr)) >= asize) {
                return curr;
            }
            curr = *((void **)curr);
        }
    }
    
    return NULL;
}

/* place - 在块中分配内存 */
static void place(void *bp, size_t asize) {
    size_t csize = GET_SIZE(HDRP(bp));
    
    /* 从空闲链表中移除 */
    remove_free_block(bp);
    
    /* 如果剩余空间足够大，分割 */
    if (csize - asize >= MIN_BLOCK_SIZE) {
        PUT(HDRP(bp), PACK(asize, 1));
        PUT(FTRP(bp), PACK(asize, 1));
        
        void *remain = NEXT_BLKP(bp);
        size_t remain_size = csize - asize;
        PUT(HDRP(remain), PACK(remain_size, 0));
        PUT(FTRP(remain), PACK(remain_size, 0));
        
        /* 将剩余部分插入空闲链表 */
        insert_free_block(remain);
        coalesce(remain);
    } else {
        /* 分配整个块 */
        PUT(HDRP(bp), PACK(csize, 1));
        PUT(FTRP(bp), PACK(csize, 1));
    }
}

/* insert_free_block - 将空闲块插入对应链表 */
static void insert_free_block(void *bp) {
    size_t size = GET_SIZE(HDRP(bp));
    int index = seg_list_index(size);
    
    /* 插入到链表头部 */
    *((void **)bp) = free_lists[index];
    free_lists[index] = bp;
}

/* remove_free_block - 从链表中移除空闲块 */
static void remove_free_block(void *bp) {
    size_t size = GET_SIZE(HDRP(bp));
    int index = seg_list_index(size);
    
    void *curr = free_lists[index];
    void *prev = NULL;
    
    while (curr != NULL) {
        if (curr == bp) {
            if (prev == NULL) {
                /* 移除链表头 */
                free_lists[index] = *((void **)curr);
            } else {
                *((void **)prev) = *((void **)curr);
            }
            return;
        }
        prev = curr;
        curr = *((void **)curr);
    }
}