/*
 * mm-naive.c - The fastest, least memory-efficient malloc package.
 * 
 * In this naive approach, a block is allocated by simply incrementing
 * the brk pointer.  A block is pure payload. There are no headers or
 * footers.  Blocks are never coalesced or reused. Realloc is
 * implemented directly using mm_malloc and mm_free.
 *
 * NOTE TO STUDENTS: Replace this header comment with your own header
 * comment that gives a high level description of your solution.
 */
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <unistd.h>
#include <string.h>

#include "mm.h"
#include "memlib.h"

/*********************************************************
 * 团队信息 - 必须修改为你自己的信息！
 ********************************************************/
team_t team = {
    /* 团队名 */
    "TJU_DREAM",
    /* 成员1姓名 */
    "LIU YuXin",
    /* 成员1邮箱 */
    "xinghan830@qq.com",
    /* 成员2姓名（如果没有则留空） */
    "",
    /* 成员2邮箱（如果没有则留空） */
    ""
};

#define WSIZE       4       /* 字大小 (4 bytes) */
#define DSIZE       8       /* 双字大小 (8 bytes) */
#define CHUNKSIZE   (1<<10) /* 改为 1KB 扩展！这是关键 (1024 bytes) */
#define MIN_BLOCK   32      /* 提高分割阈值 (bytes) */
#define LIST_SIZE   10      /* 分离空闲链表数量 */

#define MAX(x, y)   ((x) > (y) ? (x) : (y))
#define ALIGN(size) (((size) + (DSIZE-1)) & ~(DSIZE-1))

/* ---------------------------------------------------------
 * 宏定义 - 内存操作
 * --------------------------------------------------------- */
#define PACK(size, alloc)   ((size) | (alloc))
#define GET(p)              (*(unsigned int *)(p))
#define PUT(p, val)         (*(unsigned int *)(p) = (val))

#define GET_SIZE(p)         (GET(p) & ~0x7)
#define GET_ALLOC(p)        (GET(p) & 0x1)

#define HDRP(bp)            ((char *)(bp) - WSIZE)
#define FTRP(bp)            ((char *)(bp) + GET_SIZE(HDRP(bp)) - DSIZE)
#define NEXT_BLKP(bp)       ((char *)(bp) + GET_SIZE(HDRP(bp)))
#define PREV_BLKP(bp)       ((char *)(bp) - GET_SIZE((char *)(bp) - DSIZE))

/* ---------------------------------------------------------
 * 分离空闲链表操作
 * --------------------------------------------------------- */
static void *free_lists[LIST_SIZE] = {NULL};

/* 根据大小选择链表索引 */
static int get_list_index(size_t size) {
    if (size <= 32) return 0;
    if (size <= 64) return 1;
    if (size <= 128) return 2;
    if (size <= 256) return 3;
    if (size <= 512) return 4;
    if (size <= 1024) return 5;
    if (size <= 2048) return 6;
    if (size <= 4096) return 7;
    if (size <= 8192) return 8;
    return 9;  /* 大块 */
}

/* 插入空闲块到链表头部 */
static void insert_free_block(void *bp) {
    size_t size = GET_SIZE(HDRP(bp));
    int index = get_list_index(size);
    
    /* 设置前驱和后继指针（存储在空闲块的前8字节） */
    *(void **)bp = NULL;                     /* 前驱指针 */
    *((void **)bp + 1) = free_lists[index];  /* 后继指针 */
    
    if (free_lists[index] != NULL) {
        *(void **)free_lists[index] = bp;    /* 更新原链表头的前驱 */
    }
    
    free_lists[index] = bp;                  /* 更新链表头 */
}

/* 从链表中移除空闲块 */
static void remove_free_block(void *bp) {
    size_t size = GET_SIZE(HDRP(bp));
    int index = get_list_index(size);
    
    void *prev = *(void **)bp;               /* 前驱 */
    void *next = *((void **)bp + 1);         /* 后继 */
    
    if (prev != NULL) {
        *((void **)prev + 1) = next;         /* 前驱的后继指向后继 */
    } else {
        free_lists[index] = next;            /* 更新链表头 */
    }
    
    if (next != NULL) {
        *(void **)next = prev;               /* 后继的前驱指向前驱 */
    }
}

/* ---------------------------------------------------------
 * 私有函数声明
 * --------------------------------------------------------- */
static void *extend_heap(size_t size);
static void *coalesce(void *bp);
static void *find_fit(size_t asize);
static void place(void *bp, size_t asize);
static void print_heap_debug(void);  /* 调试用 */

/* ---------------------------------------------------------
 * mm_init - 初始化堆
 * --------------------------------------------------------- */
int mm_init(void) {
    /* 创建初始堆结构 */
    char *heap_start;
    if ((heap_start = mem_sbrk(4 * WSIZE)) == (void *)-1) {
        return -1;
    }
    
    /* 初始化堆结构：填充 + 序言块 + 结尾块 */
    PUT(heap_start, 0);                           /* 对齐填充 */
    PUT(heap_start + WSIZE, PACK(DSIZE, 1));      /* 序言头 */
    PUT(heap_start + 2*WSIZE, PACK(DSIZE, 1));    /* 序言尾 */
    PUT(heap_start + 3*WSIZE, PACK(0, 1));        /* 结尾块 */
    
    /* 初始化空闲链表 */
    int i ;
    for (i = 0; i < LIST_SIZE; i++) {
        free_lists[i] = NULL;
    }
    
    /* 扩展堆获取初始空闲块 */
    if (extend_heap(CHUNKSIZE) == NULL) {
        return -1;
    }
    
    return 0;
}

/* ---------------------------------------------------------
 * extend_heap - 扩展堆
 * --------------------------------------------------------- */
static void *extend_heap(size_t size) {
    char *bp;
    
    /* 对齐大小 */
    size = ALIGN(size);
    
    /* 请求更多堆空间 */
    if ((bp = mem_sbrk(size)) == (void *)-1) {
        return NULL;
    }
    
    /* 初始化新空闲块 */
    PUT(HDRP(bp), PACK(size, 0));         /* 头部 */
    PUT(FTRP(bp), PACK(size, 0));         /* 脚部 */
    PUT(HDRP(NEXT_BLKP(bp)), PACK(0, 1)); /* 新结尾块 */
    
    /* 合并前面的空闲块（如果有） */
    bp = coalesce(bp);
    
    /* 插入空闲链表 */
    insert_free_block(bp);
    
    return bp;
}

/* ---------------------------------------------------------
 * mm_malloc - 分配内存
 * --------------------------------------------------------- */
void *mm_malloc(size_t size) {
    size_t asize;      /* 调整后的大小 */
    size_t extendsize; /* 需要扩展的大小 */
    char *bp;
    
    /* 处理零大小请求 */
    if (size == 0) {
        return NULL;
    }
    
    /* 调整大小：头部8字节 + 对齐 */
    if (size <= DSIZE) {
        asize = MIN_BLOCK;              /* 最小块：16字节 */
    } else {
        asize = ALIGN(size + DSIZE);    /* 大小 + 头部/脚部 */
    }
    
    /* 在空闲链表中搜索合适的块 */
    if ((bp = find_fit(asize)) != NULL) {
        place(bp, asize);
        return bp;
    }
    
    /* 没有找到合适的块，扩展堆 */
    extendsize = MAX(asize, CHUNKSIZE);
    if ((bp = extend_heap(extendsize)) == NULL) {
        return NULL;
    }
    
    place(bp, asize);
    return bp;
}

/* ---------------------------------------------------------
 * find_fit - 最佳适配搜索
 * --------------------------------------------------------- */
static void *find_fit(size_t asize) {
    int start_index = get_list_index(asize);
    
    /* 从对应大小类开始搜索 */
    int i;
    for (i = start_index; i < LIST_SIZE; i++) {
        void *bp = free_lists[i];
        
        /* 在该链表中搜索最佳适配 */
        while (bp != NULL) {
            size_t block_size = GET_SIZE(HDRP(bp));
            
            if (block_size >= asize) {
                /* 找到合适的块，返回 */
                return bp;
            }
            bp = *((void **)bp + 1);  /* 下一个块 */
        }
    }
    
    return NULL;  /* 没有找到合适的块 */
}

/* ---------------------------------------------------------
 * place - 放置分配块（分割策略）
 * --------------------------------------------------------- */
static void place(void *bp, size_t asize) {
    size_t block_size = GET_SIZE(HDRP(bp));
    
    /* 从空闲链表中移除 */
    remove_free_block(bp);
    
    /* 计算剩余空间 */
    size_t remaining = block_size - asize;
    
    if (remaining >= MIN_BLOCK) {
        /* 分割块：前面部分分配，后面部分空闲 */
        PUT(HDRP(bp), PACK(asize, 1));
        PUT(FTRP(bp), PACK(asize, 1));
        
        /* 创建剩余的空闲块 */
        void *remaining_bp = NEXT_BLKP(bp);
        PUT(HDRP(remaining_bp), PACK(remaining, 0));
        PUT(FTRP(remaining_bp), PACK(remaining, 0));
        
        /* 插入剩余块到空闲链表 */
        insert_free_block(remaining_bp);
    } else {
        /* 不分割，使用整个块 */
        PUT(HDRP(bp), PACK(block_size, 1));
        PUT(FTRP(bp), PACK(block_size, 1));
    }
}

/* ---------------------------------------------------------
 * mm_free - 释放内存
 * --------------------------------------------------------- */
void mm_free(void *ptr) {
    if (ptr == NULL) {
        return;
    }
    
    size_t size = GET_SIZE(HDRP(ptr));
    
    /* 标记为空闲 */
    PUT(HDRP(ptr), PACK(size, 0));
    PUT(FTRP(ptr), PACK(size, 0));
    
    /* 合并相邻的空闲块 */
    ptr = coalesce(ptr);
    
    /* 插入空闲链表 */
    insert_free_block(ptr);
}

/* ---------------------------------------------------------
 * coalesce - 合并相邻空闲块
 * --------------------------------------------------------- */
static void *coalesce(void *bp) {
    void *prev = PREV_BLKP(bp);
    void *next = NEXT_BLKP(bp);
    
    int prev_alloc = GET_ALLOC(HDRP(prev));
    int next_alloc = GET_ALLOC(HDRP(next));
    size_t size = GET_SIZE(HDRP(bp));
    
    /* 情况1：前后都已分配，不合并 */
    if (prev_alloc && next_alloc) {
        return bp;
    }
    
    /* 情况2：前已分配，后空闲 */
    if (prev_alloc && !next_alloc) {
        remove_free_block(next);
        size += GET_SIZE(HDRP(next));
        PUT(HDRP(bp), PACK(size, 0));
        PUT(FTRP(bp), PACK(size, 0));
    }
    
    /* 情况3：前空闲，后已分配 */
    else if (!prev_alloc && next_alloc) {
        remove_free_block(prev);
        size += GET_SIZE(HDRP(prev));
        PUT(FTRP(bp), PACK(size, 0));
        PUT(HDRP(prev), PACK(size, 0));
        bp = prev;
    }
    
    /* 情况4：前后都空闲 */
    else if (!prev_alloc && !next_alloc) {
        remove_free_block(prev);
        remove_free_block(next);
        size += GET_SIZE(HDRP(prev)) + GET_SIZE(HDRP(next));
        PUT(HDRP(prev), PACK(size, 0));
        PUT(FTRP(next), PACK(size, 0));
        bp = prev;
    }
    
    return bp;
}

/* ---------------------------------------------------------
 * mm_realloc - 重新分配内存（优化版）
 * --------------------------------------------------------- */
void *mm_realloc(void *ptr, size_t size) {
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
        asize = MIN_BLOCK;
    } else {
        asize = ALIGN(size + DSIZE);
    }
    
    /* 获取当前块信息 */
    size_t oldsize = GET_SIZE(HDRP(ptr));
    
    /* 情况1：当前块足够大 */
    if (oldsize >= asize) {
        /* 如果剩余空间足够大，可以分割 */
        if ((oldsize - asize) >= MIN_BLOCK) {
            PUT(HDRP(ptr), PACK(asize, 1));
            PUT(FTRP(ptr), PACK(asize, 1));
            
            void *remaining = NEXT_BLKP(ptr);
            PUT(HDRP(remaining), PACK(oldsize - asize, 0));
            PUT(FTRP(remaining), PACK(oldsize - asize, 0));
            
            insert_free_block(remaining);
        }
        return ptr;
    }
    
    /* 情况2：可以与后面的空闲块合并 */
    void *next = NEXT_BLKP(ptr);
    if (!GET_ALLOC(HDRP(next)) && 
        (oldsize + GET_SIZE(HDRP(next))) >= asize) {
        
        remove_free_block(next);
        size_t combined = oldsize + GET_SIZE(HDRP(next));
        
        PUT(HDRP(ptr), PACK(combined, 1));
        PUT(FTRP(ptr), PACK(combined, 1));
        
        /* 如果合并后还有剩余，分割 */
        if ((combined - asize) >= MIN_BLOCK) {
            PUT(HDRP(ptr), PACK(asize, 1));
            PUT(FTRP(ptr), PACK(asize, 1));
            
            void *remaining = NEXT_BLKP(ptr);
            PUT(HDRP(remaining), PACK(combined - asize, 0));
            PUT(FTRP(remaining), PACK(combined - asize, 0));
            
            insert_free_block(remaining);
        }
        return ptr;
    }
    
    /* 情况3：需要分配新块并复制数据 */
    void *newptr = mm_malloc(size);
    if (newptr == NULL) {
        return NULL;
    }
    
    /* 计算复制大小（减去头部大小） */
    size_t copySize = oldsize - DSIZE;
    if (size < copySize) {
        copySize = size;
    }
    
    memcpy(newptr, ptr, copySize);
    mm_free(ptr);
    
    return newptr;
}

/* ---------------------------------------------------------
 * mm_check - 堆一致性检查器（必须实现！）
 * --------------------------------------------------------- */
int mm_check(void) {
    int errors = 0;
    
    printf("\n=== 堆一致性检查 ===\n");
    
    /* 检查1：空闲链表中的块都标记为空闲 */
    int i;
    for (i = 0; i < LIST_SIZE; i++) {
        void *bp = free_lists[i];
        while (bp != NULL) {
            if (GET_ALLOC(HDRP(bp))) {
                printf("错误：链表%d中的块%p标记为已分配\n", i, bp);
                errors++;
            }
            
            /* 检查边界标签一致性 */
            if (GET(HDRP(bp)) != GET(FTRP(bp))) {
                printf("错误：块%p头部和脚部不一致\n", bp);
                errors++;
            }
            
            bp = *((void **)bp + 1);
        }
    }
    
    /* 检查2：没有相邻的空闲块（应该被合并） */
    void *current = (char *)mem_heap_lo() + 2*WSIZE;
    while (GET_SIZE(HDRP(current)) > 0) {
        void *next = NEXT_BLKP(current);
        
        if (!GET_ALLOC(HDRP(current)) && !GET_ALLOC(HDRP(next)) && 
            GET_SIZE(HDRP(current)) > 0 && GET_SIZE(HDRP(next)) > 0) {
            printf("错误：相邻空闲块%p和%p未被合并\n", current, next);
            errors++;
        }
        
        current = next;
    }
    
    /* 检查3：堆边界 */
    if (GET((char *)mem_heap_lo() + WSIZE) != PACK(DSIZE, 1)) {
        printf("错误：序言块损坏\n");
        errors++;
    }
    
    if (GET_ALLOC(HDRP((char *)mem_heap_hi() - 3*WSIZE)) != 1) {
        printf("错误：结尾块损坏\n");
        errors++;
    }
    
    if (errors == 0) {
        printf("✓ 堆检查通过\n");
        return 1;
    } else {
        printf("✗ 发现%d个错误\n", errors);
        return 0;
    }
}

/* ---------------------------------------------------------
 * 调试函数（提交前注释掉）
 * --------------------------------------------------------- */
static void print_heap_debug(void) {
    #ifdef DEBUG
    printf("\n=== 堆状态调试 ===\n");
    void *bp = (char *)mem_heap_lo() + 2*WSIZE;
    
    while (GET_SIZE(HDRP(bp)) > 0) {
        printf("块 %p: 大小=%zu, 分配=%d\n", 
               bp, GET_SIZE(HDRP(bp)), GET_ALLOC(HDRP(bp)));
        bp = NEXT_BLKP(bp);
    }
    #endif
}