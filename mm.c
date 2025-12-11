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
#include <sys/mman.h>

#include "mm.h"
#include "memlib.h"

/*********************************************************
 * NOTE TO STUDENTS: Before you do anything else, please
 * provide your team information in the following struct.
 ********************************************************/
team_t team = {
    /* Team name */
    "TJU",
    /* First member's full name */
    "3024244106",
    /* First member's email address */
    "xinghan830@qq.com",
    /* Second member's full name (leave blank if none) */
    "",
    /* Second member's email address (leave blank if none) */
    ""};

// #define DEBUG
/* single word (4) or double word (8) alignment */
#define ALIGNMENT 8

/* rounds up to the nearest multiple of ALIGNMENT */
#define ALIGN(size) (((size) + (ALIGNMENT - 1)) & ~0x7)

#define SIZE_T_SIZE (ALIGN(sizeof(size_t)))

// 指向堆的起始位置
static char *heap_listp = 0;
// 指向显式链表的起始位置
static char *global_list_start_ptr;

/* ========================= Macros ========================= */

#define ALLOCATED 1
#define FREE 0

#define WSIZE 4       // 4bytes = 字
#define DSIZE 8       // 8bytes = 双字
#define CHUNKSIZE (1 << 12) /* 初始化堆大小 */

#define MAX(x, y) ((x) > (y) ? (x) : (y))
#define MIN(x, y) ((x) < (y) ? (x) : (y))

// 利用有效负载为8的倍数，最低位存放分配标志位（ALLOC）
#define PACK(size, alloc) ((size) | (alloc))

/* 在 p 地址处读写一个字 */
#define GET(p) (*(unsigned int *)(p))
#define PUT(p, val) (*(unsigned int *)(p) = (unsigned int)val)

/* 获得 block 的 Size 或 Alloc 信息 */
#define GET_SIZE(p) (GET(p) & ~0x7)
#define GET_ALLOC(p) (GET(p) & 0x1)

/* 获取 block 的 header 和 footer */
#define HDRP(bp) ((char *)(bp) - WSIZE)
    // 减去 DSIZE 是因为头部尾部各占一个字 WSIZE
#define FTRP(bp) ((char *)(bp) + GET_SIZE(HDRP(bp)) - DSIZE)

/* 获得给定block块的前驱或后继块 */
    // PREV只对空闲块有效
#define PREV_BLKP(bp) ((char *)(bp) - GET_SIZE(((char *)(bp) - DSIZE)))
#define NEXT_BLKP(bp) ((char *)(bp) + GET_SIZE(HDRP(bp)))

/* 获得当前\后继\前驱块大小 */
#define CRT_BLKSZ(bp) GET_SIZE(HDRP(bp))
#define NEXT_BLKSZ(bp) GET_SIZE(HDRP(NEXT_BLKP(bp)))
#define PREV_BLKSZ(bp) GET_SIZE(HDRP(PREV_BLKP(bp)))

/* 块链表前驱后继 */
#define PRED(bp) ((char *)(bp) + WSIZE)
#define SUCC(bp) ((char *)bp)

/* 获取块链表前驱后继 */
#define PRED_BLKP(bp) (GET(PRED(bp)))
#define SUCC_BLKP(bp) (GET(SUCC(bp)))

/* 大小类总类数 */
// 从2^4,2^5....类推
#define SEG_LEN 15

/*辅助函数原型*/

// 扩展堆，对齐size，并执行合并，返回bp指针
static void *extend_heap(size_t);

// 对bp指向块进行前后合并，返回bp指针 
static void *coalesce(void *);

// 由大小获得大小类序号 
static int get_index(size_t);       // 得到块索引

// 对块大小进行对齐，留出首尾空间，返回真实分配大小 
static size_t adjust_alloc_size(size_t);   // 调整对齐

// 寻找适配，返回适配到的空闲块指针,使用首次适配 
static void *find_fit(size_t, int);

// 放置块，若剩余后部大于一个最小块大小(16 bytes)就进行分割 
static void *place(char *, size_t);

// 堆一致性检验
int mm_check(void);

// 插入块
static void block_insert(char *);

// 删除块
static void block_delete(char *);

/* 辅助函数的具体实现（按顺序）*/

static void *extend_heap(size_t asize)
{
    char *bp;

    if ((long)(bp = mem_sbrk(asize)) == -1)
    {
        // Alloc Error
        return NULL;
    }

    /* 初始化空闲块和结尾块的结构 */
    PUT(HDRP(bp), PACK(asize, FREE));            // 头
    PUT(FTRP(bp), PACK(asize, FREE));            // 尾
    PUT(HDRP(NEXT_BLKP(bp)), PACK(0, ALLOCATED));// 结尾块的尾

    return coalesce(bp);
}

static void *coalesce(void *bp)
{
    size_t prev_alloc = GET_ALLOC(FTRP(PREV_BLKP(bp)));
    size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(bp)));
    size_t size = CRT_BLKSZ(bp);

    if (prev_alloc && next_alloc)
    { /* 前后非空闲 */
        block_insert(bp);
        return bp;
    }
    /* 后面的块空闲 */
    else if (prev_alloc && !next_alloc)
    {
        // 将当前块的大小与后继空闲块的大小相加
        size += NEXT_BLKSZ(bp);
        // 删除后继空闲块，合并到当前块
        block_delete(NEXT_BLKP(bp));
        // 更新当前块的头和尾，标记为空闲并更新大小
        PUT(HDRP(bp), PACK(size, FREE));
        PUT(FTRP(bp), PACK(size, FREE));
        // 清除当前块的前驱和后继指针
        PUT(PRED(bp), NULL);
        PUT(SUCC(bp), NULL);
    }

    /* 前面的块空闲 */
    else if (!prev_alloc && next_alloc)
    {
        // 将当前块的大小与前驱空闲块的大小相加
        size += PREV_BLKSZ(bp);
        // 删除前驱空闲块，合并到当前块
        block_delete(PREV_BLKP(bp));
        // 更新当前块的尾部和前驱空闲块的头部，标记为空闲并更新大小
        PUT(FTRP(bp), PACK(size, FREE));
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, FREE));
        // 更新指针，指向新的前驱空闲块（即合并后的当前块）
        bp = PREV_BLKP(bp);
        // 清除新的前驱空闲块的前驱和后继指针
        PUT(PRED(bp), NULL);
        PUT(SUCC(bp), NULL);
    }

    /* 前一个块和后一个块均是空闲的 */
    else
    {
        // 将当前块的大小与前后空闲块的大小相加
        size += NEXT_BLKSZ(bp) + PREV_BLKSZ(bp);
        // 删除前后空闲块，合并到当前块
        block_delete(NEXT_BLKP(bp));
        block_delete(PREV_BLKP(bp));
        // 更新前驱空闲块的头部和后继空闲块的尾部，标记为空闲并更新大小
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, FREE));
        PUT(FTRP(NEXT_BLKP(bp)), PACK(size, FREE));
        // 更新指针，指向新的前驱空闲块（即合并后的当前块）
        bp = PREV_BLKP(bp);
        // 清除新的前驱空闲块的前驱和后继指针
        PUT(PRED(bp), NULL);
        PUT(SUCC(bp), NULL);
    }
    block_insert(bp);
    return bp;
}

/* 统计所有 trace 的 malloc & relloc 频率尖峰与尝试调整得到该界限 */
static int get_index(size_t size)
{
    if (size <= 24)
        return 0;
    if (size <= 32)
        return 1;
    if (size <= 64)
        return 2;
    if (size <= 80)
        return 3;
    if (size <= 120)
        return 4;
    if (size <= 240)
        return 5;
    if (size <= 480)
        return 6;
    if (size <= 960)
        return 7;
    if (size <= 1920)
        return 8;
    if (size <= 3840)
        return 9;
    if (size <= 7680)
        return 10;
    if (size <= 15360)
        return 11;
    if (size <= 30720)
        return 12;
    if (size <= 61440)
        return 13;
    else
        return 14;
}

static size_t adjust_alloc_size(size_t size)
{
    /* 调整块大小 （动态计算）*/
if (size <= DSIZE)
    return 2 * DSIZE;
else
    return DSIZE * ((size + (DSIZE) + (DSIZE - 1)) / DSIZE);

// Code Never Went Here
return 0;
}

static void *find_fit(size_t size, int seg_idx)
{
    // 遍历所有大小类别的空闲块链表
    while (seg_idx < SEG_LEN)
    {
        // 计算当前大小类别的链表的起始地址
        char *root = global_list_start_ptr + seg_idx * WSIZE;
        // 获取当前链表的第一个块
        char *bp = (char *)SUCC_BLKP(root);

        // 遍历当前链表中的所有块
        while (bp)
        {
            // 检查当前块的大小是否满足分配请求
            if ((size_t)CRT_BLKSZ(bp) >= size)
                // 如果找到足够大的块，返回这个块
                return bp;

            // 移动到链表中的下一个块
            bp = (char *)SUCC_BLKP(bp);
        }
        // 没有找到，移动到下一个类
        seg_idx++;
    }
    // 没有找到，返回NULL
    return NULL;
}

static void *place(char *bp, size_t asize)
{
    size_t blk_size = CRT_BLKSZ(bp); // 当前块的大小
    size_t rm_size = blk_size - asize; //计算当前块分割后剩余的大小

    // 如果空闲，则从空闲链表中删除该块
    if (!GET_ALLOC(HDRP(bp)))
        block_delete(bp);

    // 检查剩余的块大小是否足够分割（至少要大于等于两个双字）
    if (rm_size >= 2 * DSIZE)
    {
        // 如果请求的大小大于64字节
        if (asize > 64)
        {
            // 更新当前块的头部和尾部
            PUT(HDRP(bp), PACK(rm_size, FREE));
            PUT(FTRP(bp), PACK(rm_size, FREE));
            // 设置下一个块的头部和尾部
            PUT(HDRP(NEXT_BLKP(bp)), PACK(asize, ALLOCATED));
            PUT(FTRP(NEXT_BLKP(bp)), PACK(asize, ALLOCATED));
            // 将当前块插入到空闲链表中
            block_insert(bp);
            // 返回下一个块的指针
            return NEXT_BLKP(bp);
        }
        else
        {            
            // 更新当前块的头部和尾部，标记为已分配，并设置其大小
            PUT(HDRP(bp), PACK(asize, ALLOCATED));
            PUT(FTRP(bp), PACK(asize, ALLOCATED));
            // 更新下一个块的头部和尾部，标记为免费，并设置剩余块的大小
            PUT(HDRP(NEXT_BLKP(bp)), PACK(rm_size, FREE));
            PUT(FTRP(NEXT_BLKP(bp)), PACK(rm_size, FREE));

            // 合并下一个块（如果它是空闲的）
            coalesce(NEXT_BLKP(bp));
        }
    }
    else
    {
        // 如果剩余块的大小不足以分割
        // 更新当前块的头部和尾部，标记为已分配，并设置其原始大小
        PUT(HDRP(bp), PACK(blk_size, ALLOCATED));
        PUT(FTRP(bp), PACK(blk_size, ALLOCATED));
    }
    return bp;
}

int mm_check(void){
    char *bp = heap_listp; // 指向堆的起始位置

    // 检查每个空闲链表中的块是否标记为free
    int j;
    for (j = 0; j < SEG_LEN; j++)
    {
        char *listp = (char *)GET(global_list_start_ptr + j * DSIZE);
        while (listp != NULL)
        {
            assert(GET_ALLOC(HDRP(listp)) == FREE);
            listp = NEXT_BLKP(listp);
        }
    }

    // 检查是否存在任何未经合并的连续空闲块
    bp = heap_listp;
    while (bp != NULL)
    {
        if (GET_ALLOC(HDRP(bp)) == FREE)
        {
            char *next_bp = NEXT_BLKP(bp);
            if (next_bp != NULL)
            {
                assert(GET_ALLOC(HDRP(next_bp)) == ALLOCATED);
            }
            bp = next_bp;
        }
        else
        {
            bp = NEXT_BLKP(bp);
        }
    }

    // 检查每个空闲块实际上是否都在空闲列表中
    bp = heap_listp;
    while (bp != NULL)
    {
        if (GET_ALLOC(HDRP(bp)) == ALLOCATED)
        {
            bp = NEXT_BLKP(bp);
        }
        else
        {
            char *listp = (char *)GET(global_list_start_ptr + (GET_SIZE(HDRP(bp)) - DSIZE) / CHUNKSIZE * DSIZE);
            while (listp != NULL)
            {
                if (listp == bp)
                {
                    break;
                }
                listp = NEXT_BLKP(listp);
            }
            assert(listp == bp); // If we didn't break, the block is not in the free list
            bp = NEXT_BLKP(bp);
        }
    }

    // 检查空闲列表中的指针是否指向有效的空闲块
    int k;
    for (k = 0; k < SEG_LEN; k++)
    {
        char *listp = (char *)GET(global_list_start_ptr + k * DSIZE);
        while (listp != NULL)
        {
            assert(GET_ALLOC(HDRP(listp)) == FREE);
            listp = NEXT_BLKP(listp);
        }
    }

    // 检查已分配的块是否存在重叠现象
    bp = heap_listp;
    while (bp != NULL)
    {
        if (GET_ALLOC(HDRP(bp)) == ALLOCATED)
        {
            char *next_bp = NEXT_BLKP(bp);
            if (next_bp != NULL)
            {
                assert((char *)bp + GET_SIZE(HDRP(bp)) <= (char *)next_bp);
            }
            bp = next_bp;
        }
        else
        {
            bp = NEXT_BLKP(bp);
        }
    }

    // 检查堆块中的指针是否指向有效的堆地址
    bp = heap_listp;
    while (bp != NULL)
    {
        assert((char *)bp >= heap_listp && (char *)bp < heap_listp + CHUNKSIZE);
        bp = NEXT_BLKP(bp);
    }

    // 如果所有检查都通过，返回1
    return 1;
}

/* block_insert - 插入块 */
static void block_insert(char *fbp)
{
    // 获得插入块所属大小类
    int seg_index = get_index(CRT_BLKSZ(fbp));
    char *root = global_list_start_ptr + seg_index * WSIZE;

    // 地址排序 - Address Order
    void *succ = root;

    while (SUCC_BLKP(succ))
    {
        succ = (char *)SUCC_BLKP(succ);
        if ((unsigned int)succ >= (unsigned int)fbp)
        {
            // 安装地址顺序插入空闲块
            // PRED_BLKP(succ) <-> fbp <-> succ
            char *tmp = succ;
            succ = (char *)PRED_BLKP(succ);
            PUT(SUCC(succ), fbp);
            PUT(PRED(fbp), succ);
            PUT(SUCC(fbp), tmp);
            PUT(PRED(tmp), fbp);

            return;
        }
    }

    // Base Case & Last Case
    // 当前大小类无空闲块 或者 在地址分配时当前空闲块地址最大被分配在最后
    PUT(SUCC(succ), fbp);
    PUT(PRED(fbp), succ);
    PUT(SUCC(fbp), NULL);
}

/* block_delete - 删除块 */
static void block_delete(char *fbp)
{
    // 一般情况订正前驱后继即可
    if (SUCC_BLKP(fbp) && PRED_BLKP(fbp))
    {   
        PUT(SUCC(PRED_BLKP(fbp)), SUCC_BLKP(fbp));
        PUT(PRED(SUCC_BLKP(fbp)), PRED_BLKP(fbp));
    }
    else if (PRED_BLKP(fbp))
    { // 链表尾的块
        PUT(SUCC(PRED_BLKP(fbp)), NULL);
    }

    PUT(SUCC(fbp), NULL);
    PUT(PRED(fbp), NULL);
}

/* 功能函数实现 */

/* mm_init - 初始化 */
int mm_init(void)
{
    int i;
    if ((heap_listp = mem_sbrk((SEG_LEN + 3) * WSIZE)) == (void *)-1)
        // 分配错误
        return -1;

    /* 空闲块 */
    for (i = 0; i < SEG_LEN; ++i)
        PUT(heap_listp + i * WSIZE, NULL); // 初始化空闲块大小类头指针

    /* 分配块 */
    PUT(heap_listp + (i + 0) * WSIZE, PACK(DSIZE, ALLOCATED)); /* 序言块头部 */
    PUT(heap_listp + (i + 1) * WSIZE, PACK(DSIZE, ALLOCATED)); /* 序言块尾部 */
    PUT(heap_listp + (i + 2) * WSIZE, PACK(0, ALLOCATED));     /* 结尾块头部 */

    global_list_start_ptr = heap_listp;
    heap_listp += (i + 1) * WSIZE; // 对齐到起始块有效载荷

    /* 扩展空栈至 CHUNKSIZE bytes */
    if (extend_heap(CHUNKSIZE) == NULL)
        // Alloc Error
        return -1;
    return 0;
}

/* mm_malloc - 分配块，首次适配 & 立即合并策略 */
void *mm_malloc(size_t size)
{
    size_t asize = adjust_alloc_size(size); /* 调整后的块大小 */
    size_t extendsize;               /* 扩展堆大小 */
    char *bp;

    /* Trivial Case */
    if (size == 0)
        return NULL;

    /* 寻找适配 */
    if ((bp = find_fit(asize, get_index(asize))) != NULL)
        return place(bp, asize);

    /* 未找到适配，分配更多堆空间 */
    extendsize = MAX(asize, CHUNKSIZE);
    if ((bp = extend_heap(extendsize)) == NULL)
        return NULL;

    return place(bp, asize);
}

/* mm_free - 释放块并立即合并 */
void mm_free(void *ptr)
{
    char *bp = ptr;
    size_t size = CRT_BLKSZ(bp);

    PUT(HDRP(bp), PACK(size, FREE));
    PUT(FTRP(bp), PACK(size, FREE));
    coalesce(bp);
}

/* mm_realloc - 重新分配 */
void *mm_realloc(void *ptr, size_t size)
{
    // 没有给定的内存块可以调整大小，直接分配
    if (ptr == NULL)
        return mm_malloc(size);

    // 如果 size 是 0，说明需要释放传入的内存块
    else if (size == 0)
    {
        mm_free(ptr);
        return NULL;
    }

    size_t asize = adjust_alloc_size(size); // 对齐

    // 获取当前内存块的大小
    size_t old_size = CRT_BLKSZ(ptr);

    // 声明一个新指针用于存放重新分配后的内存块地址
    char *newptr;

    // 如果调整后的大小与原内存块大小相同，则直接返回原指针
    if (old_size == asize)
        return ptr;

    // 获取前一个块和后一个块的分配状态
    size_t prev_alloc = GET_ALLOC(FTRP(PREV_BLKP(ptr)));
    size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(ptr)));

    // 获取后一个块的大小
    size_t next_size = NEXT_BLKSZ(ptr);

    // 获取后一个块的指针
    char *next_bp = NEXT_BLKP(ptr);

    // 计算当前块和后一个块的总大小
    size_t total_size = old_size;

    // 如果前一个块已被分配，后一个块是空闲的，并且有足够的空间合并
    if (prev_alloc && !next_alloc && (old_size + next_size >= asize))
    {
        // 后空闲，合并当前块和后一个块
        total_size += next_size;
        block_delete(next_bp);
        PUT(HDRP(ptr), PACK(total_size, ALLOCATED));
        PUT(FTRP(ptr), PACK(total_size, ALLOCATED));
        // 更新内存分配信息
        place(ptr, total_size);
    }
    // 如果没有后一个块，并且请求的新大小大于等于当前大小，尝试扩展内存
    else if (!next_size && asize >= old_size)
    {
        size_t extend_size = asize - old_size;
        // 尝试扩展内存
        if ((long)(mem_sbrk(extend_size)) == -1)
            return NULL;
        PUT(HDRP(ptr), PACK(total_size + extend_size, ALLOCATED));
        PUT(FTRP(ptr), PACK(total_size + extend_size, ALLOCATED));
        PUT(HDRP(NEXT_BLKP(ptr)), PACK(0, ALLOCATED));
        // 更新内存分配信息
        place(ptr, asize);
    }
    // 如果上述条件都不满足，分配一个新的内存块，并复制数据
    else
    {
        newptr = mm_malloc(asize);
        if (newptr == NULL)
            return NULL;
        // 复制数据到新的内存块
        memcpy(newptr, ptr, MIN(old_size, size));
        // 释放旧的内存块
        mm_free(ptr);
        // 返回新的内存块的指针
        return newptr;
    }
    // 如果所有的内存重新分配尝试都失败了，返回原指针
    return ptr;
}
