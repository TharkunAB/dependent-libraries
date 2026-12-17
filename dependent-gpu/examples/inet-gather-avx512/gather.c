#include <immintrin.h>
#include <stdint.h>

/* The caller supplies packed cells and valid root links, or UINT32_MAX. */
void inet_gather_roots(uint32_t grid, const uint32_t *restrict cells,
                      uint32_t cell_words, const uint32_t *restrict roots,
                      uint32_t nroots, uint32_t *restrict tags, uint32_t tag_len,
                      uint32_t *restrict values, uint32_t value_len)
{
    (void)tag_len;
    (void)value_len;
    uint32_t threads = grid * 64u;
    uint32_t count = nroots < threads ? nroots : threads;

    /* Gather indices are signed. Preserve the scalar semantics for large arenas. */
    if (cell_words > INT32_MAX) {
        for (uint32_t i = 0; i < count; ++i) {
            uint32_t ep = cells[roots[i] * 4u + 1u];
            tags[i] = ep == UINT32_MAX ? 0u : cells[ep & ~3u];
            values[i] = ep == UINT32_MAX ? 0u : cells[(ep & ~3u) + 2u];
        }
        return;
    }

    const __m512i zero = _mm512_setzero_si512();
    const __m512i one = _mm512_set1_epi32(1);
    const __m512i two = _mm512_set1_epi32(2);
    const __m512i none = _mm512_set1_epi32(-1);
    const __m512i cell_mask = _mm512_set1_epi32(-4);
    /* Match the generated kernel's parallel threshold and execution policy. */
    #pragma omp parallel for schedule(static) if (grid >= 2048u)
    for (uint32_t base = 0; base < count; base += 16) {
        uint32_t remaining = count - base;
        __mmask16 lanes = remaining >= 16 ? UINT16_MAX : (1u << remaining) - 1u;
        __m512i root = _mm512_maskz_loadu_epi32(lanes, roots + base);
        __m512i link_index = _mm512_add_epi32(_mm512_slli_epi32(root, 2), one);
        __m512i ep = _mm512_mask_i32gather_epi32(none, lanes, link_index, cells, 4);
        __mmask16 linked = _mm512_cmpneq_epi32_mask(ep, none);
        __m512i cell = _mm512_and_si512(ep, cell_mask);
        __m512i tag = _mm512_mask_i32gather_epi32(zero, linked, cell, cells, 4);
        __m512i val = _mm512_mask_i32gather_epi32(
            zero, linked, _mm512_add_epi32(cell, two), cells, 4);
        _mm512_mask_storeu_epi32(tags + base, lanes, tag);
        _mm512_mask_storeu_epi32(values + base, lanes, val);
    }
}
