# P03 · Four-pass Shellsort bounds

This research chronology uses the dates of the underlying project records. Where a public Git commit is cited, its recorded timestamp is shown in UTC. The model is ordinary linear-insertion Shellsort on a uniform permutation of distinct keys with a predetermined table $n>h>g>k>1$, followed by gap 1. The shift and comparison means are minimized separately.

## 2026-11-17 · Explicit upper construction and the lower-bound problem

The construction used three preliminary gap scales $n^{11/18}$, $n^{5/12}$, and $n^{2/9}$. A controlled arithmetic choice aligns complete source groups. The final insertion cost is bounded by integrating threshold discrepancies, including the effect of unequal first-pass chain lengths. The first pass has mean of order $n^{25/18}$, giving the scale to match in a lower bound for optimal tables. The lower-bound program identified large adjacent common divisors and repeated visits around a residue cycle as distinct obstacles. [Explicit construction and exact generator](https://github.com/EternalYMZ/Four-pass-Shellsort-bounds/blob/9ac02e6fd/research/unrestricted/README.md)

## 2026-11-21T11:41:24Z · Residue packing and finite formal interfaces

The public Lean snapshot isolated finite source-placement and packing questions inside the residual classes. Counting complete blocks of long and short chains gives a uniform multiplicity available to all fibers. Later formal refinements retain each fiber's exact count and the maximum common count. These statements supply combinatorial input for estimates of the true third-pass and terminal states. [Initial formal snapshot](https://github.com/EternalYMZ/Four-pass-Shellsort-bounds/commit/6bc015e6b) · [Exact fiber-packing statements](https://github.com/EternalYMZ/Four-pass-Shellsort-bounds/blob/9ac02e6fd/Shellsort/ExactFiberPacking.lean)

## 2026-11-24 · Analytical lower bound for all four-pass tables

Four scale estimates for the executed costs combine with weights $5,4,4,8$. Their product cancels the gap parameters and gives exponent $29/21$. The terminal discrepancy estimate supplies the logarithmic factor. The recorded all-gap lower bound is $2^{-2048}n^{29/21}/[\ln(16n)]^{2/21}$. The upper construction gives $O(n^{25/18})$ for both mean costs. The exact arithmetic replay checks the assembly constants. A matching unrestricted exponent $25/18$ remains a candidate. [Bounds, proof ingredients, and arithmetic replay](https://github.com/EternalYMZ/Four-pass-Shellsort-bounds/blob/9ac02e6fd/research/unrestricted/README.md)

## 2026-11-25T14:15:57Z · Propagation of state approximation error

The analysis tracked how bucket and state errors accumulate across a fixed word. One explicit example attains quadratic accumulation in a pointwise bound for strictly decreasing gaps. A separate word with an increasing step supplies an obstruction in the uniform mean. The two examples have different gap and input hypotheses. [Accumulated-error milestone](https://github.com/EternalYMZ/Four-pass-Shellsort-bounds/commit/6b1651a52) · [Results and examples](https://github.com/EternalYMZ/Four-pass-Shellsort-bounds/blob/9ac02e6fd/research/2026-11-25/README.md)

## 2026-12-01T08:17:40Z · Exact optimum in the common-divisor family

For $(dH,dG,d,1)$, $d\ge2$, the first three passes preserve residue membership modulo $d$ and finish sorting each residue subsequence. The exact cost splits into within-class three-pass costs and a final cross-class cost. Lean proves that the free-divisor optimum within this family is $f(2)n^{3/2}+O(n^{5/4})$ for each mean, with $0.5867418<f(2)<0.5867796$. Every sufficiently large exact minimizer in this family has $d=2$. [Repository milestone](https://github.com/EternalYMZ/Four-pass-Shellsort-bounds/commit/fb2517dab) · [Pinned Lean proofs in P01](https://github.com/EternalYMZ/Optimal-mean-costs-of-three-pass-Shellsort/tree/f03e63288/audit/p01-paper)

## 2026-12-04T23:21:29Z · Public evidence for the two optimization domains

The public record pairs the restricted family's Lean proof and finite joint-law replay with the unrestricted analytical bounds and exact gap generator. The restricted family has order $n^{3/2}$. The unrestricted upper table achieves the smaller order $n^{25/18}$, and the unrestricted lower bound has exponent $29/21$ with the stated logarithmic correction. [Public bounds snapshot](https://github.com/EternalYMZ/Four-pass-Shellsort-bounds/commit/9ac02e6fd) · [Divisor-family finite replays](https://github.com/EternalYMZ/Four-pass-Shellsort-bounds/tree/9ac02e6fd/certificates/divisor-family)
