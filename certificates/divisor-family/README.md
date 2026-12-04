# Four-pass tables with a common divisor

For legal tables $(dH,dG,d,1)$, $d\ge2$, the first three passes act independently on the residue classes modulo $d$ under the uniform input law. The final pass adds a cross-class cost determined by the class occupancies. The formal decomposition treats the shift and key comparison counters separately at every integer $n$.

For fixed $d$, each optimized mean is $f(d)n^{3/2}+O_d(n^{5/4})$. Over the whole displayed family, every sufficiently large exact minimizer has $d=2$, and $0.5867418<f(2)<0.5867796$. [Pinned mathematical definitions and Lean proofs](https://github.com/EternalYMZ/Optimal-mean-costs-of-three-pass-Shellsort/tree/f03e63288fade4470151e883aae44dfd6a7edf57/audit/p01-paper)

Run `python -B check_finite.py` with Python 3.10 or newer. The independent program compares final-pass formulas to 455,347 direct permutation/gap executions. The seven selected joint-law cases cover 811,561 uniform input permutations, comparing exact integer multiplicities for every pair of counts. [Finite replay](finite-replay.json) · [Independent Lean and Nanoda receipt](four-finite-kernels.json)
