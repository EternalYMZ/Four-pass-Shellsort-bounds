# Project S · P03 · Four-pass Shellsort bounds

Miaozhen Yu (俞缪臻) · [Project S directory](https://github.com/EternalYMZ/Project-S)

For tables $(dH,dG,d,1)$ with $d\ge2$ and $n>dH>dG>d$, the optimum for each of the two mean costs is $f(2)n^{3/2}+O(n^{5/4})$, where $0.5867418<f(2)<0.5867796$. Every sufficiently large exact minimizer has $d=2$. P01 contains the finite residue-class decomposition, the proof for arbitrary $n\bmod d$, and the characterization of all asymptotically optimal tables in this family. [Pinned Lean results and replay commands](https://github.com/EternalYMZ/Optimal-mean-costs-of-three-pass-Shellsort/tree/f03e63288fade4470151e883aae44dfd6a7edf57/audit/p01-paper)

Exact fiber packing and source placement track long and short chains through each residue class. For e = gcd(h,g), d = gcd(g,k), gcd(h,g,k) = 1 and r = n mod h, the maximum common complete-block count for one multiplicity table used on every fiber is d(floor(r/g) + floor((h-r)/g)), at least d(floor(h/g)-1). The exact per-fiber and common-table statements are in [ExactFiberPacking.lean](Shellsort/ExactFiberPacking.lean). The probabilistic transfer to an unrestricted four-pass lower bound remains open.

The research note bounds how state and bucket errors accumulate across a predetermined gap word. It gives a quadratic pointwise example on strictly decreasing gaps and an exact uniform-mean obstruction on a separate word with an increasing step. The separate unrestricted analytical lower bound has exponent $29/21$ with a logarithmic loss. The $25/18$ general matching lower bound remains a candidate. [Accumulated errors](research/2026-11-25/README.md) · [Unrestricted lower-bound record](https://github.com/EternalYMZ/Project-S/blob/main/research/2026-11-25/subsorting.md) · [Four-pass finite replay](certificates/divisor-family/)

## Check the Lean statements

With Git and elan installed, run from the repository root:

```sh
lake exe cache get
lake build
```

[Shellsort.lean](Shellsort.lean) imports the included modules and prints the selected statements and their axioms. Sources and dependency revisions are pinned. Supporting modules may also occur in other paper repositories.

## Proof guide

[Read the proof guide](brief.md). ExactFiberPacking gives the finite residue-fiber packing calculation.
