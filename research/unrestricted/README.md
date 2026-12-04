# Uniform mean bounds for all four-pass Shellsort tables

Fix $n>h>g>k>1$, choose $(h,g,k,1)$ before reading the input, and use ordinary linear insertion along every gap chain on a uniform permutation of distinct keys. Let $M$ count successful right shifts and $C$ count key comparisons. Write $M_n^*$ and $C_n^*$ for the two means minimized separately over all legal four-pass tables. The current analytical results give, for an absolute constant $K$ and all sufficiently large $n$,

$$
2^{-2048}\frac{n^{29/21}}{[\ln(16n)]^{2/21}}
\le M_n^*\le C_n^*\le K n^{25/18}.
$$

The lower bound applies to every legal table for all $n\ge5$, with no coprimality restriction. The upper bound uses one explicit length-dependent table, whose mean is $\Theta(n^{25/18})$. A matching unrestricted $\Omega(n^{25/18})$ is a candidate. The two exponents differ by $1/126$.

## Explicit upper construction

Set $u=\lfloor n^{1/36}\rfloor$, $k=u^8$, and let $c$ be the integer nearest to $k(\sqrt5-1)/2$. Take the least $L\ge u^7$ with $\gcd(c,kL+1)=1$, put $g=kL+1$ and $h=u^7g+c$. The arithmetic selection gives $g\asymp u^{15}$ and $h\asymp u^{22}$. The first pass alone has mean $\Theta(n^2/h)=\Theta(u^{50})$. The other two preliminary passes use upper bounds from displacement and the chain lengths.

For the final pass, the first three passes can be tracked using the counts of keys below a fixed threshold in each chain. The proof uses the covariance of the complete groups of first-pass chains and the effect of one extra key in the long chains. The original source labels of the long chains are consecutive, so at most one of the complete groups contains both lengths. Charging that group's centered fluctuation and its conditional mean gives the same bound for arbitrary $n\bmod h$. The integrated absolute discrepancy is $O(u^{14})$ and hence the last pass is $O(nu^{14})$ in mean. A fixed four-pass schedule satisfies $M\le C\le M+4n$ pointwise. The generator below uses exact integer arithmetic to implement the displayed gap choice. [Generator](generate_gaps.py)

## Lower bound uniform over all gaps

The published research record for the November 24 analytical derivation tracks both lengths of the actual source chains, including complete runs around a residue cycle. On the remaining range of gap parameters, the argument combines four lower-bound scales:

$$
A=n^2/h,\qquad B=n^{3/2}\sqrt h/g,\qquad
C_0=n^{5/4}h^{1/4}\sqrt g/k,\qquad D_0=n\sqrt{k}(hg)^{1/4}.
$$

Their weighted product is $A^5B^4C_0^4D_0^8=n^{29}$. The last scale carries a factor $[\ln(16n)]^{-1/4}$ before taking the weighted mean, yielding the exponent $2/21$ on the logarithm. The hard cases allow large $\gcd(h,g)$ and repeated visits of the first-pass prefix to residues. The estimates split those cases by the modulus $g/\gcd(h,g)$ relative to $\sqrt{\lfloor n/h\rfloor}$ and then turn the true threshold discrepancy into actual insertion shifts. The Python replay checks the rational exponents and finite-range constants used in this assembly. The all-gap analytical inequalities use the accompanying derivation. [Analytical record](https://github.com/EternalYMZ/Project-S/blob/main/research/2026-11-25/subsorting.md#四趟下界的复核边界) · [Arithmetic checker](check_uniform_constant.py) · [Expected result](check_uniform_constant.json)

The common-divisor family $(dH,dG,d,1)$ has its own exact optimization, which is formalized in Lean. Its optimum has order $n^{3/2}$. The unrestricted construction above has $\gcd(g,k)=1$ and uses different gap tables. [Divisor-family results](../../certificates/divisor-family/)
