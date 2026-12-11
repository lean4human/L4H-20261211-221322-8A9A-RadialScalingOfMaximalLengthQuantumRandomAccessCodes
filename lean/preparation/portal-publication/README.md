# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can radial scaling improve Liabøtrø’s nonbinary maximal-length quantum random access codes?

## Original statement

    For each word $a=(a_{b,r})\in[d]^{(D+1)\times L}$ and real scale $K>0$, define the encoding matrix
    $$R_a=\frac{1}{n d^{m-1}}\sum_{b=1}^{D+1}\sum_{r=1}^{L}P_{b,r,a_{b,r}},\qquad
    \rho_a(K)=\frac{I_D}{D}+K\left(R_a-\frac{I_D}{D}\right).$$
    Use the same $K$ for every word and call $K$ admissible when $\rho_a(K)$ is positive semidefinite for every $a$. These matrices have trace one. Write $i=(b,r)$ for a setting. For each subset $S$ of at least two settings and each residue $J\in[d]$, the uniform average of $\rho_a(K)$ over all words satisfying $\sum_{i\in S}a_i\equiv J\pmod d$ is $I_D/D$. Thus the encoding is parity-oblivious in Liabøtrø’s sense. Each wrong outcome has probability $(1-K/n)/d<1/d$, and the worst-case probability of a correct outcome, over all words and settings, is
    $$p(K)=\min_{a,b,r}\operatorname{Tr}\bigl(\rho_a(K)P_{b,r,a_{b,r}}\bigr)=\frac{1+K(d-1)/n}{d}.$$
    
    The better of the average-state and insphere constructions gives the baseline scale
    $$K_0=\max\left\{1,\sqrt{\frac{n}{(d-1)(D-1)}}\right\}.$$
    For every allowed $d,m$ and every fixed choice of the bases and array, is $p(K_0)$ optimal under radial scaling? In terms of the scale, must every admissible $K$ satisfy $K\le K_0$?

## Source or original work

    O. Liabøtrø, Improved Classical and Quantum Random Access Codes. Section Eleven, printed page thirteen, the paragraph discussing maximal-length codes for larger alphabets near the end of Discussion and Outlook. Section Seven, subsections B and C, printed pages seven and eight, Equations Fifty-Two and Fifty-Four and Equations Fifty-Six through Sixty-Five. Section Eight, printed pages eight and nine, Equations Sixty-Seven through Sixty-Nine.

## Definitions and assumptions

    Let $d>2$ be a prime power and $m\ge 1$ an integer. Set $D=d^m$, $L=(D-1)/(d-1)$, and $n=(D+1)L=(d^{2m}-1)/(d-1)$. Use the alphabet $[d]=\{0,\ldots,d-1\}$.
    
    Fix any complete family of $D+1$ mutually unbiased orthonormal bases $(u_{b,k})_{k=1}^D$ of $\mathbb C^D$. Thus $|\langle u_{b,k},u_{c,\ell}\rangle|^2=1/D$ whenever $b\ne c$. Fix any $L$-by-$D$ orthogonal array $M$ over $[d]$ with $d^{m-1}$ occurrences of each symbol in each row. In any two distinct rows, each ordered pair of symbols occurs in $d^{m-2}$ columns when $m\ge2$. For $m=1$ the array has one row, so the condition on pairs of rows is vacuous. Use the same array in every basis. For each $b,r,j$, the projection for outcome $j$ in measurement setting $(b,r)$ is
    $$P_{b,r,j}=\sum_{k:\,M_{r,k}=j}u_{b,k}u_{b,k}^{*}.$$
    Use all $n$ such settings. The encoding sends a single state on $\mathbb C^D$ and uses neither shared randomness nor shared entanglement.
