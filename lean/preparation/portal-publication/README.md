# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Liu–Zhao’s finite-boundary law for the random K-SAT solution count

## Original statement

    Show that the unconditional solution count $X_j$ converges in law to
    $$Y=\sum_{i=1}^{L}2^{J_i},\qquad L\sim\operatorname{Pois}(\lambda e^{-a/2}),$$
    where the $J_i$ are independent $\operatorname{Pois}(a/2)$ variables and are independent of $L$. The empty sum is zero. In particular, prove $\Pr(X_j=x)\to\Pr(Y=x)$ for every $x\in\mathbb N$.

## Source or original work

    Jun Liu and Chunyan Zhao, Solution Independence and Poisson Limits in Random K-SAT with Growing Width, arXiv:2611.36117v1, 26 November 2026. DOI 10.48550/arXiv.2611.36117. §6.2, The boundary distribution, opening sentence, printed p. 14 (PDF p. 14).

## Definitions and assumptions

    Let $N_j$ be any strictly increasing sequence of natural numbers. For each $j$ take integers $2\le K_j\le N_j$ and $M_j\ge 0$. Independently in each of $M_j$ labeled slots, choose a uniform $K_j$-element subset of $[N_j]$ and a uniform sign pattern on that subset. Variables are distinct within a clause, and clauses may repeat across slots.
    
    Let $X_j$ be the number of satisfying Boolean assignments of the formula under this law. Put $p_j=2^{-K_j}$, $a_j=N_jp_j$, and $\lambda_j=2^{N_j}(1-p_j)^{M_j}=\mathbb E[X_j]$. Assume $a_j\to a$ and $\lambda_j\to\lambda$ with $a,\lambda\in(0,\infty)$.
