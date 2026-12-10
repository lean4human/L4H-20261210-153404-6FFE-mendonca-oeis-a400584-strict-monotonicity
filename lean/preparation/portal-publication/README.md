# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mendonça’s conjecture on strict decrease in the min-plus configuration triangle (OEIS A400584)

## Original statement

    Take a perfect ordered binary tree of depth $n$, with all leaves at depth $n$. Label each internal vertex with either addition or minimum. Give each leaf value $1$ and evaluate each internal vertex by applying its label to the values of its two children. Let $T(n,k)$ be the number of labelings with root value $k$, counting left and right positions separately.
    
    Prove that the counts decrease strictly along every row from depth three onward:
    $$
    T(n,k)>T(n,k+1)\qquad (n\ge 3,\quad 1\le k<2^n).
    $$

## Source or original work

    J. R. G. Mendonça, OEIS A400584 (2026), revision 28, COMMENTS, fourth paragraph. The counting recurrence appears in Proposition 2 of the companion technical note, The min-plus configuration triangle.

## Definitions and assumptions

    The indices $n$ and $k$ are natural numbers with $n\ge 3$ and $1\le k<2^n$. Depth counts edges from the root. The depth-zero convention is a single leaf of value $1$.
