# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős’s conjecture on subset-sum completeness from dyadic growth and divergence

## Original statement

    Let $A$ be a set of positive integers. Write $A(x)=|A\cap[1,x]|$ and let $\|t\|$ denote the distance from the real number $t$ to the nearest integer. Suppose that
    $$
    \lim_{x\to\infty} \bigl(A(2x)-A(x)\bigr)=+\infty
    \quad\text{and}\quad
    \sum_{a\in A}\|a\theta\|=+\infty
    \quad\text{for every }\theta\in(0,1).
    $$
    Erdős conjectured that every sufficiently large positive integer is a sum of distinct elements of $A$.

## Source or original work

    Paul Erdős, Some unsolved problems, 1961, Section I, item 17, pp. 230–231, equation I.17.1. Indexed as Erdős Problem 254.

## Definitions and assumptions

    The count difference counts the elements in $(x,2x]$, so the left endpoint is excluded and the right endpoint is included. For each real $\theta\in(0,1)$, the nonnegative partial sums over $a\le N$ tend to $+\infty$ as $N\to\infty$. There must be one threshold $M$ such that each integer $m\ge M$ has a representation as a finite sum, with each member of $A$ used at most once.
