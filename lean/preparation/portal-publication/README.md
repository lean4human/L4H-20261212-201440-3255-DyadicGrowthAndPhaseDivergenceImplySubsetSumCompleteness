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

## Source attribution

Authors: Paul Erdős

Location: Some unsolved problems, Section I, item 17, pp. 230–231, equation I.17.1.

Paul Erdős posed the conjecture. J. W. S. Cassels proved an earlier criterion with stronger hypotheses. Colin Snyder reported a complete Lean solution. Steve Fan proved a stronger completeness criterion in Corollary 1.3 of his preprint.

Previous manuscript commit: `37f79f41e63cb2e7c1b45d8f4ee1b6960fdc1594`

## 中文题名

埃尔德什关于倍增区间增长与模一发散推出子集和完备性的猜想

## 中文题面

设 $A$ 是正整数集合，记 $A(x)=|A\cap[1,x]|$，用 $\|t\|$ 表示实数 $t$ 到最近整数的距离。假设
$$
\lim_{x\to\infty} \bigl(A(2x)-A(x)\bigr)=+\infty
\qquad\text{且}\qquad
\sum_{a\in A}\|a\theta\|=+\infty
\quad\text{对每个 }\theta\in(0,1)\text{ 成立。}
$$
埃尔德什猜想，每个充分大的正整数都能写成 $A$ 中互不相同的元素之和。

## 中文假设

计数之差等于区间 $(x,2x]$ 中的元素数，区间左开右闭。对每个实数 $\theta\in(0,1)$，取 $a\le N$ 所得到的非负部分和在 $N\to\infty$ 时趋于 $+\infty$。要求存在一个统一阈值 $M$，使每个整数 $m\ge M$ 都有有限和表示，且 $A$ 中的每个元素至多使用一次。

## 中文来源说明

保罗·埃尔德什，《若干未解决的问题》，1961 年，第 I 节第 17 项，第 230–231 页，式 I.17.1。索引为埃尔德什问题第 254 题。
