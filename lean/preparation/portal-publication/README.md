# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Recht–Ré Noncommutative Arithmetic–Geometric Mean Conjecture for Ordered Matrix Products

## Original statement

    Write $[n]=\{1,\ldots,n\}$ and let $\|B\|_2=\sup\{\|Bx\|_2:x\in\mathbb{R}^d,\ \|x\|_2=1\}$ be the matrix operator norm induced by the Euclidean vector norm. Does the inequality below hold for every family in the assumptions?
    
    $$
    \left\|\frac{(n-k)!}{n!}
      \sum_{\substack{(i_1,\ldots,i_k)\in[n]^k\\i_1,\ldots,i_k\text{ pairwise distinct}}}
      A_{i_1}\cdots A_{i_k}\right\|_2
    \le
    \left\|\frac{1}{n^k}
      \sum_{(i_1,\ldots,i_k)\in[n]^k}
      A_{i_1}\cdots A_{i_k}\right\|_2 .
    $$
    
    The left-hand side takes the norm of the average over ordered samples without replacement. The right-hand side takes the norm of the average over ordered samples with replacement. The matrix inside the norm on the right equals $\bigl(\frac{1}{n}\sum_{i=1}^n A_i\bigr)^k$.

## Source or original work

    Benjamin Recht and Christopher Ré. Beneath the Valley of the Noncommutative Arithmetic-Geometric Mean Inequality: Conjectures, Case-Studies, and Consequences. First arXiv version, February 2012. Section Three, Conjecture Three dot One, first inequality, Equation Three dot One, PDF page six. The two sampling averages are defined immediately before the conjecture.

## Definitions and assumptions

    Let $n$ and $d$ be positive integers and let $k$ be an integer with $0\le k\le n$. The matrices $A_1,\ldots,A_n\in\mathbb{R}^{d\times d}$ are real symmetric positive semidefinite. The empty product is the identity matrix $I_d$.
