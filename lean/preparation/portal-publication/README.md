# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The maximum-degree partition for Jaco graph orders divisible by five

## Original statement

    Find a partition of the positive integers into nonempty intervals of consecutive integers $P_0,P_1,\ldots$, listed in increasing order. Require $P_0=[1,44]$, $P_1=[45,99]$, and $P_2=[100,b]$ for some integer $b\ge 100$. For every integer $q\ge 0$ and every integer $k\ge 1$ with $5k\in P_q$, require $\Delta(J_{5k}(1))=3k+q$.

## Source or original work

    Johan Kok, Paul Fisher, Bettina Wilkens, Mokhwetha Mabula, and Vivian Mukungunugwa. Characteristics of Finite Jaco Graphs. ArXiv preprint, April 2014. First open problem on printed page eleven.

## Definitions and assumptions

    The infinite Jaco digraph $J_\infty(1)$ has vertices $v_1,v_2,\ldots$. It has an arc from $v_i$ to $v_j$ exactly when $i<j$ and $j\le 2i-d^-(v_i)$, where $d^-(v_i)$ is the indegree in the infinite digraph. The finite digraph $J_n(1)$ is induced by $v_1,\ldots,v_n$. Its maximum total degree $\Delta(J_n(1))$ is the maximum, over its vertices, of the sum of indegree and outdegree within $J_n(1)$. Each interval includes both endpoints. Each positive integer must belong to exactly one interval.
