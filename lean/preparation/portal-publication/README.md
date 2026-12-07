# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Egge’s Conjecture 10.7 on three classes of pattern-avoiding Fishburn permutations

## Original statement

    Let \(F_n(\sigma_1,\ldots,\sigma_k)\) be the set of permutations \(\pi=\pi_1\cdots\pi_n\) of \(\{1,\ldots,n\}\) that are Fishburn and avoid each classical pattern \(\sigma_1,\ldots,\sigma_k\). A permutation is Fishburn when there are no indices \(1\le i<i+1<j\le n\) with \(\pi_i=\pi_j+1<\pi_{i+1}\). A classical pattern occurs when some subsequence has the same relative order as the pattern.
    
    For every integer \(n\ge1\),
    \[
    |F_n(1324,2143,1423)|=|F_n(1324,2143,3124)|=|F_n(1324,1423,3124)|=2^n-n.
    \]

## Source or original work

    Eric S. Egge, Pattern-Avoiding Fishburn Permutations and Ascent Sequences, arXiv:2208.01484v1 (2022). Section 10, p. 36, Conjecture 10.7. Section 1, pp. 1 and 3, gives the definitions.

## Definitions and assumptions

    The length \(n\) is a positive integer. Each of the three finite sets consists of permutations of \(\{1,\ldots,n\}\). The Fishburn condition requires adjacent positions and consecutive values as specified above. Occurrences of each listed classical pattern use increasing positions with arbitrary gaps.
