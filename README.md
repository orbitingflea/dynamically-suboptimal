# Dynamically Suboptimal

This repository contains Lean 4 proofs for several linear upper bounds on the performance of binary search trees (BSTs) on special input families. All of these results were obtained by GPT 6.2 Astra.

*(Disclaimer: No algorithm is proved to be dynamically suboptimal. Yet our results are suboptimal if the dynamic optimality conjecture holds.)*

## Results Overview

In the [BST computation model](https://doi.org/10.1007/978-3-642-40273-9_16), the input specifies an initial BST of $n$ nodes, and the algorithm processes a sequence of $m$ operations (accesses, insertions, and deletions) one by one. We also consider sequences of tree splits, where each split removes a key and partitions its tree into two independent BSTs. We study four classical input families:

| Input Family | Definition |
| --- | --- |
| **Pattern-avoiding permutations** | A permutation of accesses over $1, \dots, n$ that avoids a fixed permutation pattern $\pi$ of constant size. |
| **Preorder and path traversals** | The preorder traversal of an arbitrary BST on $1, \dots, n$ (including path trees, where every node has at most one child). |
| **Splits** | A sequence of (distinct) tree splits in $1, \dots, n$; each operation splits the tree containing key $x$ into two independent BSTs (with keys $< x$ and keys $> x$, respectively). |
| **Deque** | A sequence of insertions and deletions at the minimum or maximum end of the current key set. |

Note that the first two input families are access-only (no insertions or deletions) and the accesses form a permutation of the keys in the BST (i.e., $m = n$).

Our main result is that two widely studied online BSTs, [Splay trees](https://doi.org/10.1145/3828.3835) and [Greedy BST](https://doi.org/10.1137/1.9781611973068.55), achieve linear total cost ($O(n)$ or ${O(n + m)}$) on all four input families from any initial $n$-node BST. To the best of our knowledge, these linear bounds were not previously known for either algorithm, and were stated as the [traversal conjecture](https://doi.org/10.1145/3828.3835), the [split conjecture](https://doi.org/10.1090/dimacs/007/08), the [deque conjecture](https://doi.org/10.1007/BF02579253), and a conjecture of \[[CGKMS15](https://doi.org/10.1109/FOCS.2015.32)\].

The table below compares prior best-known bounds from any initial $n$-node BST with our results (where $\tilde{O}$ hides $\mathrm{poly}(\log\thinspace\log\thinspace\log\thinspace n)$ factors, $\alpha$ is the inverse Ackermann function, and $\alpha_\omega$ grows even more slowly than $\alpha$):

| Input Family | Prior best (Splay) | Prior best (Greedy) | This repo (both) |
| --- | --- | --- | --- |
| **Pattern-avoiding permutations** | $n \cdot \tilde{O}_\pi(\log\thinspace\log\thinspace n)$ \[[BKO24](https://doi.org/10.1145/3618260.3649631), [CHH+26](https://arxiv.org/abs/2607.18498)\] | $O_\pi(n \cdot 2^{(1 + o(1))\alpha(n)})$ \[[CGKMS15](https://doi.org/10.1109/FOCS.2015.32), [CPY24](https://doi.org/10.1137/1.9781611977912.7)\] | $O_\pi(n)$ |
| **Preorder and path traversals** | $n \cdot \tilde{O}(\log\thinspace\log\thinspace n)$ \[[CHH+26](https://arxiv.org/abs/2607.18498)\] | $O(n)$ without an initial tree \[[IL16](https://doi.org/10.1137/1.9781611974331.ch49), [CGKMS16](https://arxiv.org/abs/1603.04892)\]; $O(n \cdot 2^{\alpha(n)})$ in general or $O(n\alpha(n))$ on paths (from any initial tree) \[[CGJ+23](https://doi.org/10.1137/1.9781611977554.ch22)\] | $O(n)$ |
| **Splits** | $n \cdot \tilde{O}(\log\thinspace\log\thinspace n)$ \[[CHH+26](https://arxiv.org/abs/2607.18498)\] | $O(n \cdot 2^{\alpha(n)})$ \[[CGJ+23](https://doi.org/10.1137/1.9781611977554.ch22)\] | $O(n)$ |
| **Deque** ($m$ ops) | $O((n + m)\alpha_\omega(n + m))$ \[[MWYZ26](https://github.com/sorrachai/SplayTree-Deque-Ordinal-Inverse-Ackermann-Bound)\] | $O((n + m)\alpha(n + m))$ \[[CGJ+23](https://doi.org/10.1137/1.9781611977554.ch22)\] | $O(n + m)$ |

## Proof Structure

Interestingly, the linear bounds on all four input families come from one key lemma based on the [geometric view of BSTs](https://doi.org/10.1137/1.9781611973068.55).

In the geometric view, two point sets $X$ and $G$ in the 2D plane represent the input operations and the BST's set of touched points, respectively (so the total cost is $|G|$). The proof defines what it means for a point in $G$ to be ***weakly visible*** or ***strictly visible*** with respect to $(X, G)$, independently of any specific BST algorithm (details omitted). Based on these definitions, the proof establishes the following key lemma.

**Pattern-Avoiding Visibility Lemma.** If

1. the input set $X$ of size $n$ avoids a fixed permutation $\pi$,
2. all points in $G$ are *weakly visible*, and
3. at least a constant fraction of points in $G$ are *strictly visible*,

then $\left|G\right| = O(n)$.

From this lemma, we obtain all the linear bounds in this repository by showing that for both Splay and Greedy, the set of touched points $G$ satisfies condition 2 and (unless $|G|$ is already ${O(n)}$) condition 3, and that all four input families reduce to inputs satisfying condition 1. The figure below summarizes this structure.

![Proof overview](img/overview.svg)

## Formal Abstract

All definitions and main theorem statements are in [`DynamicallySuboptimal/Abstract.lean`](DynamicallySuboptimal/Abstract.lean).

## Build

Requires [Lean](https://lean-lang.org/install/) (configured via [`lean-toolchain`](lean-toolchain)):

```sh
lake exe cache get
lake build
```

## License

Licensed under the [Apache License 2.0](LICENSE).
