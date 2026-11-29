# Six Standard Deviations Suffice (Spencer 1985) in Lean 4

A complete, sorry-free Lean 4 (`v4.35.0-rc2` / Mathlib `v4.35.0-rc2`) formalization of **Joel Spencer's Theorem (1985)**:

> **Theorem (`SixStandardDeviations.six_standard_deviations`).**
> For every $n \in \mathbb{N}$ and every family of $n$ subsets $S_1, \dots, S_n \subseteq \{0, \dots, n-1\}$, there exists a coloring $\chi : \operatorname{Fin} n \to \{-1, +1\}$ such that
> $$\left|\sum_{j \in S_i} \chi(j)\right| \le 6\sqrt{n} \quad \text{for every } i \in \operatorname{Fin} n.$$

Matches `SixStandardDeviations.six_standard_deviations` in `google-deepmind/formal-conjectures` verbatim, uses standard axioms `[propext, Classical.choice, Quot.sound]` only, and passes `leanchecker` and Palomar Comparator.
