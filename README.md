# Invariance Groups of Continuous Functions on Manifolds — Scottish Book Problem 166 (Lean 4)

A complete, ground-up Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization of **Theorem 1.1** resolving Problem 166 of the Scottish Book: for any two non-homeomorphic connected, second-countable, Hausdorff topological manifolds without boundary $M$ and $N$ of positive dimensions $m, n \ge 1$, there exists a continuous function $f_0 \in C(M, \mathbb{R})$ such that the invariance group

$$G^M_{f_0} := \{h \in \operatorname{Homeo}(M) : f_0 \circ h = f_0\}$$

is not isomorphic as an abstract group to $G^N_g$ for any $g \in C(N, \mathbb{R})$.

Every foundational theorem beyond Mathlib `v4.35.0` used in the proof (including Anderson's simplicity and monolithicity of the ball-generated homeomorphism subgroup, the Belk–Elliott–Matucci proof of Rubin's Reconstruction Theorem, Rosendal–Solecki automatic continuity of $\operatorname{Homeo}_+([0,1])$, Freudenthal compactification and end impressions, Alexander–Spanier cohomology over $\mathbb{Z}_2$ with Strong Excision and Brouwer's Invariance of Domain, the classification of connected boundaryless 1-manifolds, and the 1D Poincaré rotation-number dichotomy between $\mathbb{R}$ and $S^1$) is proved from scratch on top of Mathlib with **zero external axioms**, **zero `sorry`**, and **zero compiler warnings**.

## Verification Status

- **Toolchain**: `leanprover/lean4:v4.35.0` / Mathlib `v4.35.0`
- **Scale**: 23,773 LOC across 24 Lean files
- **Locked Challenge**: `comparator/Challenge.lean` contains strictly the single main theorem `ScottishBook166.theorem_1_1`; `comparator/ChallengeDefs.lean` contains strictly `ScottishBook166.InvarianceGroup`
- **Kernel Axioms**: Every audited theorem (`ScottishBook166.theorem_1_1`, `theorem_1_2_a_proved`, `theorem_1_2_b_proved`, `proposition_1_3_a_proved`, `proposition_1_3_b_proved`, `proposition_1_3_c_proved`) depends strictly on `[propext, Classical.choice, Quot.sound]`
- **Comparator**: `lake comparator` accepts `Solution` against `Challenge` (`definition_names: []`, `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`)

## Repository Layout

| Path | Role |
| --- | --- |
| `comparator/ChallengeDefs.lean` | Locked public definition (`ScottishBook166.InvarianceGroup`) |
| `comparator/Challenge.lean` | Locked single-theorem statement (`ScottishBook166.theorem_1_1`) |
| `comparator/Solution.lean` | Complete proof of `ScottishBook166.theorem_1_1` |
| `ScottishBook166/Sharpness.lean` | Necessity of connectedness, positive dimension, and empty boundary (Proposition 1.3(a)–(c)) |
| `ScottishBook166/OneDimDichotomy/` | 1D dichotomy between $\mathbb{R}$ and $S^1$: $G^{S^1}_g \cong \operatorname{Homeo}(\mathbb{R})$, $G^{\mathbb{R}}_{\sin} \cong D_\infty$, and Poincaré rotation-number / semiconjugacy obstruction (Theorem 1.2(b), `Part01`–`Part03` re-exported by `OneDimDichotomy.lean`) |
| `ScottishBook166/PolishTopology.lean` | Polish topology on $G^N_g$ via `OnePoint N` (Lemma 2.2) and the Damping Lemma (Lemma 3.1) |
| `ScottishBook166/RubinReconstruction.lean` | Ground-up Belk–Elliott–Matucci proof of Rubin's Reconstruction Theorem for locally dense actions |
| `ScottishBook166/HomeoSimplicity.lean` | Anderson's infinite-conjugation simplicity and monolithicity of `ballGenSubgroup M` (Lemma 2.1) and the radial-annulus embedding $\operatorname{Homeo}_+([0,1]) \hookrightarrow \operatorname{ballGenSubgroup} M$ |
| `ScottishBook166/AutoContinuity1D.lean` | Ground-up Rosendal–Solecki automatic continuity of $\operatorname{Homeo}_+([0,1])$ yielding a nontrivial continuous isotopy (Lemma 2.3) |
| `ScottishBook166/FreudenthalEnds.lean` | Freudenthal compactification $\widehat{W} = W \sqcup \mathcal{E}(W)$, compactness and 0-dimensionality of ends (Lemma 4.1), end impressions, and locally finite non-extending homeomorphisms (Theorem 4.4) |
| `ScottishBook166/AlexanderSpanier.lean` | Ground-up Alexander–Spanier cohomology over $\mathbb{Z}_2$, long exact sequence of pairs, Strong Excision on compact Hausdorff pairs, and 0-dimensional vanishing |
| `ScottishBook166/ManifoldCohomology/` | Homotopy invariance, Mayer–Vietoris, $\bar{H}^k(D^n, S^{n-1}; \mathbb{Z}_2)$, Brouwer's Invariance of Domain, and non-degenerate end impressions for $n \ge 2$ (Proposition 4.2, `Part01`–`Part04` re-exported by `ManifoldCohomology.lean`) |
| `ScottishBook166/OneManifoldClass.lean` | Ground-up classification of connected, second-countable, Hausdorff 1-manifolds without boundary ($M \cong \mathbb{R}$ or $M \cong S^1$) |
| `ScottishBook166/MainTheorem.lean` | Assembly of Proposition 3.2, Theorem 1.2(a), and Theorem 1.1 (`ScottishBook166.theorem_1_1_proved`) |
| `ScottishBook166/AuditAxioms.lean` | `#print axioms` audit for `theorem_1_1`, `theorem_1_2_a_proved`, `theorem_1_2_b_proved`, and `proposition_1_3_a_proved`–`c_proved` |
| `ScottishBook166/SanityChecks.lean` | Concrete non-vacuity checks for `InvarianceGroup` and helper functions |

## Reproducing Local Verification

```bash
lake exe cache get
sha256sum -c statement_lock.sha256
lake build ChallengeDefs Challenge ScottishBook166 Solution
lake env lean ScottishBook166/AuditAxioms.lean
lake env lean ScottishBook166/SanityChecks.lean
lake comparator
```

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
