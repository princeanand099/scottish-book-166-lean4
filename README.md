# Invariance Groups of Continuous Functions on Manifolds (Lean 4)

A complete, ground-up Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization of **Theorem 1.1** resolving Problem 166 of the Scottish Book: for any two non-homeomorphic connected, second-countable, Hausdorff topological manifolds without boundary $`M`$ and $`N`$ of positive dimensions $`m, n \ge 1`$, there exists a continuous function $`f_0 \in C(M, \mathbb{R})`$ such that the invariance group

$$G^M_{f_0} := \{h \in \operatorname{Homeo}(M) : f_0 \circ h = f_0\}$$

is not isomorphic as an abstract group to $`G^N_g`$ for any $`g \in C(N, \mathbb{R})`$.

Every foundational theorem beyond Mathlib `v4.35.0` used in the proof is proved from scratch on top of Mathlib with **zero external axioms**, **zero `sorry`**, and **zero compiler warnings**:

- Anderson's simplicity and monolithicity of the ball-generated homeomorphism subgroup $`\operatorname{Homeo}_b(M)`$;
- the Belk–Elliott–Matucci proof of Rubin's Reconstruction Theorem for locally dense actions;
- Rosendal–Solecki automatic continuity of $`\operatorname{Homeo}_+([0, 1])`$ on a subinterval;
- Freudenthal compactification $`\widehat{W} = W \sqcup \mathcal{E}(W)`$, zero-dimensionality of the end space, end impressions, and locally finite non-extending homeomorphisms;
- Alexander–Spanier cohomology over $`\mathbb{Z}_2`$, Strong Excision on compact Hausdorff pairs, Mayer–Vietoris, homotopy invariance, $`\bar{H}^n(D^n, S^{n-1}; \mathbb{Z}_2) \cong \mathbb{Z}_2`$, and Brouwer's Invariance of Domain;
- the topological classification of connected boundaryless 1-manifolds ($`M \cong \mathbb{R}`$ or $`M \cong S^1`$) and the 1D Poincaré rotation-number dichotomy between $`\mathbb{R}`$ and $`S^1`$.

## Lean 4 Formalization Summary

- **Toolchain**: `leanprover/lean4:v4.35.0` / Mathlib `v4.35.0`
- **Scale**: 23,773 LOC across 24 `.lean` files (20 library modules under `ScottishBook166/`, root import `ScottishBook166.lean`, and 3 locked comparator files under `comparator/`)
- **Locked Challenge**: `comparator/Challenge.lean` contains strictly `ScottishBook166.theorem_1_1`; `comparator/ChallengeDefs.lean` contains strictly `ScottishBook166.InvarianceGroup`
- **Kernel Axioms**: Every audited theorem depends strictly on `[propext, Classical.choice, Quot.sound]`
- **Comparator**: `lake comparator` accepts `Solution` against `Challenge` (`definition_names: []`, `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`)

## Main Results and Module Map

| Manuscript Result | Lean Module(s) | Key Declaration(s) |
| --- | --- | --- |
| Definition of $`G^X_f`$ | `comparator/ChallengeDefs.lean` | `ScottishBook166.InvarianceGroup` |
| **Theorem 1.1** (Scottish Book Problem 166) | `ScottishBook166/MainTheorem.lean`, `comparator/Challenge.lean`, `comparator/Solution.lean` | `ScottishBook166.theorem_1_1` (`theorem_1_1_proved`) |
| **Theorem 1.2(a)** (Higher-dimensional rigidity, $`m \ge 2`$) | `ScottishBook166/MainTheorem.lean` | `ScottishBook166.theorem_1_2_a_proved` |
| **Theorem 1.2(b)** (1D dichotomy between $`\mathbb{R}`$ and $`S^1`$) | `ScottishBook166/OneDimDichotomy/Part01.lean`–`Part03.lean` | `prop_5_1`, `prop_5_2`, `lemma_5_3`, `theorem_1_2_b_proved` |
| **Proposition 1.3(a)–(c)** (Sharpness of hypotheses) | `ScottishBook166/Sharpness.lean` | `proposition_1_3_a_proved`, `proposition_1_3_b_proved`, `proposition_1_3_c_proved` |
| **Lemma 2.1** (Anderson simplicity & monolithicity) | `ScottishBook166/HomeoSimplicity.lean` | `ballGenSubgroup_simple`, `ballGenSubgroup_monolith`, `radialEmbed_injective` |
| **Lemma 2.2 & Lemma 3.1** (Polish topology & Damping Lemma) | `ScottishBook166/PolishTopology.lean` | `polishSpace_invarianceGroup`, `separableSpace_invarianceGroup`, `damping_lemma` |
| **Lemma 2.3** (Rosendal–Solecki 1D automatic continuity) | `ScottishBook166/AutoContinuity1D.lean` | `ScottishBook166.Auto1D.exists_continuous_path_of_hom_homeoIcc` |
| Rubin's Reconstruction Theorem | `ScottishBook166/RubinReconstruction.lean` | `algRigidStab_eq_rigidStab`, `rubin_reconstruction` |
| **Lemma 4.1 & Theorem 4.4** (Freudenthal ends & non-extension) | `ScottishBook166/FreudenthalEnds.lean` | `zero_dim_ends`, `isConnected_endImpression`, `non_extension_of_nontrivial_impression` |
| **Proposition 4.2** (Cohomology, Invariance of Domain & end impressions) | `ScottishBook166/AlexanderSpanier.lean`, `ScottishBook166/ManifoldCohomology/Part01.lean`–`Part04.lean` | `AS_strong_excision`, `AS_relCohom_closedBall_sphere`, `open_embedding_dim_eq`, `exists_nontrivial_end_impression` |
| 1-Manifold Classification | `ScottishBook166/OneManifoldClass.lean` | `one_manifold_classification` |
| Axiom Audit & Sanity Checks | `ScottishBook166/AuditAxioms.lean`, `ScottishBook166/SanityChecks.lean` | `#print axioms` audit & non-vacuity checks |

## Setup and Verification

```bash
lake exe cache get
sha256sum -c statement_lock.sha256
lake build ChallengeDefs Challenge ScottishBook166 Solution
lake env lean ScottishBook166/AuditAxioms.lean
lake env lean ScottishBook166/SanityChecks.lean
lake comparator
```

## Documentation

- [PROOF-PATH.md](PROOF-PATH.md) — Stage-by-stage proof architecture mapping the manuscript to Lean declarations
- [PROGRESS.md](PROGRESS.md) — Complete inventory of all 24 Lean files, line counts, and exported declarations
- [EXTERNAL-AXIOMS.md](EXTERNAL-AXIOMS.md) — Kernel axiom policy and local verification commands
- [ATTRIBUTION.md](ATTRIBUTION.md) — Authorship and license attribution
- [CITATION.cff](CITATION.cff) — Machine-readable citation metadata

## License

Licensed under the [Apache License, Version 2.0](LICENSE).

## Citation

```bibtex
@software{anand2026scottishbook166,
  author  = {Anand, Prince},
  title   = {Invariance Groups of Continuous Functions on Manifolds (Lean 4)},
  year    = {2026},
  url     = {https://github.com/princeanand099/scottish-book-166-lean4},
  license = {Apache-2.0}
}
```
