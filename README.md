# Invariance Groups of Continuous Functions on Manifolds

This repository contains a Lean 4 formalization (Lean `v4.35.0`, Mathlib `v4.35.0`) of the resolution of Scottish Book Problem 166 from *Invariance Groups of Continuous Functions on Manifolds* by Prince Anand.

## Main Result

Let $`M`$ and $`N`$ be connected, second-countable, Hausdorff topological manifolds without boundary of dimensions $`m, n \ge 1`$. For a topological space $`X`$ and a continuous function $`f \in C(X, \mathbb{R})`$, denote its invariance group by

$$
G^X_f := \{h \in \mathrm{Homeo}(X) : f \circ h = f\}.
$$

**Theorem 1.1.** If $`M`$ and $`N`$ are not homeomorphic, then there exists $`f_0 \in C(M, \mathbb{R})`$ such that $`G^M_{f_0}`$ is not isomorphic as an abstract group to $`G^N_g`$ for any $`g \in C(N, \mathbb{R})`$.

The formalization proves Theorem 1.1 together with the supporting structural results used in its proof: Anderson's simplicity and monolithicity of the ball-generated homeomorphism subgroup, Rubin's Reconstruction Theorem for locally dense actions, Rosendal–Solecki automatic continuity of $`\mathrm{Homeo}_+([0, 1])`$, Freudenthal compactification and end impressions, $`\mathbb{Z}_2`$-valued Alexander–Spanier cohomology (including Strong Excision, Mayer–Vietoris, homotopy invariance, and Brouwer's Invariance of Domain), the classification of connected boundaryless 1-manifolds, and the 1D dichotomy between $`\mathbb{R}`$ and $`S^1`$. The proof depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalized Results

| Manuscript Result | Declaration | Module |
| --- | --- | --- |
| Definition of $`G^X_f`$ | `ScottishBook166.InvarianceGroup` | `comparator/ChallengeDefs.lean` |
| Theorem 1.1 (Resolution of Scottish Book Problem 166) | `ScottishBook166.theorem_1_1` (`theorem_1_1_proved`) | `ScottishBook166/MainTheorem.lean`, `comparator/Challenge.lean`, `comparator/Solution.lean` |
| Theorem 1.2(a) (Higher-dimensional rigidity, $`m \ge 2`$) | `ScottishBook166.theorem_1_2_a_proved` | `ScottishBook166/MainTheorem.lean` |
| Theorem 1.2(b) (1D dichotomy between $`\mathbb{R}`$ and $`S^1`$) | `prop_5_1`, `prop_5_2`, `lemma_5_3`, `theorem_1_2_b_proved` | `ScottishBook166/OneDimDichotomy/Part01.lean`–`Part03.lean` |
| Proposition 1.3(a)–(c) (Sharpness of hypotheses) | `proposition_1_3_a_proved`, `proposition_1_3_b_proved`, `proposition_1_3_c_proved` | `ScottishBook166/Sharpness.lean` |
| Lemma 2.1 (Anderson simplicity and monolithicity) | `ballGenSubgroup_simple`, `ballGenSubgroup_monolith`, `radialEmbed_injective` | `ScottishBook166/HomeoSimplicity.lean` |
| Lemma 2.2 and Lemma 3.1 (Polish topology and Damping Lemma) | `polishSpace_invarianceGroup`, `separableSpace_invarianceGroup`, `damping_lemma` | `ScottishBook166/PolishTopology.lean` |
| Lemma 2.3 (1D automatic continuity) | `ScottishBook166.Auto1D.exists_continuous_path_of_hom_homeoIcc` | `ScottishBook166/AutoContinuity1D.lean` |
| Rubin's Reconstruction Theorem | `algRigidStab_eq_rigidStab`, `rubin_reconstruction` | `ScottishBook166/RubinReconstruction.lean` |
| Lemma 4.1 and Theorem 4.4 (Freudenthal ends and non-extension) | `zero_dim_ends`, `isConnected_endImpression`, `non_extension_of_nontrivial_impression` | `ScottishBook166/FreudenthalEnds.lean` |
| Proposition 4.2 (Cohomology, Invariance of Domain, and end impressions) | `AS_strong_excision`, `AS_relCohom_closedBall_sphere`, `open_embedding_dim_eq`, `exists_nontrivial_end_impression` | `ScottishBook166/AlexanderSpanier.lean`, `ScottishBook166/ManifoldCohomology/Part01.lean`–`Part04.lean` |
| Classification of connected 1-manifolds | `one_manifold_classification` | `ScottishBook166/OneManifoldClass.lean` |

## Building and Verification

Requires [elan](https://github.com/leanprover/elan) (the toolchain `leanprover/lean4:v4.35.0` is specified in `lean-toolchain`).

```bash
lake exe cache get
sha256sum -c statement_lock.sha256
lake build ChallengeDefs Challenge ScottishBook166 Solution
lake env lean ScottishBook166/AuditAxioms.lean
lake env lean ScottishBook166/SanityChecks.lean
lake comparator
```

## Repository Documentation

The formalization comprises 24 `.lean` files (20 library modules under `ScottishBook166/`, root import `ScottishBook166.lean`, and 3 comparator files under `comparator/`).

- [PROOF-PATH.md](PROOF-PATH.md) — Dependency chain from `ChallengeDefs` to `theorem_1_1`
- [PROGRESS.md](PROGRESS.md) — Module-by-module inventory and line counts
- [EXTERNAL-AXIOMS.md](EXTERNAL-AXIOMS.md) — Standard axiom verification record
- [ATTRIBUTION.md](ATTRIBUTION.md) — Manuscript and formalization attribution
- [CITATION.cff](CITATION.cff) — Machine-readable citation metadata
- [LICENSE](LICENSE) — Apache License, Version 2.0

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
