# Invariance Groups of Continuous Functions on Manifolds

Prince Anand · December 2026

We prove in Lean 4 that for any two non-homeomorphic connected, second-countable, Hausdorff topological manifolds without boundary $`M`$ and $`N`$ of positive dimensions $`m, n \ge 1`$, there exists a continuous function $`f_0 \in C(M, \mathbb{R})`$ whose invariance group

$$
G^M_{f_0} := \{h \in \mathrm{Homeo}(M) : f_0 \circ h = f_0\}
$$

is not isomorphic as an abstract group to $`G^N_g`$ for any $`g \in C(N, \mathbb{R})`$. This resolves Problem 166 of the Scottish Book for connected boundaryless manifolds of positive dimension, and we also formalize the sharpness counterexamples showing that connectedness, positive dimension, and empty boundary are each necessary.

*Manuscript:* [PDF](Scottish%20Book%20166%20Manuscript%20.pdf) · [LaTeX source](scottish_book_166_manuscript%20.tex)

## Lean formalization

The Lean 4 development (pinned to `v4.35.0` in `lean-toolchain`, with Mathlib4 and `leanprover/comparator` pinned in `lakefile.toml`) formalizes Theorem 1.1 with no external axioms, including proofs of Anderson's simplicity and monolithicity of the ball-generated homeomorphism subgroup, Rubin's Reconstruction Theorem, Rosendal–Solecki 1D automatic continuity, Freudenthal compactification and end impressions, $`\mathbb{Z}_2`$-valued Alexander–Spanier cohomology with Strong Excision and Brouwer's Invariance of Domain, the classification of connected boundaryless 1-manifolds, and the 1D Poincaré rotation-number dichotomy between $`\mathbb{R}`$ and $`S^1`$.

| Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (Resolution of Scottish Book Problem 166) | `ScottishBook166.theorem_1_1` (`theorem_1_1_proved`) | `ScottishBook166/MainTheorem.lean`, `comparator/Challenge.lean`, `comparator/Solution.lean` |
| Definition of $`G^X_f`$ | `ScottishBook166.InvarianceGroup` | `comparator/ChallengeDefs.lean` |
| Theorem 1.2(a) (Higher-dimensional rigidity, $`m \ge 2`$) | `ScottishBook166.theorem_1_2_a_proved` | `ScottishBook166/MainTheorem.lean` |
| Theorem 1.2(b) (1D dichotomy between $`\mathbb{R}`$ and $`S^1`$) | `prop_5_1`, `prop_5_2`, `lemma_5_3`, `theorem_1_2_b_proved` | `ScottishBook166/OneDimDichotomy.lean`, `ScottishBook166/OneDimDichotomy/` |
| Proposition 1.3(a)–(c) (Sharpness of hypotheses) | `proposition_1_3_a_proved`, `proposition_1_3_b_proved`, `proposition_1_3_c_proved` | `ScottishBook166/Sharpness.lean` |
| Lemma 2.1 (Anderson simplicity and monolithicity) | `ballGenSubgroup_simple`, `ballGenSubgroup_monolith`, `radialEmbed_injective` | `ScottishBook166/HomeoSimplicity.lean` |
| Lemmas 2.2 and 3.1 (Polish topology and Damping Lemma) | `polishSpace_invarianceGroup`, `separableSpace_invarianceGroup`, `damping_lemma` | `ScottishBook166/PolishTopology.lean` |
| Lemma 2.3 (1D automatic continuity) | `ScottishBook166.Auto1D.exists_continuous_path_of_hom_homeoIcc` | `ScottishBook166/AutoContinuity1D.lean` |
| Rubin's Reconstruction Theorem | `algRigidStab_eq_rigidStab`, `rubin_reconstruction` | `ScottishBook166/RubinReconstruction.lean` |
| Lemma 4.1 and Theorem 4.4 (Freudenthal ends and non-extension) | `zero_dim_ends`, `isConnected_endImpression`, `non_extension_of_nontrivial_impression` | `ScottishBook166/FreudenthalEnds.lean` |
| Proposition 4.2 (Cohomology, Invariance of Domain, and end impressions) | `AS_strong_excision`, `AS_relCohom_closedBall_sphere`, `open_embedding_dim_eq`, `exists_nontrivial_end_impression` | `ScottishBook166/AlexanderSpanier.lean`, `ScottishBook166/ManifoldCohomology.lean`, `ScottishBook166/ManifoldCohomology/` |
| Classification of connected 1-manifolds | `one_manifold_classification` | `ScottishBook166/OneManifoldClass.lean` |

## Setup

Install `elan` if `lake` is not already available, then clone and build:

```bash
git clone https://github.com/princeanand099/scottish-book-166-lean4.git
cd scottish-book-166-lean4
lake exe cache get
lake build ChallengeDefs Challenge ScottishBook166 Solution
```

## Verification

```bash
sha256sum -c statement_lock.sha256
lake env lean ScottishBook166/AuditAxioms.lean
lake env lean ScottishBook166/SanityChecks.lean
lake comparator
```

`ScottishBook166/AuditAxioms.lean` checks axiom dependencies of `ScottishBook166.theorem_1_1` (`propext`, `Classical.choice`, `Quot.sound`); `ScottishBook166/SanityChecks.lean` checks non-vacuity of the locked definition; `lake comparator` checks the standalone challenge statement `ScottishBook166.theorem_1_1` in `comparator/Challenge.lean` against `comparator/Solution.lean`.

## Repository Documentation

- [`PROOF-PATH.md`](PROOF-PATH.md): Module dependency structure and proof architecture.
- [`PROGRESS.md`](PROGRESS.md): Module inventory (20 library modules).
- [`EXTERNAL-AXIOMS.md`](EXTERNAL-AXIOMS.md): Axiom dependency record.
- [`ATTRIBUTION.md`](ATTRIBUTION.md) and [`CITATION.cff`](CITATION.cff): References and citation metadata.

## Citation

```bibtex
@misc{Anand2026ScottishBook166,
  author       = {Prince Anand},
  title        = {{Invariance Groups of Continuous Functions on Manifolds}},
  howpublished = {\url{https://github.com/princeanand099/scottish-book-166-lean4}},
  month        = {December},
  year         = {2026}
}
```
