# Formalization Progress and Module Inventory

**Status**: Complete — 23,773 LOC across 24 `.lean` files, zero `sorry` outside the locked `comparator/Challenge.lean`, zero custom axioms, zero compiler warnings, and `lake comparator` accepted.

## Comparator Modules (`comparator/`)

| File | LOC | Status | Key Declarations |
| --- | ---: | --- | --- |
| `comparator/ChallengeDefs.lean` | 27 | Locked | `ScottishBook166.InvarianceGroup` |
| `comparator/Challenge.lean` | 29 | Locked | `ScottishBook166.theorem_1_1` |
| `comparator/Solution.lean` | 25 | Complete | `ScottishBook166.theorem_1_1` |

## Library Root and Verification Modules

| File | LOC | Status | Key Declarations |
| --- | ---: | --- | --- |
| `ScottishBook166.lean` | 12 | Complete | Root import aggregating all library modules |
| `ScottishBook166/AuditAxioms.lean` | 11 | Complete | `#print axioms` audit for `theorem_1_1`, `theorem_1_2_a_proved`, `theorem_1_2_b_proved`, `proposition_1_3_a_proved`–`c_proved` |
| `ScottishBook166/SanityChecks.lean` | 43 | Complete | Concrete non-vacuity checks for `InvarianceGroup` |

## Core Mathematical Modules (`ScottishBook166/`)

| File | LOC | Status | Key Declarations |
| --- | ---: | --- | --- |
| `ScottishBook166/Sharpness.lean` | 568 | Complete | `proposition_1_3_a_proved`, `proposition_1_3_b_proved`, `proposition_1_3_c_proved` |
| `ScottishBook166/OneDimDichotomy.lean` | 3 | Complete | Re-export barrel for `OneDimDichotomy/Part01`–`Part03` |
| `ScottishBook166/OneDimDichotomy/Part01.lean` | 1,056 | Complete | `circleMaxNegSin`, `realSin`, `prop_5_1`, `prop_5_2` |
| `ScottishBook166/OneDimDichotomy/Part02.lean` | 1,046 | Complete | `pCov`, `argDiv`, `bumpLift` (circle covering lifts) |
| `ScottishBook166/OneDimDichotomy/Part03.lean` | 841 | Complete | `lemma_5_3`, `theorem_1_2_b_proved` |
| `ScottishBook166/PolishTopology.lean` | 631 | Complete | `homeoPolishMetricSpace`, `polishSpace_invarianceGroup`, `separableSpace_invarianceGroup`, `damping_lemma` |
| `ScottishBook166/RubinReconstruction.lean` | 1,674 | Complete | `IsLocallyDense`, `rigidStab`, `algRigidStab_eq_rigidStab`, `rubin_reconstruction` |
| `ScottishBook166/HomeoSimplicity.lean` | 1,909 | Complete | `ballGenSubgroup`, `ballGenSubgroup_simple`, `ballGenSubgroup_monolith`, `radialEmbed_injective` |
| `ScottishBook166/AutoContinuity1D.lean` | 2,957 | Complete | `HomeoIccSubgroup`, `SupportedIn`, `exists_continuous_path_of_hom_homeoIcc` |
| `ScottishBook166/FreudenthalEnds.lean` | 1,711 | Complete | `Freudenthal`, `Ends`, `zero_dim_ends`, `endImpression`, `non_extension_of_nontrivial_impression` |
| `ScottishBook166/AlexanderSpanier.lean` | 1,980 | Complete | `CochainComplexZ2`, `cohomology`, `AS_Pair_exact_rel_abs`, `AS_cohom_zero_of_zero_dim`, `AS_strong_excision` |
| `ScottishBook166/ManifoldCohomology.lean` | 4 | Complete | Re-export barrel for `ManifoldCohomology/Part01`–`Part04` |
| `ScottishBook166/ManifoldCohomology/Part01.lean` | 878 | Complete | `AS_mayerVietoris_exact_mid`, `AS_homotopy_invariant`, `AS_cohom_zero_of_contractible` |
| `ScottishBook166/ManifoldCohomology/Part02.lean` | 1,288 | Complete | `AS_relCohom_closedBall_sphere`, `open_embedding_dim_eq` |
| `ScottishBook166/ManifoldCohomology/Part03.lean` | 906 | Complete | `AS_CompactCohom`, `onePointCollapse`, `AS_extZero` |
| `ScottishBook166/ManifoldCohomology/Part04.lean` | 2,275 | Complete | `AS_compactCohom_openBall_equiv`, `AS_compactCohom_nontrivial_open_manifold`, `exists_nontrivial_end_impression` |
| `ScottishBook166/OneManifoldClass.lean` | 2,858 | Complete | `circleExpIooHomeomorph`, `homeomorphOfOpenCover`, `one_manifold_classification` |
| `ScottishBook166/MainTheorem.lean` | 1,041 | Complete | `extendBallGenToInv`, `theorem_1_2_a_proved`, `theorem_1_1_proved` |
| **Total** | **23,773** | **24 / 24** | **0 `sorry` (outside `Challenge.lean`), 0 custom axioms** |
