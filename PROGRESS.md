# Module Inventory

20 library modules under `ScottishBook166/`, together with the root import file `ScottishBook166.lean` and 3 standalone comparator modules under `comparator/` (24 Lean files total).

| Module | Contents |
| :--- | :--- |
| `ScottishBook166.Sharpness` | Counterexamples showing necessity of connectedness, positive dimension, and empty boundary (`proposition_1_3_a_proved`, `proposition_1_3_b_proved`, `proposition_1_3_c_proved`, Proposition 1.3(a)–(c)) |
| `ScottishBook166.OneDimDichotomy.Part01` | Constructions `circleMaxNegSin`, `realSin`, `prop_5_1` ($`G^{S^1}_g \cong \mathrm{Homeo}(\mathbb{R})`$), and `prop_5_2` ($`G^{\mathbb{R}}_{\sin} \cong D_\infty`$) |
| `ScottishBook166.OneDimDichotomy.Part02` | Universal covering lifts `pCov`, `argDiv`, and `bumpLift` on $`S^1`$ |
| `ScottishBook166.OneDimDichotomy.Part03` | Poincaré rotation-number obstruction `lemma_5_3` and `theorem_1_2_b_proved` (Theorem 1.2(b)) |
| `ScottishBook166.OneDimDichotomy` | Re-export module for `OneDimDichotomy.Part01`–`Part03` |
| `ScottishBook166.PolishTopology` | Polish topological group structure `homeoPolishMetricSpace`, `polishSpace_invarianceGroup`, `separableSpace_invarianceGroup` (Lemma 2.2), and `damping_lemma` (Lemma 3.1) |
| `ScottishBook166.RubinReconstruction` | Regular open sets, `rigidStab`, `algRigidStab_eq_rigidStab`, Rubin ultrafilters, and `rubin_reconstruction` |
| `ScottishBook166.HomeoSimplicity` | `ballGenSubgroup`, `ballGenSubgroup_simple`, `ballGenSubgroup_monolith` (Lemma 2.1), and radial-annulus embedding `radialEmbed_injective` |
| `ScottishBook166.AutoContinuity1D` | `HomeoIccSubgroup`, `SupportedIn`, and Rosendal–Solecki 1D automatic continuity `exists_continuous_path_of_hom_homeoIcc` (Lemma 2.3) |
| `ScottishBook166.FreudenthalEnds` | `Freudenthal`, `Ends`, `zero_dim_ends` (Lemma 4.1), `endImpression`, and `non_extension_of_nontrivial_impression` (Theorem 4.4) |
| `ScottishBook166.AlexanderSpanier` | $`\mathbb{Z}_2`$-valued Alexander–Spanier cohomology `CochainComplexZ2`, pair long exact sequence `AS_Pair_exact_rel_abs`, `AS_cohom_zero_of_zero_dim`, and `AS_strong_excision` |
| `ScottishBook166.ManifoldCohomology.Part01` | Mayer–Vietoris `AS_mayerVietoris_exact_mid`, prism homotopy invariance `AS_homotopy_invariant`, and `AS_cohom_zero_of_contractible` |
| `ScottishBook166.ManifoldCohomology.Part02` | Relative cohomology `AS_relCohom_closedBall_sphere` and Brouwer's Invariance of Domain `open_embedding_dim_eq` |
| `ScottishBook166.ManifoldCohomology.Part03` | Compactly supported cohomology `AS_CompactCohom`, `onePointCollapse`, and `AS_extZero` |
| `ScottishBook166.ManifoldCohomology.Part04` | `AS_compactCohom_openBall_equiv`, `AS_compactCohom_nontrivial_open_manifold`, and `exists_nontrivial_end_impression` (Proposition 4.2) |
| `ScottishBook166.ManifoldCohomology` | Re-export module for `ManifoldCohomology.Part01`–`Part04` |
| `ScottishBook166.OneManifoldClass` | Classification of connected boundaryless 1-manifolds `one_manifold_classification` |
| `ScottishBook166.MainTheorem` | `extendBallGenToInv`, `theorem_1_2_a_proved` (Theorem 1.2(a)), and final assembly `ScottishBook166.theorem_1_1_proved` (Theorem 1.1) |
| `ScottishBook166.AuditAxioms` | `#print axioms` audit for `ScottishBook166.theorem_1_1` and supporting theorems |
| `ScottishBook166.SanityChecks` | Concrete non-vacuity checks for `ChallengeDefs` |
