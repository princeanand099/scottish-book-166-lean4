# Proof Architecture

1. **Public Definition and Sharpness (Section 1)**
   - `comparator/ChallengeDefs.lean` defines `ScottishBook166.InvarianceGroup`, the invariance group $`G^X_f = \{h \in \mathrm{Homeo}(X) : f \circ h = f\}`$ of a continuous function $`f \in C(X, \mathbb{R})`$.
   - `Sharpness` proves that each hypothesis of Theorem 1.1 is necessary: connectedness (`proposition_1_3_a_proved`), positive dimension (`proposition_1_3_b_proved`), and empty boundary (`proposition_1_3_c_proved`, Proposition 1.3(a)–(c)).

2. **Homeomorphism Group Structure, Polish Topology, and 1D Automatic Continuity (Sections 2–3)**
   - `HomeoSimplicity` defines `ballGenSubgroup`, proves normality (`ballGenSubgroup_normal`), local density (`ballGenSubgroup_isLocallyDense`), Anderson's simplicity (`ballGenSubgroup_simple`) and monolithicity (`ballGenSubgroup_monolith`, Lemma 2.1), and constructs the radial-annulus embedding `radialEmbed_injective` of $`\mathrm{Homeo}_+([0, 1])`$ into `ballGenSubgroup M`.
   - `PolishTopology` equips $`\mathrm{Homeo}(N)`$ (via `OnePoint N`) and `InvarianceGroup g` with a Polish topological group structure (`polishSpace_homeoPolish`, `isTopologicalGroup_homeoPolish`, `polishSpace_invarianceGroup`, `separableSpace_invarianceGroup`, Lemma 2.2) and proves `damping_lemma` (Lemma 3.1).
   - `AutoContinuity1D` proves the Rosendal–Solecki automatic continuity theorem for $`\mathrm{Homeo}_+([0, 1])`$ on $`[1/4, 3/4]`$, yielding a nontrivial continuous isotopy (`ScottishBook166.Auto1D.exists_continuous_path_of_hom_homeoIcc`, Lemma 2.3).

3. **Rubin Reconstruction (Section 3)**
   - `RubinReconstruction` develops regular open sets (`IsRegularOpen`), rigid stabilizers (`rigidStab`), algebraic disjointness (`AlgDisjoint`), algebraic rigid stabilizers (`algRigidStab_eq_rigidStab`), and the Rubin ultrafilter poset (`RPoset`, `IsRUltrafilter`), proving `rubin_reconstruction`: every abstract group isomorphism between locally dense subgroups of homeomorphism groups is induced by a unique homeomorphism of the underlying spaces.

4. **Freudenthal Ends and Cohomological Obstruction for $`n \ge 2`$ (Section 4)**
   - `FreudenthalEnds` constructs the Freudenthal compactification `Freudenthal W` from a countable compact exhaustion (`countableCompactExhaustion`), proves compactness and zero-dimensionality of `Ends W` (`zero_dim_ends`, Lemma 4.1), defines `endImpression` (compact, nonempty, connected, contained in the frontier), and proves `non_extension_of_nontrivial_impression` (Theorem 4.4).
   - `AlexanderSpanier` builds $`\mathbb{Z}_2`$-valued Alexander–Spanier cohomology, establishing the long exact sequence of pairs (`AS_Pair_exact_rel_abs`, `AS_Pair_exact_abs_sub`, `AS_Pair_exact_sub_conn`), naturality, vanishing on zero-dimensional compact Hausdorff spaces (`AS_cohom_zero_of_zero_dim`), and Strong Excision (`AS_strong_excision`).
   - `ManifoldCohomology.Part01` through `Part04` (re-exported by `ManifoldCohomology`) prove Mayer–Vietoris (`AS_mayerVietoris_exact_mid`), prism homotopy invariance (`AS_homotopy_invariant`), $`\bar{H}^n(D^n, S^{n-1}; \mathbb{Z}_2) \cong \mathbb{Z}_2`$ (`AS_relCohom_closedBall_sphere`), Brouwer's Invariance of Domain (`open_embedding_dim_eq`), non-vanishing compactly supported cohomology (`AS_compactCohom_nontrivial_open_manifold`), and existence of a non-degenerate end impression for $`n \ge 2`$ (`exists_nontrivial_end_impression`, Proposition 4.2).

5. **1-Manifold Classification, 1D Dichotomy, and Main Assembly (Section 5)**
   - `OneManifoldClass` proves `one_manifold_classification`: every connected, second-countable, Hausdorff 1-manifold without boundary is homeomorphic to $`\mathbb{R}`$ or $`S^1`$.
   - `OneDimDichotomy.Part01` through `Part03` (re-exported by `OneDimDichotomy`) prove `prop_5_1` ($`G^{S^1}_g \cong \mathrm{Homeo}(\mathbb{R})`$), `prop_5_2` ($`G^{\mathbb{R}}_{\sin} \cong D_\infty`$), the rotation-number obstruction `lemma_5_3`, and `theorem_1_2_b_proved` (Theorem 1.2(b)).
   - `MainTheorem` combines Sections 2–4 to prove `theorem_1_2_a_proved` (Theorem 1.2(a), $`m \ge 2`$ with $`f_0 = 0`$) and assembles `ScottishBook166.theorem_1_1_proved` (Theorem 1.1).

6. **Verification**
   - `AuditAxioms` prints axiom dependencies for `ScottishBook166.theorem_1_1` and the supporting theorems.
   - `SanityChecks` verifies non-vacuity of the definition in `ChallengeDefs`.
   - `comparator/` provides the standalone public definition (`ChallengeDefs.lean`), the locked statement (`Challenge.lean`), and the re-export entry point (`Solution.lean`) checked by `lake comparator`.
