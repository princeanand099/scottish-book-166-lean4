import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Basic

/-!
# Freudenthal Ends, Compactification, and Non-Extending Homeomorphisms

This file formalizes:
- Countable compact exhaustions and **Lemma 4.1** (finiteness of complementary components
  meeting the next stage of a compact exhaustion).
- The space of Freudenthal ends `Ends K` and the Freudenthal compactification `Freudenthal K`,
  establishing compactness, Hausdorffness, second-countability, openness and density of `W`,
  closedness of `Ends K`, and zero-dimensionality of `Ends K` (`zero_dim_ends`).
- End impressions `endImpression K W e` in the one-point compactification `OnePoint N`:
  compactness, nonemptiness, connectedness, and containment in the frontier of `W`.
- Transitivity of compactly supported homeomorphisms on connected open subsets of a
  topological manifold, and **Theorem 4.4** (`non_extension_of_nontrivial_impression`):
  if an end of a connected non-compact open subset `W ⊆ N` has a nontrivial impression in
  `OnePoint N`, then there exists a homeomorphism of `W` that does not extend to a
  homeomorphism of `N`.
-/

open Set Filter Topology

namespace ScottishBook166

/-! ## Section 1: Compact Exhaustion & Lemma 4.1 -/

section CompactExhaustionAndEnds

variable {W : Type*} [TopologicalSpace W]

/-- Every locally compact, second-countable space admits a countable compact exhaustion
`K : CompactExhaustion W` with `IsCompact (K j)`, `K j ⊆ interior (K (j + 1))`, and
`⋃ j, K j = Set.univ`. -/
noncomputable def countableCompactExhaustion
    [LocallyCompactSpace W] [SecondCountableTopology W] : CompactExhaustion W :=
  CompactExhaustion.choice W

/-- `U` is a connected component of `(K j)ᶜ`. -/
def IsComplComponent (K : CompactExhaustion W) (j : ℕ) (U : Set W) : Prop :=
  ∃ x ∈ (K j)ᶜ, U = connectedComponentIn (K j)ᶜ x

lemma IsComplComponent.nonempty {K : CompactExhaustion W} {j : ℕ} {U : Set W}
    (hU : IsComplComponent K j U) : U.Nonempty := by
  rcases hU with ⟨x, hx, rfl⟩
  exact ⟨x, mem_connectedComponentIn hx⟩

lemma IsComplComponent.subset {K : CompactExhaustion W} {j : ℕ} {U : Set W}
    (hU : IsComplComponent K j U) : U ⊆ (K j)ᶜ := by
  rcases hU with ⟨x, _, rfl⟩
  exact connectedComponentIn_subset (K j)ᶜ x

lemma IsComplComponent.isConnected {K : CompactExhaustion W} {j : ℕ} {U : Set W}
    (hU : IsComplComponent K j U) : IsConnected U := by
  rcases hU with ⟨x, hx, rfl⟩
  exact isConnected_connectedComponentIn_iff.mpr hx

lemma IsComplComponent.isOpen [T2Space W] [LocallyConnectedSpace W]
    {K : CompactExhaustion W} {j : ℕ} {U : Set W}
    (hU : IsComplComponent K j U) : IsOpen U := by
  rcases hU with ⟨x, _, rfl⟩
  exact (K.isCompact j).isClosed.isOpen_compl.connectedComponentIn

lemma IsComplComponent.eq_of_mem {K : CompactExhaustion W} {j : ℕ} {U : Set W} {x : W}
    (hU : IsComplComponent K j U) (hx : x ∈ U) : U = connectedComponentIn (K j)ᶜ x := by
  rcases hU with ⟨y, _, rfl⟩
  exact connectedComponentIn_eq hx

lemma IsComplComponent.eq_or_disjoint {K : CompactExhaustion W} {j : ℕ} {U V : Set W}
    (hU : IsComplComponent K j U) (hV : IsComplComponent K j V) :
    U = V ∨ Disjoint U V := by
  by_cases h : (U ∩ V).Nonempty
  · left
    rcases h with ⟨x, hxU, hxV⟩
    rw [hU.eq_of_mem hxU, hV.eq_of_mem hxV]
  · right
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h)

lemma IsComplComponent.subset_of_nonempty_inter {K : CompactExhaustion W} {j k : ℕ}
    (hjk : j ≤ k) {U V : Set W} (hU : IsComplComponent K j U) (hV : IsComplComponent K k V)
    (hne : (U ∩ V).Nonempty) : V ⊆ U := by
  rcases hne with ⟨x, hxU, hxV⟩
  rw [hU.eq_of_mem hxU]
  have hsub : V ⊆ (K j)ᶜ := hV.subset.trans (compl_subset_compl.mpr (K.subset hjk))
  exact hV.isConnected.isPreconnected.subset_connectedComponentIn hxV hsub

lemma IsComplComponent.eq_of_nonempty_inter {K : CompactExhaustion W} {j : ℕ} {U V : Set W}
    (hU : IsComplComponent K j U) (hV : IsComplComponent K j V) (hne : (U ∩ V).Nonempty) :
    U = V :=
  (hU.eq_or_disjoint hV).resolve_right (Set.not_disjoint_iff_nonempty_inter.mpr hne)

/-- Any preconnected set meeting both `A` and `Aᶜ` must meet `frontier A`. -/
lemma inter_frontier_nonempty_of_isPreconnected {U A : Set W}
    (hU : IsPreconnected U) (hA : (U ∩ A).Nonempty) (hAc : (U ∩ Aᶜ).Nonempty) :
    (U ∩ frontier A).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hcov : U ⊆ interior A ∪ (closure A)ᶜ := by
    intro x hx
    by_cases hxcl : x ∈ closure A
    · left
      by_contra hxint
      have hxf : x ∈ U ∩ frontier A := ⟨hx, hxcl, hxint⟩
      rw [h] at hxf
      exact hxf
    · right
      exact hxcl
  have h1 : (U ∩ interior A).Nonempty := by
    rcases hA with ⟨x, hxU, hxA⟩
    refine ⟨x, hxU, ?_⟩
    rcases hcov hxU with hxint | hxcl
    · exact hxint
    · exact absurd (subset_closure hxA) hxcl
  have h2 : (U ∩ (closure A)ᶜ).Nonempty := by
    rcases hAc with ⟨x, hxU, hxAc⟩
    refine ⟨x, hxU, ?_⟩
    rcases hcov hxU with hxint | hxcl
    · exact absurd (interior_subset hxint) hxAc
    · exact hxcl
  have hne := hU (interior A) (closure A)ᶜ isOpen_interior isClosed_closure.isOpen_compl hcov h1 h2
  rcases hne with ⟨x, _, hxint, hxcl⟩
  exact hxcl (subset_closure (interior_subset hxint))

/-- **Lemma 4.1**: For each stage `j` of a compact exhaustion `K` of a connected,
locally connected Hausdorff space `W`, only finitely many connected components of `(K j)ᶜ`
meet `(K (j + 1))ᶜ`. -/
theorem finite_compl_components_meeting_next [ConnectedSpace W] [LocallyConnectedSpace W]
    [T2Space W] (K : CompactExhaustion W) (j : ℕ) :
    { U : Set W | IsComplComponent K j U ∧ (U ∩ (K (j + 1))ᶜ).Nonempty }.Finite := by
  by_cases hKj : (K j).Nonempty
  · have hfront_comp : IsCompact (frontier (K (j + 1))) :=
      (K.isCompact (j + 1)).of_isClosed_subset isClosed_frontier
        (by rw [(K.isCompact (j + 1)).isClosed.frontier_eq]; exact sdiff_subset)
    have hfront_sub : frontier (K (j + 1)) ⊆ (K j)ᶜ := by
      intro x hx
      rw [(K.isCompact (j + 1)).isClosed.frontier_eq] at hx
      intro hxK
      exact hx.2 (K.subset_interior_succ j hxK)
    have hcov : frontier (K (j + 1)) ⊆
        ⋃ x ∈ frontier (K (j + 1)), connectedComponentIn (K j)ᶜ x := by
      intro x hx
      exact mem_biUnion hx (mem_connectedComponentIn (hfront_sub hx))
    rcases hfront_comp.elim_finite_subcover_image
        (fun x _ => (K.isCompact j).isClosed.isOpen_compl.connectedComponentIn) hcov with
      ⟨t, ht_sub, ht_fin, ht_cov⟩
    refine (ht_fin.image (fun x => connectedComponentIn (K j)ᶜ x)).subset ?_
    rintro U ⟨hU, hU_next⟩
    have hU_meets_K1 : (U ∩ K (j + 1)).Nonempty := by
      by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty] at hdisj
      have hU_sub_compl : U ⊆ (K (j + 1))ᶜ := by
        intro x hx hxK
        have : x ∈ U ∩ K (j + 1) := ⟨hx, hxK⟩
        rw [hdisj] at this
        exact this
      have hcl_disj_int : Disjoint (closure U) (interior (K (j + 1))) := by
        rw [Set.disjoint_left]
        intro x hxcl hxint
        rcases mem_closure_iff.mp hxcl (interior (K (j + 1))) isOpen_interior hxint with
          ⟨y, hyint, hyU⟩
        exact hU_sub_compl hyU (interior_subset hyint)
      have hU_closed : IsClosed U := by
        rw [← closure_subset_iff_isClosed]
        intro x hxcl
        have hx_not_Kj : x ∉ K j := fun hxK =>
          Set.disjoint_left.mp hcl_disj_int hxcl (K.subset_interior_succ j hxK)
        have hcl_sub : closure U ∩ (K j)ᶜ ⊆ U := by
          rcases hU with ⟨y, hy, rfl⟩
          intro z ⟨hzcl, hzcompl⟩
          have hz_conn : IsPreconnected (insert z (connectedComponentIn (K j)ᶜ y)) :=
            (isConnected_connectedComponentIn_iff.mpr hy).isPreconnected.subset_closure
              (subset_insert z _) (insert_subset hzcl subset_closure)
          have hsub : insert z (connectedComponentIn (K j)ᶜ y) ⊆ (K j)ᶜ :=
            insert_subset hzcompl (connectedComponentIn_subset (K j)ᶜ y)
          exact hz_conn.subset_connectedComponentIn (Or.inr (mem_connectedComponentIn hy)) hsub
            (Or.inl rfl)
        exact hcl_sub ⟨hxcl, hx_not_Kj⟩
      have hU_univ : U = Set.univ :=
        isClopen_iff.mp ⟨hU_closed, hU.isOpen⟩ |>.resolve_left hU.nonempty.ne_empty
      rcases hKj with ⟨w, hw⟩
      have : w ∈ (K j)ᶜ := hU.subset (hU_univ.symm ▸ mem_univ w)
      exact this hw
    rcases inter_frontier_nonempty_of_isPreconnected hU.isConnected.isPreconnected
        hU_meets_K1 hU_next with ⟨z, hzU, hzf⟩
    rcases mem_iUnion₂.mp (ht_cov hzf) with ⟨x, hxt, hzx⟩
    refine ⟨x, hxt, ?_⟩
    have hUx : IsComplComponent K j (connectedComponentIn (K j)ᶜ x) :=
      ⟨x, hfront_sub (ht_sub hxt), rfl⟩
    exact hUx.eq_of_nonempty_inter hU ⟨z, hzx, hzU⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKj
    refine (Set.finite_singleton (Set.univ : Set W)).subset ?_
    rintro U ⟨⟨x, _, rfl⟩, _⟩
    simp only [hKj, compl_empty, Set.mem_singleton_iff]
    ext y
    simp only [mem_univ, iff_true]
    exact isPreconnected_univ.subset_connectedComponentIn (mem_univ x) (subset_refl _) (mem_univ y)

/-! ## Section 2: Space of Ends `Ends K` & Freudenthal Compactification `Freudenthal K` -/

/-- The space of Freudenthal ends associated to a compact exhaustion `K`: nested sequences
`e : ℕ → Set W` where `e j` is a connected component of `(K j)ᶜ` and `e (j + 1) ⊆ e j`. -/
def Ends (K : CompactExhaustion W) : Type _ :=
  { e : ℕ → Set W // (∀ j, IsComplComponent K j (e j)) ∧ ∀ j, e (j + 1) ⊆ e j }

lemma Ends.isComplComponent {K : CompactExhaustion W} (e : Ends K) (j : ℕ) :
    IsComplComponent K j (e.1 j) :=
  e.2.1 j

lemma Ends.antitone {K : CompactExhaustion W} (e : Ends K) : Antitone e.1 :=
  antitone_nat_of_succ_le e.2.2

lemma Ends.meets_next {K : CompactExhaustion W} (e : Ends K) (j : ℕ) :
    (e.1 j ∩ (K (j + 1))ᶜ).Nonempty := by
  rcases (e.isComplComponent (j + 1)).nonempty with ⟨x, hx⟩
  exact ⟨x, e.2.2 j hx, (e.isComplComponent (j + 1)).subset hx⟩

lemma Ends.eq_of_eq_at_ge {K : CompactExhaustion W} {e₁ e₂ : Ends K} {j k : ℕ}
    (hjk : j ≤ k) (h : e₁.1 k = e₂.1 k) : e₁.1 j = e₂.1 j := by
  rcases (e₁.isComplComponent k).nonempty with ⟨x, hx⟩
  exact (e₁.isComplComponent j).eq_of_nonempty_inter (e₂.isComplComponent j)
    ⟨x, e₁.antitone hjk hx, e₂.antitone hjk (h ▸ hx)⟩

/-- Any unbounded component `U` of `(K n)ᶜ` contains an unbounded component `U'` of `(K (n+1))ᶜ`. -/
lemma exists_unbounded_child [ConnectedSpace W] [LocallyConnectedSpace W] [T2Space W]
    (K : CompactExhaustion W) {n : ℕ} {U : Set W}
    (hU : IsComplComponent K n U) (hunb : ∀ m, (U ∩ (K m)ᶜ).Nonempty) :
    ∃ U', IsComplComponent K (n + 1) U' ∧ U' ⊆ U ∧ ∀ m, (U' ∩ (K m)ᶜ).Nonempty := by
  classical
  by_contra hno
  push Not at hno
  set S : Set (Set W) :=
    { U' | IsComplComponent K (n + 1) U' ∧ (U' ∩ (K (n + 2))ᶜ).Nonempty ∧ U' ⊆ U }
  have hS_fin : S.Finite :=
    (finite_compl_components_meeting_next K (n + 1)).subset (fun U' h => ⟨h.1, h.2.1⟩)
  have hbound : ∀ U' ∈ S, ∃ m, U' ⊆ K m := by
    intro U' hU'
    rcases hno U' hU'.1 hU'.2.2 with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    intro x hx
    by_contra hxK
    have : x ∈ U' ∩ (K m)ᶜ := ⟨hx, hxK⟩
    rw [hm] at this
    exact this
  choose m_of hm_of using hbound
  let M : ℕ := max (n + 2) (hS_fin.toFinset.sup (fun U' => if h : U' ∈ S then m_of U' h else 0))
  rcases hunb M with ⟨x, hxU, hxKM⟩
  have hx_n1 : x ∈ (K (n + 1))ᶜ := fun hxK =>
    hxKM (K.subset (le_trans (Nat.le_succ (n + 1)) (le_max_left _ _)) hxK)
  have hx_n2 : x ∈ (K (n + 2))ᶜ := fun hxK =>
    hxKM (K.subset (le_max_left _ _) hxK)
  let U' := connectedComponentIn (K (n + 1))ᶜ x
  have hU'_comp : IsComplComponent K (n + 1) U' := ⟨x, hx_n1, rfl⟩
  have hxU' : x ∈ U' := mem_connectedComponentIn hx_n1
  have hU'_sub : U' ⊆ U :=
    hU.subset_of_nonempty_inter (Nat.le_succ n) hU'_comp ⟨x, hxU, hxU'⟩
  have hU'_mem : U' ∈ S := ⟨hU'_comp, ⟨x, hxU', hx_n2⟩, hU'_sub⟩
  have hm_le : m_of U' hU'_mem ≤ M := by
    refine le_trans ?_ (le_max_right _ _)
    have hmem_fin : U' ∈ hS_fin.toFinset := hS_fin.mem_toFinset.mpr hU'_mem
    have hle := Finset.le_sup (f := fun V => if h : V ∈ S then m_of V h else 0) hmem_fin
    simpa [dite_eq_left, hU'_mem] using hle
  exact hxKM (K.subset hm_le (hm_of U' hU'_mem hxU'))

/-- König-type extension: any unbounded component `V` of `(K J)ᶜ` is `e.1 J` for some end `e`. -/
lemma exists_end_of_unbounded [ConnectedSpace W] [LocallyConnectedSpace W] [T2Space W]
    (K : CompactExhaustion W) {J : ℕ} {V : Set W}
    (hV : IsComplComponent K J V) (hunb : ∀ m, (V ∩ (K m)ᶜ).Nonempty) :
    ∃ e : Ends K, e.1 J = V := by
  let P (k : ℕ) := { U : Set W // IsComplComponent K (J + k) U ∧ ∀ m, (U ∩ (K m)ᶜ).Nonempty }
  let step : ∀ k, P k → P (k + 1) := fun k u =>
    let h := exists_unbounded_child K u.2.1 u.2.2
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩
  let tail : ∀ k, P k := fun k => Nat.rec ⟨V, hV, hunb⟩ step k
  have htail_sub : ∀ k, (tail (k + 1)).1 ⊆ (tail k).1 := fun k =>
    (exists_unbounded_child K (tail k).2.1 (tail k).2.2).choose_spec.2.1
  rcases hV.nonempty with ⟨x₀, hx₀⟩
  have hx₀_compl : ∀ j ≤ J, x₀ ∈ (K j)ᶜ := fun j hj =>
    compl_subset_compl.mpr (K.subset hj) (hV.subset hx₀)
  let seq : ℕ → Set W := fun j =>
    if j ≤ J then connectedComponentIn (K j)ᶜ x₀ else (tail (j - J)).1
  have hseq_comp : ∀ j, IsComplComponent K j (seq j) := by
    intro j
    by_cases h : j ≤ J
    · simp only [seq, h, ↓reduceIte]
      exact ⟨x₀, hx₀_compl j h, rfl⟩
    · simp only [seq, h, ↓reduceIte]
      have hJ : J + (j - J) = j := Nat.add_sub_of_le (Nat.le_of_not_le h)
      simpa [hJ] using (tail (j - J)).2.1
  have hseq_J : seq J = V := by
    simp only [seq, le_refl, ↓reduceIte]
    exact (hV.eq_of_mem hx₀).symm
  have hseq_anti : ∀ j, seq (j + 1) ⊆ seq j := by
    intro j
    by_cases h1 : j + 1 ≤ J
    · have h0 : j ≤ J := Nat.le_of_succ_le h1
      simp only [seq, h1, h0, ↓reduceIte]
      exact (isConnected_connectedComponentIn_iff.mpr (hx₀_compl (j + 1) h1)).isPreconnected.subset_connectedComponentIn
        (mem_connectedComponentIn (hx₀_compl (j + 1) h1))
        ((connectedComponentIn_subset (K (j + 1))ᶜ x₀).trans
          (compl_subset_compl.mpr (K.subset_succ j)))
    · by_cases h0 : j ≤ J
      · have hjJ : j = J := Nat.le_antisymm h0 (Nat.le_of_lt_succ (Nat.lt_of_not_le h1))
        rw [hjJ]
        have hnot : ¬ (J + 1 ≤ J) := Nat.not_succ_le_self J
        simp only [seq, hnot, le_refl, ↓reduceIte]
        rw [Nat.add_sub_cancel_left, (hV.eq_of_mem hx₀).symm]
        exact htail_sub 0
      · simp only [seq, h1, h0, ↓reduceIte]
        have heq : j + 1 - J = (j - J) + 1 := Nat.sub_add_comm (Nat.le_of_not_le h0)
        rw [heq]
        exact htail_sub (j - J)
  exact ⟨⟨seq, hseq_comp, hseq_anti⟩, hseq_J⟩

/-- The underlying type of the Freudenthal compactification of `W` relative to `K`. -/
abbrev Freudenthal (K : CompactExhaustion W) : Type _ := W ⊕ Ends K

/-- Basic open neighborhood of an end determined by stage `j` and component `U` of `(K j)ᶜ`. -/
def endNbhd (K : CompactExhaustion W) (j : ℕ) (U : Set W) : Set (Freudenthal K) :=
  (Sum.inl '' U) ∪ (Sum.inr '' { e : Ends K | e.1 j = U })

/-- The topological basis generating the Freudenthal topology on `W ⊕ Ends K`. -/
def freudenthalBasis (K : CompactExhaustion W) : Set (Set (Freudenthal K)) :=
  { B | (∃ V : Set W, IsOpen V ∧ B = Sum.inl '' V) ∨
        (∃ (j : ℕ) (U : Set W), IsComplComponent K j U ∧ B = endNbhd K j U) }

instance instTopologicalSpaceFreudenthal (K : CompactExhaustion W) :
    TopologicalSpace (Freudenthal K) :=
  TopologicalSpace.generateFrom (freudenthalBasis K)

instance instTopologicalSpaceEnds (K : CompactExhaustion W) :
    TopologicalSpace (Ends K) :=
  TopologicalSpace.induced (Sum.inr : Ends K → Freudenthal K) inferInstance

lemma isTopologicalBasis_freudenthalBasis [T2Space W] [LocallyConnectedSpace W]
    (K : CompactExhaustion W) :
    TopologicalSpace.IsTopologicalBasis (freudenthalBasis K) := by
  refine ⟨?_, ?_, rfl⟩
  · rintro B₁ hB₁ B₂ hB₂ x ⟨hx₁, hx₂⟩
    rcases hB₁ with ⟨V₁, hV₁, rfl⟩ | ⟨j₁, U₁, hU₁, rfl⟩
    · rcases hB₂ with ⟨V₂, hV₂, rfl⟩ | ⟨j₂, U₂, hU₂, rfl⟩
      · refine ⟨Sum.inl '' (V₁ ∩ V₂), Or.inl ⟨V₁ ∩ V₂, hV₁.inter hV₂, rfl⟩, ?_, ?_⟩
        · rcases hx₁ with ⟨w, hw₁, rfl⟩
          rcases hx₂ with ⟨w', hw₂, hww⟩
          cases hww
          exact ⟨w, ⟨hw₁, hw₂⟩, rfl⟩
        · rintro _ ⟨w, ⟨hw₁, hw₂⟩, rfl⟩
          exact ⟨⟨w, hw₁, rfl⟩, ⟨w, hw₂, rfl⟩⟩
      · refine ⟨Sum.inl '' (V₁ ∩ U₂), Or.inl ⟨V₁ ∩ U₂, hV₁.inter hU₂.isOpen, rfl⟩, ?_, ?_⟩
        · rcases hx₁ with ⟨w, hw₁, rfl⟩
          rcases hx₂ with ⟨w', hw₂, hww⟩ | ⟨e, _, he⟩
          · cases hww; exact ⟨w, ⟨hw₁, hw₂⟩, rfl⟩
          · cases he
        · rintro _ ⟨w, ⟨hw₁, hw₂⟩, rfl⟩
          exact ⟨⟨w, hw₁, rfl⟩, Or.inl ⟨w, hw₂, rfl⟩⟩
    · rcases hB₂ with ⟨V₂, hV₂, rfl⟩ | ⟨j₂, U₂, hU₂, rfl⟩
      · refine ⟨Sum.inl '' (U₁ ∩ V₂), Or.inl ⟨U₁ ∩ V₂, hU₁.isOpen.inter hV₂, rfl⟩, ?_, ?_⟩
        · rcases hx₂ with ⟨w, hw₂, rfl⟩
          rcases hx₁ with ⟨w', hw₁, hww⟩ | ⟨e, _, he⟩
          · cases hww; exact ⟨w, ⟨hw₁, hw₂⟩, rfl⟩
          · cases he
        · rintro _ ⟨w, ⟨hw₁, hw₂⟩, rfl⟩
          exact ⟨Or.inl ⟨w, hw₁, rfl⟩, ⟨w, hw₂, rfl⟩⟩
      · cases x with
        | inl w =>
          have hw₁ : w ∈ U₁ := by
            rcases hx₁ with ⟨w', hw', hww⟩ | ⟨e, _, he⟩
            · cases hww; exact hw'
            · cases he
          have hw₂ : w ∈ U₂ := by
            rcases hx₂ with ⟨w', hw', hww⟩ | ⟨e, _, he⟩
            · cases hww; exact hw'
            · cases he
          refine ⟨Sum.inl '' (U₁ ∩ U₂), Or.inl ⟨U₁ ∩ U₂, hU₁.isOpen.inter hU₂.isOpen, rfl⟩,
            ⟨w, ⟨hw₁, hw₂⟩, rfl⟩, ?_⟩
          rintro _ ⟨w', ⟨h1, h2⟩, rfl⟩
          exact ⟨Or.inl ⟨w', h1, rfl⟩, Or.inl ⟨w', h2, rfl⟩⟩
        | inr e =>
          have he₁ : e.1 j₁ = U₁ := by
            rcases hx₁ with ⟨w, _, hw⟩ | ⟨e', he', hee⟩
            · cases hw
            · cases hee; exact he'
          have he₂ : e.1 j₂ = U₂ := by
            rcases hx₂ with ⟨w, _, hw⟩ | ⟨e', he', hee⟩
            · cases hw
            · cases hee; exact he'
          let m := max j₁ j₂
          refine ⟨endNbhd K m (e.1 m), Or.inr ⟨m, e.1 m, e.isComplComponent m, rfl⟩,
            Or.inr ⟨e, rfl, rfl⟩, ?_⟩
          rintro y (⟨w, hw, rfl⟩ | ⟨e', he', rfl⟩)
          · exact ⟨Or.inl ⟨w, he₁ ▸ e.antitone (le_max_left j₁ j₂) hw, rfl⟩,
                   Or.inl ⟨w, he₂ ▸ e.antitone (le_max_right j₁ j₂) hw, rfl⟩⟩
          · refine ⟨Or.inr ⟨e', ?_, rfl⟩, Or.inr ⟨e', ?_, rfl⟩⟩
            · exact (e'.eq_of_eq_at_ge (le_max_left j₁ j₂) he').trans he₁
            · exact (e'.eq_of_eq_at_ge (le_max_right j₁ j₂) he').trans he₂
  · ext x
    simp only [mem_sUnion, mem_univ, iff_true]
    cases x with
    | inl w =>
      exact ⟨Sum.inl '' Set.univ, Or.inl ⟨Set.univ, isOpen_univ, rfl⟩, ⟨w, mem_univ w, rfl⟩⟩
    | inr e =>
      exact ⟨endNbhd K 0 (e.1 0), Or.inr ⟨0, e.1 0, e.isComplComponent 0, rfl⟩,
        Or.inr ⟨e, rfl, rfl⟩⟩

lemma isOpen_inl_image (K : CompactExhaustion W) {V : Set W} (hV : IsOpen V) :
    IsOpen (Sum.inl '' V : Set (Freudenthal K)) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨V, hV, rfl⟩)

lemma isOpen_endNbhd (K : CompactExhaustion W) {j : ℕ} {U : Set W}
    (hU : IsComplComponent K j U) : IsOpen (endNbhd K j U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨j, U, hU, rfl⟩)

theorem isOpen_inl (K : CompactExhaustion W) :
    IsOpen (Set.range (Sum.inl : W → Freudenthal K)) := by
  rw [← Set.image_univ]
  exact isOpen_inl_image K isOpen_univ

theorem isClosed_inr (K : CompactExhaustion W) :
    IsClosed (Set.range (Sum.inr : Ends K → Freudenthal K)) := by
  rw [← isOpen_compl_iff]
  have h : (Set.range (Sum.inr : Ends K → Freudenthal K))ᶜ =
      Set.range (Sum.inl : W → Freudenthal K) := by
    ext x
    cases x <;> simp
  rw [h]
  exact isOpen_inl K

theorem dense_inl [T2Space W] [LocallyConnectedSpace W] (K : CompactExhaustion W) :
    Dense (Set.range (Sum.inl : W → Freudenthal K)) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  rcases hUne with ⟨x, hx⟩
  rcases (isTopologicalBasis_freudenthalBasis K).isOpen_iff.mp hU x hx with
    ⟨B, hB, hxB, hBU⟩
  rcases hB with ⟨V, _, rfl⟩ | ⟨j, C, hC, rfl⟩
  · rcases hxB with ⟨w, hw, rfl⟩
    exact ⟨Sum.inl w, hBU ⟨w, hw, rfl⟩, ⟨w, rfl⟩⟩
  · rcases hC.nonempty with ⟨w, hw⟩
    exact ⟨Sum.inl w, hBU (Or.inl ⟨w, hw, rfl⟩), ⟨w, rfl⟩⟩

lemma isOpenEmbedding_inl [T2Space W] [LocallyConnectedSpace W] (K : CompactExhaustion W) :
    IsOpenEmbedding (Sum.inl : W → Freudenthal K) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ Sum.inl_injective ?_
  · rw [continuous_generateFrom_iff]
    rintro B (⟨V, hV, rfl⟩ | ⟨j, U, hU, rfl⟩)
    · have : (Sum.inl : W → Freudenthal K) ⁻¹' (Sum.inl '' V) = V :=
        Set.preimage_image_eq V Sum.inl_injective
      rw [this]; exact hV
    · have : (Sum.inl : W → Freudenthal K) ⁻¹' (endNbhd K j U) = U := by
        ext w; simp [endNbhd]
      rw [this]; exact hU.isOpen
  · intro V hV
    exact isOpen_inl_image K hV

instance instT2SpaceFreudenthal [T2Space W] [LocallyConnectedSpace W]
    (K : CompactExhaustion W) : T2Space (Freudenthal K) where
  t2 x y hxy := by
    cases x with
    | inl w₁ =>
      cases y with
      | inl w₂ =>
        have hw : w₁ ≠ w₂ := fun h => hxy (congrArg Sum.inl h)
        rcases t2_separation hw with ⟨U, V, hU, hV, hw₁, hw₂, hdisj⟩
        refine ⟨Sum.inl '' U, Sum.inl '' V, isOpen_inl_image K hU, isOpen_inl_image K hV,
          ⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, rfl⟩, ?_⟩
        exact Set.disjoint_image_of_injective Sum.inl_injective hdisj
      | inr e =>
        rcases K.exists_mem w₁ with ⟨j, hj⟩
        have hw₁ : w₁ ∈ interior (K (j + 1)) := K.subset_interior_succ j hj
        refine ⟨Sum.inl '' interior (K (j + 1)), endNbhd K (j + 1) (e.1 (j + 1)),
          isOpen_inl_image K isOpen_interior, isOpen_endNbhd K (e.isComplComponent (j + 1)),
          ⟨w₁, hw₁, rfl⟩, Or.inr ⟨e, rfl, rfl⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro _ ⟨w, hwint, rfl⟩ (⟨w', hw', hww⟩ | ⟨e', _, he'⟩)
        · cases hww
          exact (e.isComplComponent (j + 1)).subset hw' (interior_subset hwint)
        · cases he'
    | inr e₁ =>
      cases y with
      | inl w₂ =>
        rcases K.exists_mem w₂ with ⟨j, hj⟩
        have hw₂ : w₂ ∈ interior (K (j + 1)) := K.subset_interior_succ j hj
        refine ⟨endNbhd K (j + 1) (e₁.1 (j + 1)), Sum.inl '' interior (K (j + 1)),
          isOpen_endNbhd K (e₁.isComplComponent (j + 1)), isOpen_inl_image K isOpen_interior,
          Or.inr ⟨e₁, rfl, rfl⟩, ⟨w₂, hw₂, rfl⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro _ (⟨w, hw, rfl⟩ | ⟨e', _, rfl⟩) ⟨w', hw'int, hww⟩
        · cases hww
          exact (e₁.isComplComponent (j + 1)).subset hw (interior_subset hw'int)
        · cases hww
      | inr e₂ =>
        have he : e₁ ≠ e₂ := fun h => hxy (congrArg Sum.inr h)
        have hex : ∃ j, e₁.1 j ≠ e₂.1 j := by
          by_contra hall
          push Not at hall
          exact he (Subtype.ext (funext hall))
        rcases hex with ⟨j, hj⟩
        have hdisj : Disjoint (e₁.1 j) (e₂.1 j) :=
          ((e₁.isComplComponent j).eq_or_disjoint (e₂.isComplComponent j)).resolve_left hj
        refine ⟨endNbhd K j (e₁.1 j), endNbhd K j (e₂.1 j),
          isOpen_endNbhd K (e₁.isComplComponent j), isOpen_endNbhd K (e₂.isComplComponent j),
          Or.inr ⟨e₁, rfl, rfl⟩, Or.inr ⟨e₂, rfl, rfl⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro _ (⟨w, hw₁, rfl⟩ | ⟨e', he'₁, rfl⟩) (⟨w', hw₂, hww⟩ | ⟨e'', he''₂, hee⟩)
        · cases hww; exact Set.disjoint_left.mp hdisj hw₁ hw₂
        · cases hee
        · cases hww
        · cases hee; exact hj (he'₁.symm.trans he''₂)

lemma countable_compl_components [T2Space W] [LocallyConnectedSpace W] [SecondCountableTopology W]
    (K : CompactExhaustion W) (j : ℕ) :
    { U : Set W | IsComplComponent K j U }.Countable := by
  rcases TopologicalSpace.exists_countable_dense W with ⟨D, hD_cnt, hD_dense⟩
  have hex : ∀ U : { U : Set W // IsComplComponent K j U }, ∃ d ∈ D, d ∈ U.1 := by
    intro U
    rcases hD_dense.inter_open_nonempty U.1 U.2.isOpen U.2.nonempty with ⟨d, hdU, hdD⟩
    exact ⟨d, hdD, hdU⟩
  choose f hfD hfU using hex
  have hinj : Function.Injective (fun U => (⟨f U, hfD U⟩ : D)) := by
    intro U₁ U₂ h
    have hfeq : f U₁ = f U₂ := congrArg Subtype.val h
    exact Subtype.ext (U₁.2.eq_of_nonempty_inter U₂.2 ⟨f U₁, hfU U₁, hfeq ▸ hfU U₂⟩)
  have _ : Countable D := hD_cnt.to_subtype
  exact Set.countable_coe_iff.mp hinj.countable

instance instSecondCountableFreudenthal [T2Space W] [LocallyConnectedSpace W]
    [SecondCountableTopology W] (K : CompactExhaustion W) :
    SecondCountableTopology (Freudenthal K) := by
  rcases TopologicalSpace.exists_countable_basis W with ⟨B_W, hBW_cnt, _, hBW_basis⟩
  let B₀ : Set (Set (Freudenthal K)) :=
    (fun V => Sum.inl '' V) '' B_W ∪
      ⋃ j : ℕ, (fun U => endNbhd K j U) '' { U | IsComplComponent K j U }
  have hB₀_cnt : B₀.Countable :=
    (hBW_cnt.image _).union (Set.countable_iUnion fun j => (countable_compl_components K j).image _)
  have hB₀_basis : TopologicalSpace.IsTopologicalBasis B₀ := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro B (⟨V, hV, rfl⟩ | hU)
      · exact isOpen_inl_image K (hBW_basis.isOpen hV)
      · rcases mem_iUnion.mp hU with ⟨j, U, hUj, rfl⟩
        exact isOpen_endNbhd K hUj
    · intro x U hxU hUopen
      rcases (isTopologicalBasis_freudenthalBasis K).isOpen_iff.mp hUopen x hxU with
        ⟨B, hB, hxB, hBU⟩
      rcases hB with ⟨V, hVopen, rfl⟩ | ⟨j, C, hC, rfl⟩
      · rcases hxB with ⟨w, hwV, rfl⟩
        rcases hBW_basis.isOpen_iff.mp hVopen w hwV with ⟨V', hV'B, hwV', hV'V⟩
        exact ⟨Sum.inl '' V', Or.inl ⟨V', hV'B, rfl⟩, ⟨w, hwV', rfl⟩,
          (Set.image_mono hV'V).trans hBU⟩
      · exact ⟨endNbhd K j C, Or.inr (mem_iUnion.mpr ⟨j, C, hC, rfl⟩), hxB, hBU⟩
  exact ⟨⟨B₀, hB₀_cnt, hB₀_basis.eq_generateFrom⟩⟩

/-- Helper type for Lemma 4.1: components of `(K j)ᶜ` meeting `(K (j + 1))ᶜ`. -/
private abbrev NextComp (K : CompactExhaustion W) (j : ℕ) : Type _ :=
  { U : Set W // IsComplComponent K j U ∧ (U ∩ (K (j + 1))ᶜ).Nonempty }

private def endCylinder (K : CompactExhaustion W) (j : ℕ) (U : Set W) : Set (Ends K) :=
  { e : Ends K | e.1 j = U }

lemma isOpen_endCylinder (K : CompactExhaustion W) {j : ℕ} {U : Set W}
    (hU : IsComplComponent K j U) : IsOpen (endCylinder K j U) := by
  have hpre : (Sum.inr : Ends K → Freudenthal K) ⁻¹' (endNbhd K j U) = endCylinder K j U := by
    ext e; simp [endNbhd, endCylinder]
  rw [← hpre]
  exact (isOpen_endNbhd K hU).preimage continuous_induced_dom

lemma isClopen_endCylinder (K : CompactExhaustion W) {j : ℕ} {U : Set W}
    (hU : IsComplComponent K j U) : IsClopen (endCylinder K j U) := by
  refine ⟨?_, isOpen_endCylinder K hU⟩
  rw [← isOpen_compl_iff]
  have hcompl : (endCylinder K j U)ᶜ =
      ⋃ (V : { V : Set W // IsComplComponent K j V ∧ V ≠ U }), endCylinder K j V.1 := by
    ext e
    simp only [mem_compl_iff, endCylinder, mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hne
      exact ⟨⟨e.1 j, e.isComplComponent j, hne⟩, rfl⟩
    · rintro ⟨⟨V, _, hVU⟩, rfl⟩
      exact hVU
  rw [hcompl]
  exact isOpen_iUnion fun V => isOpen_endCylinder K V.2.1

instance instCompactSpaceEnds [ConnectedSpace W] [LocallyConnectedSpace W] [T2Space W]
    (K : CompactExhaustion W) : CompactSpace (Ends K) := by
  let _ : ∀ j, TopologicalSpace (NextComp K j) := fun _ => ⊥
  have _ : ∀ j, DiscreteTopology (NextComp K j) := fun _ => ⟨rfl⟩
  have _ : ∀ j, Finite (NextComp K j) := fun j =>
    (finite_compl_components_meeting_next K j).to_subtype
  have _ : ∀ j, CompactSpace (NextComp K j) := fun _ => inferInstance
  let emb : Ends K → (∀ j, NextComp K j) :=
    fun e j => ⟨e.1 j, e.isComplComponent j, e.meets_next j⟩
  have hemb_ind : IsInducing emb := by
    constructor
    apply le_antisymm
    · -- `instTopologicalSpaceEnds K ≤ induced emb Pi` (i.e. `emb` is continuous)
      rw [Pi.topologicalSpace, induced_iInf]
      refine le_iInf fun j => ?_
      rw [induced_compose]
      rintro s ⟨t, _, rfl⟩
      have hs : (fun e : Ends K => emb e j) ⁻¹' t =
          ⋃ (U : t), endCylinder K j U.1.1 := by
        ext e
        simp only [mem_preimage, mem_iUnion, endCylinder, mem_ofPred_eq]
        constructor
        · intro he
          exact ⟨⟨emb e j, he⟩, rfl⟩
        · rintro ⟨⟨⟨V, hV⟩, hVt⟩, heV⟩
          have : emb e j = ⟨V, hV⟩ := Subtype.ext heV
          rw [this]; exact hVt
      change IsOpen ((fun e : Ends K => emb e j) ⁻¹' t)
      rw [hs]
      exact isOpen_iUnion fun U => isOpen_endCylinder K U.1.2.1
    · -- `induced emb Pi ≤ instTopologicalSpaceEnds K`
      show TopologicalSpace.induced emb Pi.topologicalSpace ≤
        TopologicalSpace.induced (Sum.inr : Ends K → Freudenthal K)
          (TopologicalSpace.generateFrom (freudenthalBasis K))
      rw [induced_generateFrom_eq]
      let t_ind : TopologicalSpace (Ends K) := TopologicalSpace.induced emb Pi.topologicalSpace
      intro s hs
      induction hs with
      | univ => exact @isOpen_univ _ t_ind
      | inter u v _ _ ihu ihv => exact @IsOpen.inter _ t_ind _ _ ihu ihv
      | sUnion S _ ih => exact @isOpen_sUnion _ t_ind _ ih
      | basic _ h =>
      rcases h with ⟨B, hB, rfl⟩
      rcases hB with ⟨V, _, rfl⟩ | ⟨j, U, hU, rfl⟩
      · have : (Sum.inr : Ends K → Freudenthal K) ⁻¹' (Sum.inl '' V) = ∅ := by
          ext e; simp
        rw [this]; exact @isOpen_empty _ t_ind
      · by_cases hnext : (U ∩ (K (j + 1))ᶜ).Nonempty
        · let u₀ : NextComp K j := ⟨U, hU, hnext⟩
          have hpre : (Sum.inr : Ends K → Freudenthal K) ⁻¹' (endNbhd K j U) =
              emb ⁻¹' ((fun f : ∀ k, NextComp K k => f j) ⁻¹' {u₀}) := by
            ext e
            simp only [endNbhd, mem_preimage, mem_union, mem_image, mem_ofPred_eq,
              mem_singleton_iff]
            constructor
            · rintro (⟨_, _, h⟩ | ⟨e', he', hee⟩)
              · cases h
              · cases hee; exact Subtype.ext he'
            · intro h
              exact Or.inr ⟨e, congrArg Subtype.val h, rfl⟩
          rw [hpre]
          exact ⟨_, (isOpen_discrete {u₀}).preimage (continuous_apply j), rfl⟩
        · have hempty : (Sum.inr : Ends K → Freudenthal K) ⁻¹' (endNbhd K j U) = ∅ := by
            ext e
            simp only [endNbhd, mem_preimage, mem_union, mem_image, mem_ofPred_eq,
              mem_empty_iff_false, iff_false]
            rintro (⟨_, _, h⟩ | ⟨e', he', hee⟩)
            · cases h
            · cases hee
              exact hnext (he' ▸ e.meets_next j)
          rw [hempty]; exact @isOpen_empty _ t_ind
  have hrange_closed : IsClosed (Set.range emb) := by
    have hrange : Set.range emb =
        ⋂ j : ℕ, { f : ∀ k, NextComp K k | (f (j + 1)).1 ⊆ (f j).1 } := by
      ext f
      simp only [mem_range, mem_iInter, mem_ofPred_eq]
      constructor
      · rintro ⟨e, rfl⟩ j
        exact e.2.2 j
      · intro hf
        refine ⟨⟨fun j => (f j).1, fun j => (f j).2.1, hf⟩, ?_⟩
        ext j
        rfl
    rw [hrange]
    refine isClosed_iInter fun j => ?_
    let S : Set (NextComp K (j + 1) × NextComp K j) := { p | p.1.1 ⊆ p.2.1 }
    have hcont : Continuous (fun f : ∀ k, NextComp K k => (f (j + 1), f j)) :=
      (continuous_apply (j + 1)).prodMk (continuous_apply j)
    exact (isClosed_discrete S).preimage hcont
  have hrange_comp : IsCompact (Set.range emb) := hrange_closed.isCompact
  rw [← isCompact_univ_iff]
  rw [hemb_ind.isCompact_iff, Set.image_univ]
  exact hrange_comp

instance instCompactSpaceFreudenthal [ConnectedSpace W] [LocallyConnectedSpace W] [T2Space W]
    (K : CompactExhaustion W) : CompactSpace (Freudenthal K) := by
  classical
  rw [← isCompact_univ_iff]
  rw [isCompact_iff_finite_subcover]
  intro ι U hU_open hU_cov
  have hend_cover : ∀ e : Ends K, ∃ (i : ι) (j : ℕ), endNbhd K j (e.1 j) ⊆ U i := by
    intro e
    have he_mem : Sum.inr e ∈ ⋃ i, U i := hU_cov (mem_univ (Sum.inr e))
    rcases mem_iUnion.mp he_mem with ⟨i, hi⟩
    rcases (isTopologicalBasis_freudenthalBasis K).isOpen_iff.mp (hU_open i) (Sum.inr e) hi with
      ⟨B, hB, hxB, hBU⟩
    rcases hB with ⟨V, _, rfl⟩ | ⟨j, C, _, rfl⟩
    · rcases hxB with ⟨_, _, h⟩; cases h
    · have heC : e.1 j = C := by
        rcases hxB with ⟨_, _, h⟩ | ⟨e', he', hee⟩
        · cases h
        · cases hee; exact he'
      exact ⟨i, j, heC.symm ▸ hBU⟩
  choose i_of j_of hsub_of using hend_cover
  have hcov_ends : (Set.univ : Set (Ends K)) ⊆
      ⋃ e : Ends K, endCylinder K (j_of e) (e.1 (j_of e)) := by
    intro e _
    exact mem_iUnion.mpr ⟨e, rfl⟩
  rcases isCompact_univ.elim_finite_subcover
      (fun e => endCylinder K (j_of e) (e.1 (j_of e)))
      (fun e => isOpen_endCylinder K (e.isComplComponent (j_of e))) hcov_ends with
    ⟨t_ends, ht_ends_cov⟩
  let J : ℕ := t_ends.sup j_of
  set B_comps : Set (Set W) :=
    { V | IsComplComponent K J V ∧ (V ∩ (K (J + 1))ᶜ).Nonempty ∧ ¬ ∃ e : Ends K, e.1 J = V }
  have hB_fin : B_comps.Finite :=
    (finite_compl_components_meeting_next K J).subset (fun V h => ⟨h.1, h.2.1⟩)
  have hB_bounded : ∀ V ∈ B_comps, ∃ m, V ⊆ K m := by
    intro V hV
    by_contra hunb
    push Not at hunb
    have hunb' : ∀ m, (V ∩ (K m)ᶜ).Nonempty := by
      intro m
      rcases Set.not_subset.mp (hunb m) with ⟨w, hwV, hwK⟩
      exact ⟨w, hwV, hwK⟩
    exact hV.2.2 (exists_end_of_unbounded K hV.1 hunb')
  choose m_of hm_of using hB_bounded
  let M : ℕ := max (J + 1) (hB_fin.toFinset.sup (fun V => if h : V ∈ B_comps then m_of V h else 0))
  have houtside : ∀ w ∈ (K M)ᶜ, ∃ e ∈ t_ends, Sum.inl w ∈ endNbhd K (j_of e) (e.1 (j_of e)) := by
    intro w hwM
    have hwJ : w ∈ (K J)ᶜ := fun hwK =>
      hwM (K.subset (le_trans (Nat.le_succ J) (le_max_left _ _)) hwK)
    have hwJ1 : w ∈ (K (J + 1))ᶜ := fun hwK =>
      hwM (K.subset (le_max_left _ _) hwK)
    let V := connectedComponentIn (K J)ᶜ w
    have hV_comp : IsComplComponent K J V := ⟨w, hwJ, rfl⟩
    have hwV : w ∈ V := mem_connectedComponentIn hwJ
    have hV_has_end : ∃ e : Ends K, e.1 J = V := by
      by_contra hno
      have hV_mem : V ∈ B_comps := ⟨hV_comp, ⟨w, hwV, hwJ1⟩, hno⟩
      have hm_le : m_of V hV_mem ≤ M := by
        refine le_trans ?_ (le_max_right _ _)
        have hmem_fin : V ∈ hB_fin.toFinset := hB_fin.mem_toFinset.mpr hV_mem
        have hle := Finset.le_sup (f := fun C => if h : C ∈ B_comps then m_of C h else 0) hmem_fin
        simpa [dite_eq_left, hV_mem] using hle
      exact hwM (K.subset hm_le (hm_of V hV_mem hwV))
    rcases hV_has_end with ⟨e₀, he₀⟩
    rcases mem_iUnion₂.mp (ht_ends_cov (mem_univ e₀)) with ⟨e, he_t, he₀_cyl⟩
    refine ⟨e, he_t, Or.inl ⟨w, ?_, rfl⟩⟩
    have hj_le : j_of e ≤ J := Finset.le_sup he_t
    have he₀_sub : e₀.1 J ⊆ e₀.1 (j_of e) := e₀.antitone hj_le
    rw [he₀] at he₀_sub
    have : e₀.1 (j_of e) = e.1 (j_of e) := he₀_cyl
    rw [← this]
    exact he₀_sub hwV
  have hKM_comp : IsCompact (Sum.inl '' K M : Set (Freudenthal K)) :=
    (K.isCompact M).image (isOpenEmbedding_inl K).continuous
  rcases hKM_comp.elim_finite_subcover U hU_open
      (fun x _ => hU_cov (mem_univ x)) with ⟨t_K, ht_K_cov⟩
  refine ⟨t_K ∪ t_ends.image i_of, ?_⟩
  intro x _
  cases x with
  | inl w =>
    by_cases hwM : w ∈ K M
    · rcases mem_iUnion₂.mp (ht_K_cov ⟨w, hwM, rfl⟩) with ⟨i, hi, hxi⟩
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_union_left _ hi, hxi⟩
    · rcases houtside w hwM with ⟨e, he_t, hxe⟩
      exact mem_iUnion₂.mpr ⟨i_of e, Finset.mem_union_right _ (Finset.mem_image_of_mem i_of he_t),
        hsub_of e hxe⟩
  | inr e₀ =>
    rcases mem_iUnion₂.mp (ht_ends_cov (mem_univ e₀)) with ⟨e, he_t, he₀_cyl⟩
    exact mem_iUnion₂.mpr ⟨i_of e, Finset.mem_union_right _ (Finset.mem_image_of_mem i_of he_t),
      hsub_of e (Or.inr ⟨e₀, he₀_cyl, rfl⟩)⟩

/-- **Zero-dimensionality of `Ends K`**: Every open cover of `Ends K` refines to a finite
pairwise-disjoint clopen cover. -/
theorem zero_dim_ends [ConnectedSpace W] [LocallyConnectedSpace W] [T2Space W]
    (K : CompactExhaustion W) {ι : Type*} (U : ι → Set (Ends K))
    (hopen : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ) :
    ∃ S : Finset (Set (Ends K)),
      (∀ V ∈ S, IsClopen V) ∧
      (S : Set (Set (Ends K))).PairwiseDisjoint id ∧
      (⋃ V ∈ S, V) = Set.univ ∧
      (∀ V ∈ S, ∃ i, V ⊆ U i) := by
  classical
  have hex : ∀ e : Ends K, ∃ (i : ι) (j : ℕ), endCylinder K j (e.1 j) ⊆ U i := by
    intro e
    have he : e ∈ ⋃ i, U i := hcov ▸ mem_univ e
    rcases mem_iUnion.mp he with ⟨i, hi⟩
    rcases isOpen_induced_iff.mp (hopen i) with ⟨V, hVopen, hVeq⟩
    have hVmem : Sum.inr e ∈ V := by
      have : e ∈ (Sum.inr : Ends K → Freudenthal K) ⁻¹' V := hVeq.symm ▸ hi
      exact this
    rcases (isTopologicalBasis_freudenthalBasis K).isOpen_iff.mp hVopen (Sum.inr e) hVmem with
      ⟨B, hB, hxB, hBV⟩
    rcases hB with ⟨O, _, rfl⟩ | ⟨j, C, _, rfl⟩
    · rcases hxB with ⟨_, _, h⟩; cases h
    · have heC : e.1 j = C := by
        rcases hxB with ⟨_, _, h⟩ | ⟨e', he', hee⟩
        · cases h
        · cases hee; exact he'
      refine ⟨i, j, ?_⟩
      intro e' he'
      have hmem : Sum.inr e' ∈ V := hBV (Or.inr ⟨e', he'.trans heC, rfl⟩)
      exact hVeq ▸ hmem
  choose i_of j_of hsub_of using hex
  have hcov_cyl : (Set.univ : Set (Ends K)) ⊆
      ⋃ e : Ends K, endCylinder K (j_of e) (e.1 (j_of e)) :=
    fun e _ => mem_iUnion.mpr ⟨e, rfl⟩
  rcases isCompact_univ.elim_finite_subcover
      (fun e => endCylinder K (j_of e) (e.1 (j_of e)))
      (fun e => isOpen_endCylinder K (e.isComplComponent (j_of e))) hcov_cyl with
    ⟨t, ht_cov⟩
  let J : ℕ := t.sup j_of
  set Used : Set (Set W) := { C | ∃ e : Ends K, e.1 J = C }
  have hUsed_fin : Used.Finite :=
    (finite_compl_components_meeting_next K J).subset (by
      rintro C ⟨e, rfl⟩
      exact ⟨e.isComplComponent J, e.meets_next J⟩)
  let S : Finset (Set (Ends K)) := hUsed_fin.toFinset.image (fun C => endCylinder K J C)
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro V hV
    rcases Finset.mem_image.mp hV with ⟨C, hC, rfl⟩
    rcases hUsed_fin.mem_toFinset.mp hC with ⟨e, rfl⟩
    exact isClopen_endCylinder K (e.isComplComponent J)
  · intro V₁ hV₁ V₂ hV₂ hne
    rcases Finset.mem_image.mp hV₁ with ⟨C₁, _, rfl⟩
    rcases Finset.mem_image.mp hV₂ with ⟨C₂, _, rfl⟩
    rw [Function.onFun, id_eq, Set.disjoint_left]
    intro e he₁ he₂
    exact hne (congrArg (endCylinder K J) (he₁.symm.trans he₂))
  · ext e
    simp only [mem_iUnion, mem_univ, iff_true]
    refine ⟨endCylinder K J (e.1 J), ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨e.1 J, hUsed_fin.mem_toFinset.mpr ⟨e, rfl⟩, rfl⟩
  · intro V hV
    rcases Finset.mem_image.mp hV with ⟨C, hC, rfl⟩
    rcases hUsed_fin.mem_toFinset.mp hC with ⟨e₀, rfl⟩
    rcases mem_iUnion₂.mp (ht_cov (mem_univ e₀)) with ⟨e, he_t, he₀_cyl⟩
    refine ⟨i_of e, ?_⟩
    intro e' he'
    have hj_le : j_of e ≤ J := Finset.le_sup he_t
    have he'_eq : e'.1 (j_of e) = e₀.1 (j_of e) := e'.eq_of_eq_at_ge hj_le he'
    exact hsub_of e (he'_eq.trans he₀_cyl)

end CompactExhaustionAndEnds

/-! ## Section 3: End Impressions in `OnePoint N` -/

section EndImpressions

variable {N : Type*} [TopologicalSpace N]

/-- The impression of an end `e : Ends K` of an open subset `W ⊆ N` in the one-point
compactification `OnePoint N`. -/
def endImpression {W : Set N} (K : CompactExhaustion ↥W) (_W : Set N) (e : Ends K) :
    Set (OnePoint N) :=
  ⋂ j : ℕ, closure ((OnePoint.some ∘ Subtype.val) '' (e.1 j))

lemma isClosed_endImpression {W : Set N} (K : CompactExhaustion ↥W) (e : Ends K) :
    IsClosed (endImpression K W e) :=
  isClosed_iInter fun _ => isClosed_closure

theorem isCompact_endImpression {W : Set N} (K : CompactExhaustion ↥W) (e : Ends K) :
    IsCompact (endImpression K W e) :=
  (isClosed_endImpression K e).isCompact

theorem nonempty_endImpression {W : Set N} (K : CompactExhaustion ↥W) (e : Ends K) :
    (endImpression K W e).Nonempty := by
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun j => closure ((OnePoint.some ∘ Subtype.val) '' (e.1 j))) ?_ ?_ ?_ ?_
  · intro j
    exact closure_mono (Set.image_mono (e.2.2 j))
  · intro j
    exact ((e.isComplComponent j).nonempty.image _).closure
  · exact isClosed_closure.isCompact
  · intro j
    exact isClosed_closure

theorem isConnected_endImpression [T2Space N] [LocallyCompactSpace N]
    {W : Set N} (K : CompactExhaustion ↥W) (e : Ends K) :
    IsConnected (endImpression K W e) := by
  refine ⟨nonempty_endImpression K e, ?_⟩
  intro U V hU hV hsub hU_ne hV_ne
  by_contra hdisj_imp
  rw [Set.not_nonempty_iff_eq_empty] at hdisj_imp
  let E := endImpression K W e
  have hE_closed : IsClosed E := isClosed_endImpression K e
  have hA_closed : IsClosed (E \ V) := hE_closed.sdiff hV
  have hB_closed : IsClosed (E \ U) := hE_closed.sdiff hU
  have hAB_disj : Disjoint (E \ V) (E \ U) := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    rcases hsub hxA.1 with hxU | hxV
    · exact hxB.2 hxU
    · exact hxA.2 hxV
  rcases normal_separation hA_closed hB_closed hAB_disj with
    ⟨U', V', hU'open, hV'open, hA_sub, hB_sub, hU'V'_disj⟩
  have hE_sub' : E ⊆ U' ∪ V' := by
    intro x hxE
    by_cases hxV : x ∈ V
    · by_cases hxU : x ∈ U
      · exfalso
        have : x ∈ E ∩ (U ∩ V) := ⟨hxE, hxU, hxV⟩
        rw [hdisj_imp] at this
        exact this
      · exact Or.inr (hB_sub ⟨hxE, hxU⟩)
    · exact Or.inl (hA_sub ⟨hxE, hxV⟩)
  have hU'_ne : (E ∩ U').Nonempty := by
    rcases hU_ne with ⟨x, hxE, hxU⟩
    have hx_notV : x ∉ V := fun hxV => by
      have : x ∈ E ∩ (U ∩ V) := ⟨hxE, hxU, hxV⟩
      rw [hdisj_imp] at this
      exact this
    exact ⟨x, hxE, hA_sub ⟨hxE, hx_notV⟩⟩
  have hV'_ne : (E ∩ V').Nonempty := by
    rcases hV_ne with ⟨x, hxE, hxV⟩
    have hx_notU : x ∉ U := fun hxU => by
      have : x ∈ E ∩ (U ∩ V) := ⟨hxE, hxU, hxV⟩
      rw [hdisj_imp] at this
      exact this
    exact ⟨x, hxE, hB_sub ⟨hxE, hx_notU⟩⟩
  let F : ℕ → Set (OnePoint N) := fun j => closure ((OnePoint.some ∘ Subtype.val) '' (e.1 j))
  have hF_anti : Antitone F := antitone_nat_of_succ_le fun j =>
    closure_mono (Set.image_mono (e.2.2 j))
  have hex_j : ∃ j, F j ⊆ U' ∪ V' := by
    by_contra hno
    push Not at hno
    have hne : ∀ j, (F j \ (U' ∪ V')).Nonempty := fun j => Set.sdiff_nonempty.mpr (hno j)
    have hinter : (⋂ j, (F j \ (U' ∪ V'))).Nonempty :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun j => F j \ (U' ∪ V'))
        (fun j => Set.sdiff_subset_sdiff_left (hF_anti (Nat.le_succ j)))
        hne
        (isClosed_closure.sdiff (hU'open.union hV'open)).isCompact
        (fun j => isClosed_closure.sdiff (hU'open.union hV'open))
    rcases hinter with ⟨x, hx⟩
    have hx_imp : x ∈ E := mem_iInter.mpr fun j => (mem_iInter.mp hx j).1
    have hx_not : x ∉ U' ∪ V' := (mem_iInter.mp hx 0).2
    exact hx_not (hE_sub' hx_imp)
  rcases hex_j with ⟨j, hj⟩
  have hcont : Continuous (OnePoint.some ∘ (Subtype.val : ↥W → N)) :=
    OnePoint.continuous_coe.comp continuous_subtype_val
  have hFj_conn : IsPreconnected (F j) :=
    ((e.isComplComponent j).isConnected.isPreconnected.image _ hcont.continuousOn).closure
  have hImp_sub : E ⊆ F j := iInter_subset F j
  rcases hFj_conn U' V' hU'open hV'open hj
      (hU'_ne.mono (Set.inter_subset_inter_left U' hImp_sub))
      (hV'_ne.mono (Set.inter_subset_inter_left V' hImp_sub)) with ⟨x, _, hxU', hxV'⟩
  exact Set.disjoint_left.mp hU'V'_disj hxU' hxV'

theorem endImpression_subset_frontier {W : Set N} (hW : IsOpen W)
    (K : CompactExhaustion ↥W) (e : Ends K) :
    endImpression K W e ⊆ closure (OnePoint.some '' W) \ (OnePoint.some '' W) := by
  intro p hp
  refine ⟨?_, ?_⟩
  · have hp0 : p ∈ closure ((OnePoint.some ∘ Subtype.val) '' (e.1 0)) := mem_iInter.mp hp 0
    refine closure_mono ?_ hp0
    rintro _ ⟨w, _, rfl⟩
    exact ⟨w.1, w.2, rfl⟩
  · rintro ⟨w, hwW, rfl⟩
    let w' : ↥W := ⟨w, hwW⟩
    rcases K.exists_mem w' with ⟨j, hj⟩
    have hw_int : w' ∈ interior (K (j + 1)) := K.subset_interior_succ j hj
    have hopen_emb : IsOpenEmbedding (OnePoint.some ∘ (Subtype.val : ↥W → N)) :=
      OnePoint.isOpenEmbedding_coe.comp hW.isOpenEmbedding_subtypeVal
    let O : Set (OnePoint N) := (OnePoint.some ∘ Subtype.val) '' interior (K (j + 1))
    have hO_open : IsOpen O := hopen_emb.isOpenMap _ isOpen_interior
    have hpO : OnePoint.some w ∈ O := ⟨w', hw_int, rfl⟩
    have hp_cl : OnePoint.some w ∈ closure ((OnePoint.some ∘ Subtype.val) '' (e.1 (j + 1))) :=
      mem_iInter.mp hp (j + 1)
    rcases mem_closure_iff.mp hp_cl O hO_open hpO with ⟨_, ⟨x, hxint, rfl⟩, ⟨y, hye, hxy⟩⟩
    have hxy' : x = y := hopen_emb.injective hxy.symm
    subst hxy'
    exact (e.isComplComponent (j + 1)).subset hye (interior_subset hxint)

end EndImpressions

/-! ## Section 4: Transitivity of Compactly Supported Homeomorphisms & Theorem 4.4 -/

section ManifoldTransitivityAndTheorem44

/-- Explicit homeomorphism of `EuclideanSpace ℝ (Fin n)` sending `0` to `v` (for `‖v‖ < R`)
and fixing everything outside `Metric.ball 0 R`, constructed via the Banach fixed-point
theorem applied to the contraction `x ↦ y - max 0 (1 - ‖x‖ / R) • v`. -/
noncomputable def euclideanBallShiftHomeo {n : ℕ} {R : ℝ} (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ < R) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) := by
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => max (0 : ℝ) (1 - ‖x‖ / R) • v
  let k : NNReal := ⟨‖v‖ / R, div_nonneg (norm_nonneg v) hR.le⟩
  have hk_lt : k < 1 := by
    change ‖v‖ / R < 1
    exact (div_lt_one hR).mpr hv
  have hg_lip : LipschitzWith k g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : g x - g y = (max (0 : ℝ) (1 - ‖x‖ / R) - max (0 : ℝ) (1 - ‖y‖ / R)) • v := by
      simp [g, sub_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have hmax : |max (0 : ℝ) (1 - ‖x‖ / R) - max (0 : ℝ) (1 - ‖y‖ / R)| ≤
        |(1 - ‖x‖ / R) - (1 - ‖y‖ / R)| := by
      simpa [max_comm] using abs_max_sub_max_le_abs (1 - ‖x‖ / R) (1 - ‖y‖ / R) 0
    have hnorm : |(1 - ‖x‖ / R) - (1 - ‖y‖ / R)| ≤ ‖x - y‖ / R := by
      have heq : (1 - ‖x‖ / R) - (1 - ‖y‖ / R) = (‖y‖ - ‖x‖) / R := by ring
      rw [heq, abs_div, abs_of_pos hR]
      exact div_le_div_of_nonneg_right (by simpa [norm_sub_rev] using abs_norm_sub_norm_le y x) hR.le
    calc |max (0 : ℝ) (1 - ‖x‖ / R) - max (0 : ℝ) (1 - ‖y‖ / R)| * ‖v‖
        ≤ (‖x - y‖ / R) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (hmax.trans hnorm) (norm_nonneg v)
      _ = (k : ℝ) * ‖x - y‖ := by
          change (‖x - y‖ / R) * ‖v‖ = (‖v‖ / R) * ‖x - y‖
          ring
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y x => y - g x
  have hT_contr : ∀ y : EuclideanSpace ℝ (Fin n), ContractingWith k (T y) := fun y => by
    refine ⟨hk_lt, LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_⟩
    have h : dist (T y x₁) (T y x₂) = dist (g x₁) (g x₂) := by
      simp [T, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
    rw [h]
    exact hg_lip.dist_le_mul x₁ x₂
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => x + g x
  let f_inv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => ContractingWith.fixedPoint (T y) (hT_contr y)
  have hf_right : Function.RightInverse f_inv f := fun y => by
    have hfix : y - g (f_inv y) = f_inv y := (hT_contr y).fixedPoint_isFixedPt
    change f_inv y + g (f_inv y) = y
    calc f_inv y + g (f_inv y) = (y - g (f_inv y)) + g (f_inv y) := by rw [hfix]
      _ = y := sub_add_cancel y (g (f_inv y))
  have hf_left : Function.LeftInverse f_inv f := fun x => by
    have hfix : Function.IsFixedPt (T (f x)) x := by
      change (x + g x) - g x = x
      exact add_sub_cancel_right x (g x)
    exact ((hT_contr (f x)).fixedPoint_unique hfix).symm
  have hf_cont : Continuous f := by
    have hg_cont : Continuous g := hg_lip.continuous
    exact continuous_id.add hg_cont
  have hf_inv_cont : Continuous f_inv := by
    have h1k : 0 < 1 - (k : ℝ) := sub_pos.mpr hk_lt
    let L : NNReal := ⟨(1 - (k : ℝ))⁻¹, inv_nonneg.mpr h1k.le⟩
    have hlip : LipschitzWith L f_inv := by
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
      have h1 : f_inv y₁ + g (f_inv y₁) = y₁ := hf_right y₁
      have h2 : f_inv y₂ + g (f_inv y₂) = y₂ := hf_right y₂
      have hdiff : f_inv y₁ - f_inv y₂ = (y₁ - y₂) - (g (f_inv y₁) - g (f_inv y₂)) := by
        calc f_inv y₁ - f_inv y₂
            = ((f_inv y₁ + g (f_inv y₁)) - (f_inv y₂ + g (f_inv y₂))) -
                (g (f_inv y₁) - g (f_inv y₂)) := by abel
          _ = (y₁ - y₂) - (g (f_inv y₁) - g (f_inv y₂)) := by rw [h1, h2]
      have hle1 : ‖f_inv y₁ - f_inv y₂‖ ≤ ‖y₁ - y₂‖ + ‖g (f_inv y₁) - g (f_inv y₂)‖ := by
        rw [hdiff]
        exact norm_sub_le _ _
      have hle2 : ‖g (f_inv y₁) - g (f_inv y₂)‖ ≤ (k : ℝ) * ‖f_inv y₁ - f_inv y₂‖ := by
        simpa [dist_eq_norm] using hg_lip.dist_le_mul (f_inv y₁) (f_inv y₂)
      have hle3 : (1 - (k : ℝ)) * ‖f_inv y₁ - f_inv y₂‖ ≤ ‖y₁ - y₂‖ := by linarith
      rw [dist_eq_norm, dist_eq_norm]
      change ‖f_inv y₁ - f_inv y₂‖ ≤ (1 - (k : ℝ))⁻¹ * ‖y₁ - y₂‖
      rw [inv_mul_eq_div, le_div_iff₀ h1k, mul_comm]
      exact hle3
    exact hlip.continuous
  exact ⟨⟨f, f_inv, hf_left, hf_right⟩, hf_cont, hf_inv_cont⟩

lemma euclideanBallShiftHomeo_zero {n : ℕ} {R : ℝ} (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ < R) :
    euclideanBallShiftHomeo hR hv 0 = v := by
  change (0 : EuclideanSpace ℝ (Fin n)) + max (0 : ℝ) (1 - ‖(0 : EuclideanSpace ℝ (Fin n))‖ / R) • v = v
  simp

lemma euclideanBallShiftHomeo_eq_self {n : ℕ} {R : ℝ} (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : R ≤ ‖x‖) :
    euclideanBallShiftHomeo hR hv x = x := by
  change x + max (0 : ℝ) (1 - ‖x‖ / R) • v = x
  have hle : 1 - ‖x‖ / R ≤ 0 := by
    have : 1 ≤ ‖x‖ / R := (one_le_div hR).mpr hx
    linarith
  simp [max_eq_left hle]

/-- **Transitivity of compactly supported homeomorphisms on connected open subsets of a manifold**:
Given a connected open subset `V` of a topological `n`-manifold `N` and any `x, y ∈ V`, there
exists `h : N ≃ₜ N` with `h x = y`, `IsCompact (closure {z | h z ≠ z})`, and
`closure {z | h z ≠ z} ⊆ V`. -/
theorem exists_compact_support_homeomorph_of_connected_open
    {N : Type*} [TopologicalSpace N] [T2Space N]
    {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {V : Set N} (hVopen : IsOpen V) (hVconn : IsConnected V)
    {x y : N} (hx : x ∈ V) (hy : y ∈ V) :
    ∃ h : N ≃ₜ N, h x = y ∧ IsCompact (closure {z | h z ≠ z}) ∧ closure {z | h z ≠ z} ⊆ V := by
  let R_rel : N → N → Prop := fun a b =>
    ∃ h : N ≃ₜ N, h a = b ∧ IsCompact (closure {z | h z ≠ z}) ∧ closure {z | h z ≠ z} ⊆ V
  have hR_refl : ∀ a, R_rel a a := fun a =>
    ⟨Homeomorph.refl N, rfl, by simp, by simp⟩
  have hR_symm : ∀ a b, R_rel a b → R_rel b a := by
    rintro a b ⟨h, hab, hcomp, hsub⟩
    have hsupp : {z | h.symm z ≠ z} = {z | h z ≠ z} := by
      ext z
      simp only [mem_ofPred_eq, ne_eq]
      constructor
      · intro hne heq
        exact hne (by simpa [heq] using h.symm_apply_apply z)
      · intro hne heq
        exact hne (by simpa [heq] using h.apply_symm_apply z)
    refine ⟨h.symm, by rw [← hab, h.symm_apply_apply], ?_, ?_⟩
    · rw [hsupp]; exact hcomp
    · rw [hsupp]; exact hsub
  have hR_trans : ∀ a b c, R_rel a b → R_rel b c → R_rel a c := by
    rintro a b c ⟨h₁, hab, hcomp₁, hsub₁⟩ ⟨h₂, hbc, hcomp₂, hsub₂⟩
    have hsupp_sub : {z | h₂ (h₁ z) ≠ z} ⊆ {z | h₁ z ≠ z} ∪ {z | h₂ z ≠ z} := by
      intro z hz
      by_cases h1z : h₁ z = z
      · right; simpa [h1z] using hz
      · left; exact h1z
    have hcl_sub : closure {z | (h₁.trans h₂) z ≠ z} ⊆
        closure {z | h₁ z ≠ z} ∪ closure {z | h₂ z ≠ z} := by
      calc closure {z | (h₁.trans h₂) z ≠ z}
          ⊆ closure ({z | h₁ z ≠ z} ∪ {z | h₂ z ≠ z}) := closure_mono hsupp_sub
        _ = closure {z | h₁ z ≠ z} ∪ closure {z | h₂ z ≠ z} := closure_union
    refine ⟨h₁.trans h₂, by simp [hab, hbc], ?_, ?_⟩
    · exact (hcomp₁.union hcomp₂).of_isClosed_subset isClosed_closure hcl_sub
    · exact hcl_sub.trans (union_subset hsub₁ hsub₂)
  -- Local chart lemma: every `a ∈ V` has an open neighborhood `U_a ⊆ V` contained in its orbit.
  have hlocal : ∀ a ∈ V, ∃ U : Set N, IsOpen U ∧ a ∈ U ∧ U ⊆ V ∧ ∀ b ∈ U, R_rel a b := by
    intro a haV
    let φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)) := chartAt (EuclideanSpace ℝ (Fin n)) a
    have ha_src : a ∈ φ.source := mem_chart_source (EuclideanSpace ℝ (Fin n)) a
    let O : Set N := φ.source ∩ V
    have hO_open : IsOpen O := φ.open_source.inter hVopen
    have hφO_open : IsOpen (φ '' O) := by
      have : φ '' O = φ.target ∩ φ.symm ⁻¹' O := by
        ext p
        constructor
        · rintro ⟨z, ⟨hzsrc, hzV⟩, rfl⟩
          exact ⟨φ.map_source hzsrc, by rw [mem_preimage, φ.left_inv hzsrc]; exact ⟨hzsrc, hzV⟩⟩
        · rintro ⟨hptgt, hpO⟩
          exact ⟨φ.symm p, hpO, φ.right_inv hptgt⟩
      rw [this]
      exact φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hO_open
    have ha_img : φ a ∈ φ '' O := ⟨a, ⟨ha_src, haV⟩, rfl⟩
    rcases Metric.isOpen_iff.mp hφO_open (φ a) ha_img with ⟨r, hr_pos, hball_sub⟩
    let R : ℝ := r / 2
    have hR_pos : 0 < R := half_pos hr_pos
    have hclosed_sub : Metric.closedBall (φ a) R ⊆ φ '' O :=
      (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hball_sub
    have hclosed_tgt : Metric.closedBall (φ a) R ⊆ φ.target :=
      hclosed_sub.trans (by rintro _ ⟨z, ⟨hzsrc, _⟩, rfl⟩; exact φ.map_source hzsrc)
    let U : Set N := φ.source ∩ φ ⁻¹' Metric.ball (φ a) R
    have hU_open : IsOpen U :=
      φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
    have ha_U : a ∈ U := ⟨ha_src, Metric.mem_ball_self hR_pos⟩
    have hU_sub : U ⊆ V := by
      intro b ⟨hbsrc, hbball⟩
      have hb_img : φ b ∈ φ '' O := hclosed_sub (Metric.ball_subset_closedBall hbball)
      rcases hb_img with ⟨z, ⟨hzsrc, hzV⟩, hzb⟩
      have : z = b := by
        have := congrArg φ.symm hzb
        simpa [φ.left_inv hzsrc, φ.left_inv hbsrc] using this
      exact this ▸ hzV
    refine ⟨U, hU_open, ha_U, hU_sub, ?_⟩
    intro b ⟨hbsrc, hbball⟩
    let c : EuclideanSpace ℝ (Fin n) := φ a
    let v : EuclideanSpace ℝ (Fin n) := φ b - c
    have hv_norm : ‖v‖ < R := by
      simpa [v, c, dist_eq_norm] using Metric.mem_ball.mp hbball
    let g0 : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) := euclideanBallShiftHomeo hR_pos hv_norm
    let shift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) := Homeomorph.addRight c
    let g : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) := shift.symm.trans (g0.trans shift)
    have hg_c : g c = φ b := by
      change g0 (c - c) + c = φ b
      rw [sub_self, euclideanBallShiftHomeo_zero]
      simp [v, c]
    have hg_fix : ∀ p : EuclideanSpace ℝ (Fin n), p ∉ Metric.ball c R → g p = p := by
      intro p hp
      have hge : R ≤ ‖p - c‖ := by
        simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hp
      have hfix0 : g0 (p - c) = p - c := euclideanBallShiftHomeo_eq_self hR_pos hv_norm hge
      change g0 (p - c) + c = p
      rw [hfix0]; abel
    have hg_symm_fix : ∀ p : EuclideanSpace ℝ (Fin n), p ∉ Metric.ball c R → g.symm p = p := by
      intro p hp
      have h1 := hg_fix p hp
      simpa [h1] using g.symm_apply_apply p
    have hg_maps_ball : ∀ p ∈ Metric.closedBall c R, g p ∈ Metric.closedBall c R := by
      intro p hp
      by_contra hnot
      have hnot_ball : g p ∉ Metric.ball c R := fun hb =>
        hnot (Metric.ball_subset_closedBall hb)
      have heq := hg_symm_fix (g p) hnot_ball
      rw [g.symm_apply_apply] at heq
      exact hnot (heq ▸ hp)
    have hg_symm_maps_ball : ∀ p ∈ Metric.closedBall c R, g.symm p ∈ Metric.closedBall c R := by
      intro p hp
      by_contra hnot
      have hnot_ball : g.symm p ∉ Metric.ball c R := fun hb =>
        hnot (Metric.ball_subset_closedBall hb)
      have heq := hg_fix (g.symm p) hnot_ball
      rw [g.apply_symm_apply] at heq
      exact hnot (heq ▸ hp)
    let K_ball : Set N := φ.symm '' Metric.closedBall c R
    have hK_comp : IsCompact K_ball :=
      (isCompact_closedBall c R).image_of_continuousOn
        (φ.continuousOn_symm.mono hclosed_tgt)
    have hK_closed : IsClosed K_ball := hK_comp.isClosed
    have hK_sub_src : K_ball ⊆ φ.source := by
      rintro _ ⟨p, hp, rfl⟩
      exact φ.map_target (hclosed_tgt hp)
    have hK_sub_V : K_ball ⊆ V := by
      rintro _ ⟨p, hp, rfl⟩
      rcases hclosed_sub hp with ⟨z, ⟨hzsrc, hzV⟩, hzp⟩
      rw [← hzp, φ.left_inv hzsrc]
      exact hzV
    classical
    let hf_fun : N → N := fun z => if z ∈ φ.source then φ.symm (g (φ z)) else z
    let hf_inv : N → N := fun z => if z ∈ φ.source then φ.symm (g.symm (φ z)) else z
    have hfun_eq_id : ∀ z ∉ K_ball, hf_fun z = z := by
      intro z hzK
      by_cases hzsrc : z ∈ φ.source
      · simp only [hf_fun, hzsrc, ↓reduceIte]
        have hz_not_ball : φ z ∉ Metric.ball c R := by
          intro hball
          exact hzK ⟨φ z, Metric.ball_subset_closedBall hball, φ.left_inv hzsrc⟩
        rw [hg_fix (φ z) hz_not_ball, φ.left_inv hzsrc]
      · simp [hf_fun, hzsrc]
    have hinv_eq_id : ∀ z ∉ K_ball, hf_inv z = z := by
      intro z hzK
      by_cases hzsrc : z ∈ φ.source
      · simp only [hf_inv, hzsrc, ↓reduceIte]
        have hz_not_ball : φ z ∉ Metric.ball c R := by
          intro hball
          exact hzK ⟨φ z, Metric.ball_subset_closedBall hball, φ.left_inv hzsrc⟩
        rw [hg_symm_fix (φ z) hz_not_ball, φ.left_inv hzsrc]
      · simp [hf_inv, hzsrc]
    have hfun_left : Function.LeftInverse hf_inv hf_fun := by
      intro z
      by_cases hzK : z ∈ K_ball
      · rcases hzK with ⟨p, hp, rfl⟩
        have hsrc1 : φ.symm p ∈ φ.source := φ.map_target (hclosed_tgt hp)
        have hgp : g p ∈ Metric.closedBall c R := hg_maps_ball p hp
        have hsrc2 : φ.symm (g p) ∈ φ.source := φ.map_target (hclosed_tgt hgp)
        simp only [hf_fun, hf_inv, hsrc1, ↓reduceIte, φ.right_inv (hclosed_tgt hp),
          hsrc2, φ.right_inv (hclosed_tgt hgp), g.symm_apply_apply]
      · rw [hfun_eq_id z hzK, hinv_eq_id z hzK]
    have hfun_right : Function.RightInverse hf_inv hf_fun := by
      intro z
      by_cases hzK : z ∈ K_ball
      · rcases hzK with ⟨p, hp, rfl⟩
        have hsrc1 : φ.symm p ∈ φ.source := φ.map_target (hclosed_tgt hp)
        have hgp : g.symm p ∈ Metric.closedBall c R := hg_symm_maps_ball p hp
        have hsrc2 : φ.symm (g.symm p) ∈ φ.source := φ.map_target (hclosed_tgt hgp)
        simp only [hf_fun, hf_inv, hsrc1, ↓reduceIte, φ.right_inv (hclosed_tgt hp),
          hsrc2, φ.right_inv (hclosed_tgt hgp), g.apply_symm_apply]
      · rw [hinv_eq_id z hzK, hfun_eq_id z hzK]
    have hfun_cont : Continuous hf_fun := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hzK : z ∈ K_ball
      · have hzsrc : z ∈ φ.source := hK_sub_src hzK
        have hgp : g (φ z) ∈ φ.target := by
          rcases hzK with ⟨p, hp, rfl⟩
          rw [φ.right_inv (hclosed_tgt hp)]
          exact hclosed_tgt (hg_maps_ball p hp)
        have hcont_at : ContinuousAt (fun w => φ.symm (g (φ w))) z :=
          ((φ.continuousAt_symm hgp).comp (g.continuous.continuousAt (x := φ z))).comp
            (φ.continuousAt hzsrc)
        refine hcont_at.congr ?_
        filter_upwards [φ.open_source.mem_nhds hzsrc] with w hw
        simp [hf_fun, hw]
      · refine continuousAt_id.congr ?_
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hzK] with w hw
        exact (hfun_eq_id w hw).symm
    have hinv_cont : Continuous hf_inv := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hzK : z ∈ K_ball
      · have hzsrc : z ∈ φ.source := hK_sub_src hzK
        have hgp : g.symm (φ z) ∈ φ.target := by
          rcases hzK with ⟨p, hp, rfl⟩
          rw [φ.right_inv (hclosed_tgt hp)]
          exact hclosed_tgt (hg_symm_maps_ball p hp)
        have hcont_at : ContinuousAt (fun w => φ.symm (g.symm (φ w))) z :=
          ((φ.continuousAt_symm hgp).comp (g.symm.continuous.continuousAt (x := φ z))).comp
            (φ.continuousAt hzsrc)
        refine hcont_at.congr ?_
        filter_upwards [φ.open_source.mem_nhds hzsrc] with w hw
        simp [hf_inv, hw]
      · refine continuousAt_id.congr ?_
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hzK] with w hw
        exact (hinv_eq_id w hw).symm
    let h : N ≃ₜ N := ⟨⟨hf_fun, hf_inv, hfun_left, hfun_right⟩, hfun_cont, hinv_cont⟩
    have h_a : h a = b := by
      change hf_fun a = b
      simp only [hf_fun, ha_src, ↓reduceIte]
      change φ.symm (g c) = b
      rw [hg_c, φ.left_inv hbsrc]
    have hsupp : {z | h z ≠ z} ⊆ K_ball := by
      intro z hz
      by_contra hzK
      exact hz (hfun_eq_id z hzK)
    have hcl_sub_K : closure {z | h z ≠ z} ⊆ K_ball :=
      closure_minimal hsupp hK_closed
    exact ⟨h, h_a, hK_comp.of_isClosed_subset isClosed_closure hcl_sub_K,
      hcl_sub_K.trans hK_sub_V⟩
  -- The orbit `O_x = {z ∈ V | R_rel x z}` and its complement in `V` are both open in `N`.
  let Ox : Set N := {z ∈ V | R_rel x z}
  let Cx : Set N := {z ∈ V | ¬ R_rel x z}
  have hOx_open : IsOpen Ox := by
    rw [isOpen_iff_forall_mem_open]
    intro a ⟨haV, hxa⟩
    rcases hlocal a haV with ⟨U, hUopen, haU, hUV, hUrel⟩
    refine ⟨U, ?_, hUopen, haU⟩
    intro b hbU
    exact ⟨hUV hbU, hR_trans x a b hxa (hUrel b hbU)⟩
  have hCx_open : IsOpen Cx := by
    rw [isOpen_iff_forall_mem_open]
    intro a ⟨haV, hxa⟩
    rcases hlocal a haV with ⟨U, hUopen, haU, hUV, hUrel⟩
    refine ⟨U, ?_, hUopen, haU⟩
    intro b hbU
    refine ⟨hUV hbU, fun hxb => hxa (hR_trans x b a hxb (hR_symm a b (hUrel b hbU)))⟩
  have hV_cov : V ⊆ Ox ∪ Cx := by
    intro z hzV
    by_cases hxz : R_rel x z
    · exact Or.inl ⟨hzV, hxz⟩
    · exact Or.inr ⟨hzV, hxz⟩
  by_contra hnot
  have hCx_ne : (V ∩ Cx).Nonempty := ⟨y, hy, hy, hnot⟩
  have hOx_ne : (V ∩ Ox).Nonempty := ⟨x, hx, hx, hR_refl x⟩
  rcases hVconn.isPreconnected Ox Cx hOx_open hCx_open hV_cov hOx_ne hCx_ne with
    ⟨z, _, ⟨_, hxz⟩, ⟨_, hnxz⟩⟩
  exact hnxz hxz

/-- Restricting a compactly supported homeomorphism `H : N ≃ₜ N` with support inside an open
set `W` yields a homeomorphism `h : ↥W ≃ₜ ↥W` with compact support contained in `Subtype.val ⁻¹' C`. -/
private noncomputable def restrictHomeoOfSupportSubset {N : Type*} [TopologicalSpace N]
    {W : Set N} (H : N ≃ₜ N) (hsub : closure {z | H z ≠ z} ⊆ W) : ↥W ≃ₜ ↥W := by
  have hmaps : ∀ w : ↥W, H w.1 ∈ W := fun w => by
    by_cases hfix : H w.1 = w.1
    · rw [hfix]; exact w.2
    · have hne : H (H w.1) ≠ H w.1 := fun heq => hfix (H.injective heq)
      exact hsub (subset_closure hne)
  have hmaps_symm : ∀ w : ↥W, H.symm w.1 ∈ W := fun w => by
    by_cases hfix : H.symm w.1 = w.1
    · rw [hfix]; exact w.2
    · have hne : H (H.symm w.1) ≠ H.symm w.1 := by
        rw [H.apply_symm_apply]; exact Ne.symm hfix
      exact hsub (subset_closure hne)
  refine
    { toFun := fun w => ⟨H w.1, hmaps w⟩
      invFun := fun w => ⟨H.symm w.1, hmaps_symm w⟩
      left_inv := fun w => Subtype.ext (H.symm_apply_apply w.1)
      right_inv := fun w => Subtype.ext (H.apply_symm_apply w.1)
      continuous_toFun := (H.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (H.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

/-- **Theorem 4.4 (`non_extension_of_nontrivial_impression`)**:
Let `N` be a connected, second-countable, Hausdorff topological `n`-manifold, let `W ⊆ N`
be a connected, non-compact open subset with compact exhaustion `K`, and let `e : Ends K` be
an end whose impression `endImpression K W e` in `OnePoint N` is nontrivial (contains at least
two distinct points). Then there exists a homeomorphism `h : ↥W ≃ₜ ↥W` that does not extend
to any homeomorphism `H : N ≃ₜ N`. -/
theorem non_extension_of_nontrivial_impression
    {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
    {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {W : Set N} (hWopen : IsOpen W) [ConnectedSpace ↥W] [NoncompactSpace ↥W]
    (K : CompactExhaustion ↥W) (e : Ends K)
    (hnt : (endImpression K W e).Nontrivial) :
    ∃ h : ↥W ≃ₜ ↥W, ¬ ∃ H : N ≃ₜ N, ∀ w : ↥W, H w.1 = (h w).1 := by
  classical
  have _ : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) N
  have _ : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) N
  have _ : LocallyConnectedSpace ↥W := hWopen.locallyConnectedSpace
  -- Pick two distinct points `p, q ∈ endImpression K W e`, with `p = OnePoint.some a` finite.
  rcases hnt with ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩
  have hex_finite : ∃ (a : N) (q : OnePoint N),
      OnePoint.some a ∈ endImpression K W e ∧ q ∈ endImpression K W e ∧
      OnePoint.some a ≠ q := by
    cases p₁ with
    | infty =>
      cases p₂ with
      | infty => exact absurd rfl hp₁₂
      | coe a => exact ⟨a, OnePoint.infty, hp₂, hp₁, fun h => hp₁₂ h.symm⟩
    | coe a => exact ⟨a, p₂, hp₁, hp₂, hp₁₂⟩
  rcases hex_finite with ⟨a, q, hp_mem, hq_mem, hpq⟩
  -- Separate `OnePoint.some a` and `q` by disjoint open neighborhoods in `OnePoint N`.
  rcases t2_separation hpq with ⟨Up, Uq, hUp_open, hUq_open, haUp, hqUq, hUpUq_disj⟩
  -- Pick a countable antitone neighborhood basis `B : ℕ → Set N` of `a` in `N`.
  rcases Filter.exists_antitone_basis (𝓝 a) with ⟨B, hB_basis⟩
  -- Helper: for any `j : ℕ` and open `O ∈ 𝓝 a`, `e.1 j` meets `Subtype.val ⁻¹' O`.
  have hmeet_a : ∀ (j : ℕ) (O : Set N), IsOpen O → a ∈ O →
      ∃ w ∈ e.1 j, w.1 ∈ O := by
    intro j O hO haO
    have hO_op : IsOpen (OnePoint.some '' O : Set (OnePoint N)) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap O hO
    have hp_cl : OnePoint.some a ∈ closure ((OnePoint.some ∘ Subtype.val) '' (e.1 j)) :=
      mem_iInter.mp hp_mem j
    rcases mem_closure_iff.mp hp_cl _ hO_op ⟨a, haO, rfl⟩ with
      ⟨_, ⟨z, hzO, rfl⟩, ⟨w, hwe, hwz⟩⟩
    have : w.1 = z := Option.some_injective N hwz
    exact ⟨w, hwe, this ▸ hzO⟩
  -- Helper: for any `j : ℕ`, `e.1 j` has a point mapped into `Uq`.
  have hmeet_q : ∀ j : ℕ, ∃ w ∈ e.1 j, OnePoint.some w.1 ∈ Uq := by
    intro j
    have hq_cl : q ∈ closure ((OnePoint.some ∘ Subtype.val) '' (e.1 j)) :=
      mem_iInter.mp hq_mem j
    rcases mem_closure_iff.mp hq_cl Uq hUq_open hqUq with
      ⟨_, hzUq, ⟨w, hwe, rfl⟩⟩
    exact ⟨w, hwe, hzUq⟩
  -- Define a single stage of the inductive construction.
  let StageData (k : ℕ) (j : ℕ) :=
    Σ' (x y z : ↥W) (hk : ↥W ≃ₜ ↥W) (m j_next : ℕ),
      x ∈ e.1 j ∧ y ∈ e.1 j ∧ x.1 ∈ B k ∧ OnePoint.some x.1 ∈ Up ∧
      OnePoint.some y.1 ∈ Uq ∧ hk x = y ∧
      closure {w : ↥W | hk w ≠ w} ⊆ e.1 j ∧
      closure {w : ↥W | hk w ≠ w} ⊆ K m ∧
      j < m ∧ z ∈ e.1 m ∧ z.1 ∈ B k ∧ m < j_next ∧ z ∈ K j_next
  let mkStage : ∀ k j : ℕ, StageData k j := fun k j => by
    -- Pick `x ∈ e.1 j` with `x.1 ∈ interior (B k) ∩ (OnePoint.some ⁻¹' Up)`.
    have hBk_nhds : B k ∈ 𝓝 a := hB_basis.mem k
    have hUp_nhds : OnePoint.some ⁻¹' Up ∈ 𝓝 a :=
      (hUp_open.preimage OnePoint.continuous_coe).mem_nhds haUp
    let O_k : Set N := interior (B k) ∩ (OnePoint.some ⁻¹' Up)
    have hOk_open : IsOpen O_k := isOpen_interior.inter (hUp_open.preimage OnePoint.continuous_coe)
    have ha_Ok : a ∈ O_k := ⟨mem_interior_iff_mem_nhds.mpr hBk_nhds, haUp⟩
    have hx_ex := hmeet_a j O_k hOk_open ha_Ok
    let x : ↥W := hx_ex.choose
    have hx_e : x ∈ e.1 j := hx_ex.choose_spec.1
    have hx_Bk : x.1 ∈ B k := interior_subset hx_ex.choose_spec.2.1
    have hx_Up : OnePoint.some x.1 ∈ Up := hx_ex.choose_spec.2.2
    have hy_ex := hmeet_q j
    let y : ↥W := hy_ex.choose
    have hy_e : y ∈ e.1 j := hy_ex.choose_spec.1
    have hy_Uq : OnePoint.some y.1 ∈ Uq := hy_ex.choose_spec.2
    -- Apply transitivity on the connected open subset `V_j = Subtype.val '' (e.1 j)` of `N`.
    let Vj : Set N := Subtype.val '' (e.1 j)
    have hVj_open : IsOpen Vj :=
      hWopen.isOpenEmbedding_subtypeVal.isOpenMap _ (e.isComplComponent j).isOpen
    have hVj_conn : IsConnected Vj :=
      (e.isComplComponent j).isConnected.image Subtype.val continuous_subtype_val.continuousOn
    have htrans := exists_compact_support_homeomorph_of_connected_open (n := n) hVj_open hVj_conn
      ⟨x, hx_e, rfl⟩ ⟨y, hy_e, rfl⟩
    let Hk : N ≃ₜ N := htrans.choose
    have hHk_xy : Hk x.1 = y.1 := htrans.choose_spec.1
    have hHk_comp : IsCompact (closure {z | Hk z ≠ z}) := htrans.choose_spec.2.1
    have hHk_sub_Vj : closure {z | Hk z ≠ z} ⊆ Vj := htrans.choose_spec.2.2
    have hHk_sub_W : closure {z | Hk z ≠ z} ⊆ W :=
      hHk_sub_Vj.trans (by rintro _ ⟨w, _, rfl⟩; exact w.2)
    let hk : ↥W ≃ₜ ↥W := restrictHomeoOfSupportSubset Hk hHk_sub_W
    have hhk_xy : hk x = y := Subtype.ext hHk_xy
    -- Show `closure {w : ↥W | hk w ≠ w}` is compact and contained in `e.1 j`.
    have hsupp_pre : {w : ↥W | hk w ≠ w} = Subtype.val ⁻¹' {z : N | Hk z ≠ z} := by
      ext w
      simp [hk, restrictHomeoOfSupportSubset, Subtype.ext_iff]
    have hcl_sub_pre : closure {w : ↥W | hk w ≠ w} ⊆
        Subtype.val ⁻¹' closure {z : N | Hk z ≠ z} := by
      rw [hsupp_pre]
      exact continuous_subtype_val.closure_preimage_subset _
    have hcl_sub_ej : closure {w : ↥W | hk w ≠ w} ⊆ e.1 j := by
      intro w hw
      rcases hHk_sub_Vj (hcl_sub_pre hw) with ⟨w', hw', hww'⟩
      exact (Subtype.ext hww'.symm) ▸ hw'
    have hpre_comp : IsCompact (Subtype.val ⁻¹' closure {z : N | Hk z ≠ z} : Set ↥W) := by
      rw [hWopen.isOpenEmbedding_subtypeVal.isInducing.isCompact_iff]
      have himg : Subtype.val '' (Subtype.val ⁻¹' closure {z : N | Hk z ≠ z} : Set ↥W) =
          closure {z : N | Hk z ≠ z} := by
        ext z
        simp only [mem_image, mem_preimage]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hz; exact ⟨⟨z, hHk_sub_W hz⟩, hz, rfl⟩
      rw [himg]
      exact hHk_comp
    have hcl_comp : IsCompact (closure {w : ↥W | hk w ≠ w}) :=
      hpre_comp.of_isClosed_subset isClosed_closure hcl_sub_pre
    have hm_ex := K.exists_superset_of_isCompact hcl_comp
    let m : ℕ := max (j + 1) hm_ex.choose
    have hjm : j < m := Nat.lt_of_succ_le (le_max_left _ _)
    have hcl_Km : closure {w : ↥W | hk w ≠ w} ⊆ K m :=
      hm_ex.choose_spec.trans (K.subset (le_max_right _ _))
    -- Pick `z ∈ e.1 m` with `z.1 ∈ interior (B k) ⊆ B k`.
    have hz_ex := hmeet_a m (interior (B k)) isOpen_interior (mem_interior_iff_mem_nhds.mpr hBk_nhds)
    let z : ↥W := hz_ex.choose
    have hz_e : z ∈ e.1 m := hz_ex.choose_spec.1
    have hz_Bk : z.1 ∈ B k := interior_subset hz_ex.choose_spec.2
    have hjn_ex := K.exists_mem z
    let j_next : ℕ := max (m + 1) hjn_ex.choose
    have hm_jn : m < j_next := Nat.lt_of_succ_le (le_max_left _ _)
    have hz_Kjn : z ∈ K j_next := K.subset (le_max_right _ _) hjn_ex.choose_spec
    exact ⟨x, y, z, hk, m, j_next, hx_e, hy_e, hx_Bk, hx_Up, hy_Uq, hhk_xy,
      hcl_sub_ej, hcl_Km, hjm, hz_e, hz_Bk, hm_jn, hz_Kjn⟩
  -- Build the sequence of stages recursively.
  let stageJ : ℕ → ℕ := fun k => Nat.rec 0 (fun n jn => (mkStage n jn).2.2.2.2.2.1) k
  let stage (k : ℕ) : StageData k (stageJ k) := mkStage k (stageJ k)
  let xSeq : ℕ → ↥W := fun k => (stage k).1
  let ySeq : ℕ → ↥W := fun k => (stage k).2.1
  let zSeq : ℕ → ↥W := fun k => (stage k).2.2.1
  let hkSeq : ℕ → (↥W ≃ₜ ↥W) := fun k => (stage k).2.2.2.1
  let mSeq : ℕ → ℕ := fun k => (stage k).2.2.2.2.1
  let S : ℕ → Set ↥W := fun k => closure {w : ↥W | hkSeq k w ≠ w}
  have hstageJ_succ : ∀ k, stageJ (k + 1) = (stage k).2.2.2.2.2.1 := fun _ => rfl
  have hjm : ∀ k, stageJ k < mSeq k := fun k => (stage k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm_jnext : ∀ k, mSeq k < stageJ (k + 1) := fun k =>
    (stage k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hstageJ_strict : StrictMono stageJ :=
    strictMono_nat_of_lt_succ fun k => (hjm k).trans (hm_jnext k)
  have hS_sub_ej : ∀ k, S k ⊆ e.1 (stageJ k) := fun k =>
    (stage k).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS_sub_Km : ∀ k, S k ⊆ K (mSeq k) := fun k =>
    (stage k).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS_sub_compl : ∀ k, S k ⊆ (K (stageJ k))ᶜ := fun k =>
    (hS_sub_ej k).trans (e.isComplComponent (stageJ k)).subset
  have hS_disj : Pairwise fun k l => Disjoint (S k) (S l) := by
    intro k l hne
    wlog hlt : k < l generalizing k l
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    rw [Set.disjoint_left]
    intro w hwk hwl
    have hle : mSeq k ≤ stageJ l :=
      le_trans (le_of_lt (hm_jnext k)) (hstageJ_strict.monotone (Nat.succ_le_of_lt hlt))
    exact hS_sub_compl l hwl (K.subset hle (hS_sub_Km k hwk))
  have hhk_fix_outside : ∀ k w, w ∉ S k → hkSeq k w = w := by
    intro k w hw
    by_contra hne
    exact hw (subset_closure hne)
  have hhk_symm_fix_outside : ∀ k w, w ∉ S k → (hkSeq k).symm w = w := by
    intro k w hw
    have h := hhk_fix_outside k w hw
    simpa [h] using (hkSeq k).symm_apply_apply w
  have hhk_maps_S : ∀ k w, w ∈ S k → hkSeq k w ∈ S k := by
    intro k w hw
    by_contra hnot
    have h := hhk_symm_fix_outside k (hkSeq k w) hnot
    rw [(hkSeq k).symm_apply_apply] at h
    exact hnot (h ▸ hw)
  have hhk_symm_maps_S : ∀ k w, w ∈ S k → (hkSeq k).symm w ∈ S k := by
    intro k w hw
    by_contra hnot
    have h := hhk_fix_outside k ((hkSeq k).symm w) hnot
    rw [(hkSeq k).apply_symm_apply] at h
    exact hnot (h ▸ hw)
  -- Define `h` and `h_inv` by acting as `hkSeq k` on `S k` and identity outside `⋃ k, S k`.
  let h_fun : ↥W → ↥W := fun w => if hex : ∃ k, w ∈ S k then hkSeq hex.choose w else w
  let h_inv : ↥W → ↥W := fun w => if hex : ∃ k, w ∈ S k then (hkSeq hex.choose).symm w else w
  have h_fun_on_S : ∀ k w, w ∈ S k → h_fun w = hkSeq k w := by
    intro k w hwk
    have hex : ∃ l, w ∈ S l := ⟨k, hwk⟩
    simp only [h_fun, hex, ↓reduceDIte]
    have heq : hex.choose = k := by
      by_contra hne
      exact Set.disjoint_left.mp (hS_disj hne) hex.choose_spec hwk
    rw [heq]
  have h_inv_on_S : ∀ k w, w ∈ S k → h_inv w = (hkSeq k).symm w := by
    intro k w hwk
    have hex : ∃ l, w ∈ S l := ⟨k, hwk⟩
    simp only [h_inv, hex, ↓reduceDIte]
    have heq : hex.choose = k := by
      by_contra hne
      exact Set.disjoint_left.mp (hS_disj hne) hex.choose_spec hwk
    rw [heq]
  have h_left : Function.LeftInverse h_inv h_fun := by
    intro w
    by_cases hex : ∃ k, w ∈ S k
    · rcases hex with ⟨k, hwk⟩
      rw [h_fun_on_S k w hwk, h_inv_on_S k _ (hhk_maps_S k w hwk), (hkSeq k).symm_apply_apply]
    · simp [h_fun, h_inv, hex]
  have h_right : Function.RightInverse h_inv h_fun := by
    intro w
    by_cases hex : ∃ k, w ∈ S k
    · rcases hex with ⟨k, hwk⟩
      rw [h_inv_on_S k w hwk, h_fun_on_S k _ (hhk_symm_maps_S k w hwk), (hkSeq k).apply_symm_apply]
    · simp [h_fun, h_inv, hex]
  -- Finite prefix compositions `compHomeo r = hkSeq (r-1) ∘ ... ∘ hkSeq 0`.
  let compHomeo : ℕ → (↥W ≃ₜ ↥W) := fun r =>
    Nat.rec (Homeomorph.refl ↥W) (fun k acc => acc.trans (hkSeq k)) r
  have hcomp_eq : ∀ r w, (∀ k ≥ r, w ∉ S k) → compHomeo r w = h_fun w := by
    intro r
    induction r with
    | zero =>
      intro w hw
      have hno : ¬ ∃ k, w ∈ S k := by rintro ⟨k, hwk⟩; exact hw k (Nat.zero_le k) hwk
      simp [compHomeo, h_fun, hno]
    | succ r ih =>
      intro w hw
      change hkSeq r (compHomeo r w) = h_fun w
      by_cases hwr : w ∈ S r
      · have hnot_lt : ∀ k ≥ r, k ≠ r → w ∉ S k := fun k _ hne =>
          fun hwk => Set.disjoint_left.mp (hS_disj hne) hwk hwr
        have hnot_lt' : ∀ k < r, w ∉ S k := fun k hlt =>
          fun hwk => Set.disjoint_left.mp (hS_disj hlt.ne) hwk hwr
        -- `compHomeo r` fixes `w` since `w ∉ S k` for all `k < r`.
        have hfix_r : ∀ t ≤ r, compHomeo t w = w := by
          intro t ht
          induction t with
          | zero => rfl
          | succ t iht =>
            change hkSeq t (compHomeo t w) = w
            rw [iht (Nat.le_of_succ_le ht)]
            exact hhk_fix_outside t w (hnot_lt' t ht)
        rw [hfix_r r (le_refl r), h_fun_on_S r w hwr]
      · have hw_ge : ∀ k ≥ r, w ∉ S k := by
          intro k hk
          rcases Nat.eq_or_lt_of_le hk with rfl | hlt
          · exact hwr
          · exact hw k hlt
        rw [ih w hw_ge]
        have hfun_not_Sr : h_fun w ∉ S r := by
          by_cases hex : ∃ k, w ∈ S k
          · rcases hex with ⟨k, hwk⟩
            have hne : k ≠ r := fun h => hwr (h ▸ hwk)
            rw [h_fun_on_S k w hwk]
            exact fun hmem => Set.disjoint_left.mp (hS_disj hne) (hhk_maps_S k w hwk) hmem
          · simp [h_fun, hex, hwr]
        exact hhk_fix_outside r (h_fun w) hfun_not_Sr
  have hcomp_symm_eq : ∀ r w, (∀ k ≥ r, w ∉ S k) → (compHomeo r).symm w = h_inv w := by
    intro r w hw
    have hinv_ge : ∀ k ≥ r, h_inv w ∉ S k := by
      intro k hk hmem
      by_cases hex : ∃ l, w ∈ S l
      · rcases hex with ⟨l, hwl⟩
        rw [h_inv_on_S l w hwl] at hmem
        have hlk : l = k := by
          by_contra hne
          exact Set.disjoint_left.mp (hS_disj hne) (hhk_symm_maps_S l w hwl) hmem
        exact hw k hk (hlk ▸ hwl)
      · simp [h_inv, hex] at hmem
        exact hw k hk hmem
    have h1 := hcomp_eq r (h_inv w) hinv_ge
    rw [h_right w] at h1
    simpa [h1] using (compHomeo r).symm_apply_apply (h_inv w)
  -- Continuity of `h_fun` and `h_inv` via local agreement with `compHomeo r`.
  have h_cont : Continuous h_fun := by
    rw [continuous_iff_continuousAt]
    intro w₀
    rcases K.exists_mem w₀ with ⟨r, hr⟩
    have hw₀_int : w₀ ∈ interior (K (stageJ (r + 1))) :=
      (K.subset_interior_succ r hr |> interior_mono (K.subset (hstageJ_strict.id_le (r + 1))))
    refine (compHomeo (r + 1)).continuous.continuousAt.congr ?_
    filter_upwards [isOpen_interior.mem_nhds hw₀_int] with w hw
    exact hcomp_eq (r + 1) w fun k hk hwk =>
      hS_sub_compl k hwk (K.subset (hstageJ_strict.monotone hk) (interior_subset hw))
  have h_inv_cont : Continuous h_inv := by
    rw [continuous_iff_continuousAt]
    intro w₀
    rcases K.exists_mem w₀ with ⟨r, hr⟩
    have hw₀_int : w₀ ∈ interior (K (stageJ (r + 1))) :=
      (K.subset_interior_succ r hr |> interior_mono (K.subset (hstageJ_strict.id_le (r + 1))))
    refine (compHomeo (r + 1)).symm.continuous.continuousAt.congr ?_
    filter_upwards [isOpen_interior.mem_nhds hw₀_int] with w hw
    exact hcomp_symm_eq (r + 1) w fun k hk hwk =>
      hS_sub_compl k hwk (K.subset (hstageJ_strict.monotone hk) (interior_subset hw))
  let h : ↥W ≃ₜ ↥W := ⟨⟨h_fun, h_inv, h_left, h_right⟩, h_cont, h_inv_cont⟩
  refine ⟨h, ?_⟩
  rintro ⟨H, hH⟩
  -- Step 1: `zSeq k → a` and `h (zSeq k) = zSeq k`, hence `H a = a`.
  have hz_fixed : ∀ k, h (zSeq k) = zSeq k := by
    intro k
    have hno : ¬ ∃ i, zSeq k ∈ S i := by
      rintro ⟨i, hzi⟩
      by_cases hik : i ≤ k
      · have hle : mSeq i ≤ mSeq k := by
          rcases Nat.eq_or_lt_of_le hik with rfl | hlt
          · exact le_refl _
          · exact le_of_lt ((hm_jnext i).trans_le
              ((hstageJ_strict.monotone (Nat.succ_le_of_lt hlt)).trans (le_of_lt (hjm k))))
        have hz_em : zSeq k ∈ e.1 (mSeq k) :=
          (stage k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        exact (e.isComplComponent (mSeq k)).subset hz_em (K.subset hle (hS_sub_Km i hzi))
      · have hgt : k < i := Nat.lt_of_not_le hik
        have hle : stageJ (k + 1) ≤ stageJ i := hstageJ_strict.monotone (Nat.succ_le_of_lt hgt)
        have hz_Kjn : zSeq k ∈ K (stageJ (k + 1)) :=
          (stage k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        exact hS_sub_compl i hzi (K.subset hle hz_Kjn)
    change h_fun (zSeq k) = zSeq k
    simp [h_fun, hno]
  have hz_tendsto : Tendsto (fun k => (zSeq k).1) atTop (𝓝 a) := by
    rw [hB_basis.tendsto_right_iff]
    intro k _
    filter_upwards [Filter.eventually_ge_atTop k] with l hl
    exact hB_basis.antitone hl (stage l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHa : H a = a := by
    have h1 : Tendsto (fun k => H (zSeq k).1) atTop (𝓝 (H a)) :=
      (H.continuous.tendsto a).comp hz_tendsto
    have h2 : (fun k => H (zSeq k).1) = (fun k => (zSeq k).1) := by
      ext k; rw [hH (zSeq k), hz_fixed k]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 hz_tendsto
  -- Step 2: `xSeq k → a`, `h (xSeq k) = ySeq k`, and `OnePoint.some (ySeq k).1 ∈ Uq`, contradiction!
  have hx_moved : ∀ k, h (xSeq k) = ySeq k := by
    intro k
    have hx_Up : OnePoint.some (xSeq k).1 ∈ Up := (stage k).2.2.2.2.2.2.2.2.2.1
    have hy_Uq : OnePoint.some (ySeq k).1 ∈ Uq := (stage k).2.2.2.2.2.2.2.2.2.2.1
    have hxy_ne : xSeq k ≠ ySeq k := fun heq =>
      Set.disjoint_left.mp hUpUq_disj hx_Up (heq ▸ hy_Uq)
    have hhk_xy : hkSeq k (xSeq k) = ySeq k := (stage k).2.2.2.2.2.2.2.2.2.2.2.1
    have hx_Sk : xSeq k ∈ S k := subset_closure (by change hkSeq k (xSeq k) ≠ xSeq k; rw [hhk_xy]; exact hxy_ne.symm)
    change h_fun (xSeq k) = ySeq k
    rw [h_fun_on_S k (xSeq k) hx_Sk, hhk_xy]
  have hx_tendsto : Tendsto (fun k => (xSeq k).1) atTop (𝓝 a) := by
    rw [hB_basis.tendsto_right_iff]
    intro k _
    filter_upwards [Filter.eventually_ge_atTop k] with l hl
    exact hB_basis.antitone hl (stage l).2.2.2.2.2.2.2.2.1
  have hy_tendsto : Tendsto (fun k => OnePoint.some (ySeq k).1) atTop (𝓝 (OnePoint.some a)) := by
    have h1 : Tendsto (fun k => H (xSeq k).1) atTop (𝓝 a) := by
      simpa [Function.comp_def, hHa] using (H.continuous.tendsto a).comp hx_tendsto
    have h2 : (fun k => H (xSeq k).1) = (fun k => (ySeq k).1) := by
      ext k; rw [hH (xSeq k), hx_moved k]
    rw [h2] at h1
    exact (OnePoint.continuous_coe.tendsto a).comp h1
  have hev : ∀ᶠ k in atTop, OnePoint.some (ySeq k).1 ∈ Up :=
    hy_tendsto.eventually (hUp_open.mem_nhds haUp)
  rcases hev.exists with ⟨k, hkUp⟩
  exact Set.disjoint_left.mp hUpUq_disj hkUp (stage k).2.2.2.2.2.2.2.2.2.2.1

end ManifoldTransitivityAndTheorem44

end ScottishBook166
