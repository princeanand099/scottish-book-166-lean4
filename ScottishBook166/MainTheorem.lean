import ChallengeDefs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import ScottishBook166.AutoContinuity1D
import ScottishBook166.FreudenthalEnds
import ScottishBook166.HomeoSimplicity
import ScottishBook166.ManifoldCohomology
import ScottishBook166.OneDimDichotomy
import ScottishBook166.OneManifoldClass
import ScottishBook166.PolishTopology
import ScottishBook166.RubinReconstruction

/-!
# Main Theorems: Theorem 1.2(a) and Theorem 1.1 (Scottish Book Problem 166)

This file assembles the complete proof of:
* `ScottishBook166.theorem_1_2_a_proved` (Theorem 1.2(a)): for non-homeomorphic connected
  second-countable Hausdorff manifolds `M, N` of dimensions `m, n ≥ 1` with `M ≇ ℝ` or
  `N ≇ S¹`, `Homeo(M) ≇ InvarianceGroup g` for every `g ∈ C(N, ℝ)`.
* `ScottishBook166.theorem_1_1_proved` (Theorem 1.1 / Scottish Book Problem 166): for any
  non-homeomorphic connected second-countable Hausdorff manifolds `M, N` of dimensions
  `m, n ≥ 1`, there exists `f₀ ∈ C(M, ℝ)` such that `InvarianceGroup f₀ ≇ InvarianceGroup g`
  for every `g ∈ C(N, ℝ)`.
-/

namespace ScottishBook166

open Set Topology Metric TopologicalSpace

/-! ### Section 1: Manifold and Open-Subspace Helpers -/

section ManifoldHelpers

/-- A topological `m`-manifold with `1 ≤ m` has no isolated points. -/
lemma manifold_no_isolated_points {M : Type*} [TopologicalSpace M] {m : ℕ} (hm : 1 ≤ m)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] (x : M) : ¬ IsOpen ({x} : Set M) := by
  intro hopen
  let e := chartAt (EuclideanSpace ℝ (Fin m)) x
  have hx : x ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin m)) x
  have himg_open : IsOpen (e '' ({x} : Set M)) :=
    e.isOpen_image_of_subset_source hopen (singleton_subset_iff.mpr hx)
  rw [image_singleton] at himg_open
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp himg_open (e x) (mem_singleton (e x))
  let y : EuclideanSpace ℝ (Fin m) := e x + (ε / 2) • unitVec hm
  have hy_ball : y ∈ Metric.ball (e x) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - e x = (ε / 2) • unitVec hm := by simp [y]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hεpos), norm_unitVec hm, mul_one]
    linarith
  have hyeq : y = e x := mem_singleton_iff.mp (hεsub hy_ball)
  have h0 : (ε / 2) • unitVec hm = 0 := by
    have : e x + (ε / 2) • unitVec hm = e x + 0 := by simpa [y] using hyeq
    exact add_left_cancel this
  have hn0 : ‖(ε / 2) • unitVec hm‖ = 0 := by rw [h0, norm_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hεpos), norm_unitVec hm, mul_one] at hn0
  linarith

/-- Endow a nonempty open subset `U` of a `ChartedSpace H N` with its induced `ChartedSpace H ↥U`. -/
@[instance_reducible]
noncomputable def openSubtypeChartedSpace {H N : Type*} [TopologicalSpace H] [TopologicalSpace N]
    [ChartedSpace H N] {U : Set N} (hU : IsOpen U) [Nonempty ↥U] : ChartedSpace H ↥U :=
  let ι : OpenPartialHomeomorph ↥U N :=
    hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  { atlas := { φ : OpenPartialHomeomorph ↥U H | ∃ e ∈ atlas H N, φ = ι.trans e }
    chartAt := fun x => ι.trans (chartAt H x.1)
    mem_chart_source := fun x => ⟨mem_univ x, mem_chart_source H x.1⟩
    chart_mem_atlas := fun x => ⟨chartAt H x.1, chart_mem_atlas H x.1, rfl⟩ }

/-- A homeomorphism `e : X ≃ₜ Y` induces a group isomorphism
`InvarianceGroup (f.comp ⟨e, e.continuous⟩) ≃* InvarianceGroup f`. -/
def invarianceGroupCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (f : C(Y, ℝ)) :
    InvarianceGroup (f.comp ⟨e, e.continuous⟩) ≃* InvarianceGroup f where
  toFun h := ⟨e.symm.trans (h.1.trans e), fun y => by
    change f (e (h.1 (e.symm y))) = f y
    have := h.2 (e.symm y)
    simpa using this⟩
  invFun k := ⟨e.trans (k.1.trans e.symm), fun x => by
    change f (e (e.symm (k.1 (e x)))) = f (e x)
    rw [e.apply_symm_apply]
    exact k.2 (e x)⟩
  left_inv h := by
    apply Subtype.ext
    ext x
    change e.symm (e (h.1 (e.symm (e x)))) = h.1 x
    simp
  right_inv k := by
    apply Subtype.ext
    ext y
    change e (e.symm (k.1 (e (e.symm y)))) = k.1 y
    simp
  map_mul' h₁ h₂ := by
    apply Subtype.ext
    ext y
    change e (h₁.1 (h₂.1 (e.symm y))) = e (h₁.1 (e.symm (e (h₂.1 (e.symm y)))))
    simp

/-- Isomorphism between `Auto1D.HomeoIccSubgroup` and `HomeoIccSubgroup` (identical carriers). -/
def auto1DHomeoIccEquiv : Auto1D.HomeoIccSubgroup ≃* HomeoIccSubgroup where
  toFun u := ⟨u.1, u.2⟩
  invFun u := ⟨u.1, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end ManifoldHelpers

/-! ### Section 2: Extending Compactly Supported Homeomorphisms from Open Subsets -/

section OpenExtension

open scoped Classical

variable {N : Type*} [TopologicalSpace N] [T2Space N]

/-- A homeomorphism `h : ↥U ≃ₜ ↥U` has compact support in `↥U` if it fixes the complement of
some compact subset `K ⊆ ↥U`. -/
def HasCompactSupportIn {U : Set N} (h : ↥U ≃ₜ ↥U) : Prop :=
  ∃ K : Set ↥U, IsCompact K ∧ ∀ x ∉ K, h x = x

/-- Subgroup of `↥U ≃ₜ ↥U` consisting of homeomorphisms with compact support in `↥U`. -/
def compactSupportSubgroup (U : Set N) : Subgroup (↥U ≃ₜ ↥U) where
  carrier := {h | HasCompactSupportIn h}
  mul_mem' {a b} := by
    rintro ⟨Ka, hKa, ha⟩ ⟨Kb, hKb, hb⟩
    refine ⟨Ka ∪ Kb, hKa.union hKb, fun x hx => ?_⟩
    rw [mem_union, not_or] at hx
    change a (b x) = x
    rw [hb x hx.2, ha x hx.1]
  one_mem' := ⟨∅, isCompact_empty, fun _ _ => rfl⟩
  inv_mem' {a} := by
    rintro ⟨Ka, hKa, ha⟩
    refine ⟨Ka, hKa, fun x hx => a.symm_apply_eq.mpr (ha x hx).symm⟩

/-- Every `ballGenSubgroup ↥U` element has compact support in `↥U`. -/
lemma ballGenSubgroup_le_compactSupportSubgroup
    [SecondCountableTopology N] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {U : Set N} (hU : IsOpen U) [ConnectedSpace ↥U] :
    @ballGenSubgroup ↥U _ _ _ _ n (openSubtypeChartedSpace hU) ≤ compactSupportSubgroup U := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥U := openSubtypeChartedSpace hU
  rw [ballGenSubgroup, Subgroup.closure_le]
  rintro h ⟨e, c, r, _, hcl, hhsupp⟩
  refine ⟨e.symm '' Metric.closedBall c r,
    (isCompact_closedBall c r).image_of_continuousOn (e.continuousOn_symm.mono hcl),
    fun x hx => hhsupp x (fun hmem => hx (image_mono Metric.ball_subset_closedBall hmem))⟩

/-- Extend a compactly supported homeomorphism `h : ↥U ≃ₜ ↥U` (on an open set `U ⊆ N`) by the
identity outside `U` to a global homeomorphism `N ≃ₜ N`. -/
noncomputable def extendCompactSupp {U : Set N} (hU : IsOpen U)
    (h : ↥U ≃ₜ ↥U) (hh : HasCompactSupportIn h) : N ≃ₜ N :=
  let K : Set ↥U := hh.choose
  let hKcomp : IsCompact K := hh.choose_spec.1
  let hKfix : ∀ x ∉ K, h x = x := hh.choose_spec.2
  have hKfix_symm : ∀ x ∉ K, h.symm x = x := fun x hx => h.symm_apply_eq.mpr (hKfix x hx).symm
  let f : N → N := fun x => if hx : x ∈ U then (h ⟨x, hx⟩).1 else x
  let g : N → N := fun x => if hx : x ∈ U then (h.symm ⟨x, hx⟩).1 else x
  have hf_left : Function.LeftInverse g f := fun x => by
    by_cases hx : x ∈ U
    · simp only [f, g, hx, ↓reduceDIte, (h ⟨x, hx⟩).2, Subtype.coe_eta, h.symm_apply_apply]
    · simp only [f, g, hx, ↓reduceDIte]
  have hf_right : Function.RightInverse g f := fun x => by
    by_cases hx : x ∈ U
    · simp only [f, g, hx, ↓reduceDIte, (h.symm ⟨x, hx⟩).2, Subtype.coe_eta, h.apply_symm_apply]
    · simp only [f, g, hx, ↓reduceDIte]
  have hcont_aux : ∀ (k : ↥U ≃ₜ ↥U), (∀ x ∉ K, k x = x) →
      Continuous (fun x => if hx : x ∈ U then (k ⟨x, hx⟩).1 else x) := by
    intro k hk
    let KN : Set N := Subtype.val '' K
    have hKN_closed : IsClosed KN := (hKcomp.image continuous_subtype_val).isClosed
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · have h1 : ContinuousOn (fun z => if hz : z ∈ U then (k ⟨z, hz⟩).1 else z) U := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : U.domRestrict (fun z => if hz : z ∈ U then (k ⟨z, hz⟩).1 else z) =
            fun z : ↥U => (k z).1 := by
          funext z
          simp [domRestrict, z.2]
        rw [heq]
        exact continuous_subtype_val.comp k.continuous
      exact h1.continuousAt (hU.mem_nhds hx)
    · have hxKN : x ∈ KNᶜ := by
        rintro ⟨z, _, rfl⟩
        exact hx z.2
      refine continuousAt_id.congr ?_
      filter_upwards [hKN_closed.isOpen_compl.mem_nhds hxKN] with z hz
      by_cases hzu : z ∈ U
      · simp only [hzu, ↓reduceDIte, id_eq]
        have hnotK : (⟨z, hzu⟩ : ↥U) ∉ K := fun hm => hz ⟨⟨z, hzu⟩, hm, rfl⟩
        rw [hk ⟨z, hzu⟩ hnotK]
      · simp [hzu]
  ⟨⟨f, g, hf_left, hf_right⟩, hcont_aux h hKfix, hcont_aux h.symm hKfix_symm⟩

lemma extendCompactSupp_apply_of_mem {U : Set N} (hU : IsOpen U)
    (h : ↥U ≃ₜ ↥U) (hh : HasCompactSupportIn h) {x : N} (hx : x ∈ U) :
    extendCompactSupp hU h hh x = (h ⟨x, hx⟩).1 := by
  simp [extendCompactSupp, hx]

lemma extendCompactSupp_eq_self {U : Set N} (hU : IsOpen U)
    (h : ↥U ≃ₜ ↥U) (hh : HasCompactSupportIn h) {x : N} (hx : x ∉ U) :
    extendCompactSupp hU h hh x = x := by
  simp [extendCompactSupp, hx]

/-- Injective group homomorphism extending `ballGenSubgroup ↥U` (for a connected open subset
`U ⊆ g ⁻¹' {c₀}`) into `InvarianceGroup g`. -/
noncomputable def extendBallGenToInv
    [SecondCountableTopology N] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {g : C(N, ℝ)} {c₀ : ℝ} {U : Set N} (hU : IsOpen U) (hUg : ∀ x ∈ U, g x = c₀)
    [ConnectedSpace ↥U] :
    @ballGenSubgroup ↥U _ _ _ _ n (openSubtypeChartedSpace hU) →* InvarianceGroup g := by
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥U := openSubtypeChartedSpace hU
  have hle : ∀ h : ballGenSubgroup (m := n) ↥U, HasCompactSupportIn h.1 := fun h =>
    ballGenSubgroup_le_compactSupportSubgroup (n := n) hU h.2
  refine
    { toFun := fun h => ⟨extendCompactSupp hU h.1 (hle h), fun x => by
        by_cases hx : x ∈ U
        · rw [extendCompactSupp_apply_of_mem hU h.1 (hle h) hx,
              hUg _ (h.1 ⟨x, hx⟩).2, hUg x hx]
        · rw [extendCompactSupp_eq_self hU h.1 (hle h) hx]⟩
      map_one' := by
        apply Subtype.ext
        ext x
        change extendCompactSupp hU (1 : ↥U ≃ₜ ↥U) (hle 1) x = x
        by_cases hx : x ∈ U
        · rw [extendCompactSupp_apply_of_mem hU _ _ hx]; rfl
        · rw [extendCompactSupp_eq_self hU _ _ hx]
      map_mul' := fun h₁ h₂ => by
        apply Subtype.ext
        ext x
        change extendCompactSupp hU (h₁.1 * h₂.1) (hle (h₁ * h₂)) x =
          extendCompactSupp hU h₁.1 (hle h₁) (extendCompactSupp hU h₂.1 (hle h₂) x)
        by_cases hx : x ∈ U
        · rw [extendCompactSupp_apply_of_mem hU _ _ hx,
              extendCompactSupp_apply_of_mem hU _ _ hx,
              extendCompactSupp_apply_of_mem hU _ _ (h₂.1 ⟨x, hx⟩).2]
          rfl
        · rw [extendCompactSupp_eq_self hU _ _ hx,
              extendCompactSupp_eq_self hU _ _ hx, extendCompactSupp_eq_self hU _ _ hx] }

lemma extendBallGenToInv_apply_of_mem
    [SecondCountableTopology N] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {g : C(N, ℝ)} {c₀ : ℝ} {U : Set N} (hU : IsOpen U) (hUg : ∀ x ∈ U, g x = c₀)
    [ConnectedSpace ↥U]
    (h : @ballGenSubgroup ↥U _ _ _ _ n (openSubtypeChartedSpace hU))
    {x : N} (hx : x ∈ U) :
    ((extendBallGenToInv (n := n) hU hUg h : InvarianceGroup g) : N ≃ₜ N) x = (h.1 ⟨x, hx⟩).1 := by
  dsimp only [extendBallGenToInv, MonoidHom.coe_mk, OneHom.coe_mk]
  exact extendCompactSupp_apply_of_mem hU h.1 _ hx

lemma extendBallGenToInv_eq_self
    [SecondCountableTopology N] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {g : C(N, ℝ)} {c₀ : ℝ} {U : Set N} (hU : IsOpen U) (hUg : ∀ x ∈ U, g x = c₀)
    [ConnectedSpace ↥U]
    (h : @ballGenSubgroup ↥U _ _ _ _ n (openSubtypeChartedSpace hU))
    {x : N} (hx : x ∉ U) :
    ((extendBallGenToInv (n := n) hU hUg h : InvarianceGroup g) : N ≃ₜ N) x = x := by
  dsimp only [extendBallGenToInv, MonoidHom.coe_mk, OneHom.coe_mk]
  exact extendCompactSupp_eq_self hU h.1 _ hx

lemma extendBallGenToInv_injective
    [SecondCountableTopology N] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {g : C(N, ℝ)} {c₀ : ℝ} {U : Set N} (hU : IsOpen U) (hUg : ∀ x ∈ U, g x = c₀)
    [ConnectedSpace ↥U] :
    Function.Injective (extendBallGenToInv (n := n) hU hUg) := by
  intro h₁ h₂ heq
  apply Subtype.ext
  ext x
  have hval := congrArg (fun k : InvarianceGroup g => (k : N ≃ₜ N) x.1) heq
  rw [extendBallGenToInv_apply_of_mem hU hUg h₁ x.2,
      extendBallGenToInv_apply_of_mem hU hUg h₂ x.2] at hval
  exact hval

end OpenExtension

/-! ### Section 3: Theorem 1.2(a) and Theorem 1.1 -/

section MainTheorems

/-- **Theorem 1.2(a)**:
Under the standing manifold hypotheses on non-homeomorphic `M` and `N`, if `M ≇ ℝ` or
`N ≇ S¹`, then `Homeo(M) ≇ G^N_g` for every `g ∈ C(N, ℝ)`. -/
theorem theorem_1_2_a_proved
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (hMN : ¬ Nonempty (M ≃ₜ N))
    (hnot : ¬ Nonempty (M ≃ₜ ℝ) ∨ ¬ Nonempty (N ≃ₜ Circle)) :
    ∀ g : C(N, ℝ), ¬ Nonempty ((M ≃ₜ M) ≃* InvarianceGroup g) := by
  classical
  intro g ⟨Φ⟩
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin m)) M
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) N
  have : LocallyConnectedSpace N :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) N
  -- Step 1: Transport `ballGenSubgroup M` across `Φ` to `S ≤ InvarianceGroup g`
  let S : Subgroup (InvarianceGroup g) := (ballGenSubgroup (m := m) M).map Φ.toMonoidHom
  have hS_normal : S.Normal := by
    have hnorm := ballGenSubgroup_normal (M := M) (m := m)
    constructor
    rintro _ ⟨a, ha, rfl⟩ y
    refine ⟨Φ.symm y * a * (Φ.symm y)⁻¹, hnorm.conj_mem a ha (Φ.symm y), ?_⟩
    simp [map_mul, map_inv]
  have hS_mono : ∀ H : Subgroup (InvarianceGroup g), H.Normal → H ≠ ⊥ → S ≤ H := by
    intro H hH hHne
    let H' : Subgroup (M ≃ₜ M) := H.comap Φ.toMonoidHom
    have hH'norm : H'.Normal := by
      constructor
      intro a ha b
      change Φ (b * a * b⁻¹) ∈ H
      rw [map_mul, map_mul, map_inv]
      exact hH.conj_mem (Φ a) ha (Φ b)
    have hH'ne : H' ≠ ⊥ := by
      intro hbot
      apply hHne
      rw [eq_bot_iff]
      intro y hy
      have h1 : Φ.symm y ∈ H' := by change Φ (Φ.symm y) ∈ H; simpa using hy
      rw [hbot] at h1
      have h2 : Φ.symm y = 1 := Subgroup.mem_bot.mp h1
      exact Subgroup.mem_bot.mpr (by rw [← Φ.apply_symm_apply y, h2, map_one])
    have hle := ballGenSubgroup_monolith (M := M) (m := m) hm H' hH'norm hH'ne
    rintro _ ⟨a, ha, rfl⟩
    exact hle ha
  let Φ_S : ballGenSubgroup (m := m) M ≃* S :=
    { toFun := fun a => ⟨Φ a.1, ⟨a.1, a.2, rfl⟩⟩
      invFun := fun b => ⟨Φ.symm b.1, by
        obtain ⟨a, ha, hab⟩ := b.2
        have : Φ.symm b.1 = a := by rw [← hab]; exact Φ.symm_apply_apply a
        rwa [this]⟩
      left_inv := fun a => Subtype.ext (Φ.symm_apply_apply a.1)
      right_inv := fun b => Subtype.ext (Φ.apply_symm_apply b.1)
      map_mul' := fun a b => Subtype.ext (map_mul Φ a.1 b.1) }
  have hS_simple : IsSimpleGroup S := by
    have hsim := ballGenSubgroup_simple (M := M) (m := m) hm
    have : Nontrivial (ballGenSubgroup (m := m) M) := hsim.toNontrivial
    have hntS : Nontrivial S := Φ_S.injective.nontrivial
    refine { toNontrivial := hntS, eq_bot_or_eq_top_of_normal := fun K hK => ?_ }
    let K' : Subgroup (ballGenSubgroup (m := m) M) := K.comap Φ_S.toMonoidHom
    have : K'.Normal := by
      constructor
      intro a ha b
      change Φ_S (b * a * b⁻¹) ∈ K
      rw [map_mul, map_mul, map_inv]
      exact hK.conj_mem (Φ_S a) ha (Φ_S b)
    rcases hsim.eq_bot_or_eq_top_of_normal K' with hbot | htop
    · left
      rw [eq_bot_iff]
      intro y hy
      have h1 : Φ_S.symm y ∈ K' := by change Φ_S (Φ_S.symm y) ∈ K; simpa using hy
      rw [hbot] at h1
      have h2 : Φ_S.symm y = 1 := Subgroup.mem_bot.mp h1
      exact Subgroup.mem_bot.mpr (by rw [← Φ_S.apply_symm_apply y, h2, map_one])
    · right
      rw [eq_top_iff]
      intro y _
      have h1 : Φ_S.symm y ∈ K' := htop ▸ Subgroup.mem_top _
      change Φ_S (Φ_S.symm y) ∈ K at h1
      simpa using h1
  -- Step 2: Construct continuous path in S via AutoContinuity1D and apply damping_lemma
  let φ : Auto1D.HomeoIccSubgroup →* InvarianceGroup g :=
    Φ.toMonoidHom.comp ((ballGenSubgroup (m := m) M).subtype.comp
      ((radialEmbed (M := M) (m := m) hm).comp auto1DHomeoIccEquiv.toMonoidHom))
  have hφ_inj : Function.Injective φ :=
    Φ.injective.comp (Subtype.val_injective.comp
      ((radialEmbed_injective (M := M) (m := m) hm).comp auto1DHomeoIccEquiv.injective))
  have hφ_mem : ∀ u, φ u ∈ S := fun u =>
    ⟨(radialEmbed (M := M) (m := m) hm (auto1DHomeoIccEquiv u)).1,
     (radialEmbed (M := M) (m := m) hm (auto1DHomeoIccEquiv u)).2, rfl⟩
  have hex_path : ∃ γ : Set.Icc (0 : ℝ) 1 → InvarianceGroup g,
      @Continuous (Set.Icc (0 : ℝ) 1) (InvarianceGroup g) _
        (@instTopologicalSpaceSubtype _ _ (homeoPolishTopology N)) γ ∧
      (∀ t, γ t ∈ S) ∧ γ ⟨0, by norm_num⟩ = 1 ∧ γ ⟨1, by norm_num⟩ ≠ 1 := by
    let _ : TopologicalSpace (N ≃ₜ N) := homeoPolishTopology N
    have : IsTopologicalGroup (N ≃ₜ N) := isTopologicalGroup_homeoPolish N
    have : SeparableSpace (InvarianceGroup g) := separableSpace_invarianceGroup g
    obtain ⟨γ₀, hγ₀0, hγ₀1, hγ₀cont⟩ := Auto1D.exists_continuous_path_of_hom_homeoIcc φ
    refine ⟨fun t => φ (γ₀ t), hγ₀cont, fun t => hφ_mem (γ₀ t), ?_, ?_⟩
    · dsimp only; rw [hγ₀0, map_one]
    · intro h1
      exact hγ₀1 (hφ_inj (h1.trans (map_one φ).symm))
  obtain ⟨γ, hγ_cont, hγ_mem, hγ0, hγ1⟩ := hex_path
  obtain ⟨c₀, ⟨_, hS_sub_W⟩, _⟩ :=
    damping_lemma g S hS_mono γ hγ_cont hγ_mem hγ0 hγ1
  -- Step 3: Analyze the connected components of W := interior (g ⁻¹' {c₀})
  let W : Set N := interior (g ⁻¹' {c₀})
  have hW_open : IsOpen W := isOpen_interior
  have hWg : ∀ x ∈ W, g x = c₀ := fun x hx =>
    mem_singleton_iff.mp (interior_subset (s := g ⁻¹' {c₀}) hx)
  let S_N : Subgroup (N ≃ₜ N) := S.map (InvarianceGroup g).subtype
  have hSN_nonempty : (openSupport (S_N : Set (N ≃ₜ N))).Nonempty := by
    apply nonempty_openSupport
    refine ⟨(γ ⟨1, by norm_num⟩).1, ⟨γ ⟨1, by norm_num⟩, hγ_mem _, rfl⟩,
      fun h1 => hγ1 (Subtype.ext h1)⟩
  have hW_ne : W.Nonempty := hSN_nonempty.mono hS_sub_W
  have hInv_pres_W : ∀ k : InvarianceGroup g, (k : N ≃ₜ N) '' W = W := by
    intro k
    have hpre : (k : N ≃ₜ N) '' (g ⁻¹' {c₀}) = g ⁻¹' {c₀} := by
      ext y
      simp only [mem_image, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [k.2 x, hx]
      · intro hy
        refine ⟨(k : N ≃ₜ N).symm y, ?_, (k : N ≃ₜ N).apply_symm_apply y⟩
        have := k.2 ((k : N ≃ₜ N).symm y)
        simpa [hy] using this.symm
    change (k : N ≃ₜ N) '' interior (g ⁻¹' {c₀}) = interior (g ⁻¹' {c₀})
    rw [(k : N ≃ₜ N).image_interior, hpre]
  let Comp : Set (Set N) := {U : Set N | ∃ x ∈ W, U = connectedComponentIn W x}
  have hComp_open : ∀ U ∈ Comp, IsOpen U := by
    rintro U ⟨x, _, rfl⟩
    exact hW_open.connectedComponentIn
  have hComp_sub : ∀ U ∈ Comp, U ⊆ W := by
    rintro U ⟨x, _, rfl⟩
    exact connectedComponentIn_subset W x
  have hComp_conn : ∀ U ∈ Comp, IsConnected U := by
    rintro U ⟨x, hxW, rfl⟩
    exact ⟨⟨x, mem_connectedComponentIn hxW⟩, isPreconnected_connectedComponentIn⟩
  have hComp_disj : ∀ U ∈ Comp, ∀ V ∈ Comp, U ≠ V → Disjoint U V := by
    rintro U ⟨x, _, rfl⟩ V ⟨y, _, rfl⟩ hne
    rw [disjoint_left]
    intro z hzU hzV
    apply hne
    have h1 : connectedComponentIn W x = connectedComponentIn W z :=
      connectedComponentIn_eq hzU
    have h2 : connectedComponentIn W y = connectedComponentIn W z :=
      connectedComponentIn_eq hzV
    exact h1.trans h2.symm
  have hComp_image : ∀ (k : InvarianceGroup g), ∀ U ∈ Comp, (k : N ≃ₜ N) '' U ∈ Comp := by
    rintro k U ⟨x, hxW, rfl⟩
    have hkxW : (k : N ≃ₜ N) x ∈ W := hInv_pres_W k ▸ ⟨x, hxW, rfl⟩
    refine ⟨(k : N ≃ₜ N) x, hkxW, ?_⟩
    apply Subset.antisymm
    · refine ((hComp_conn _ ⟨x, hxW, rfl⟩).2.image _
        (k : N ≃ₜ N).continuous.continuousOn).subset_connectedComponentIn
        ⟨x, mem_connectedComponentIn hxW, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hInv_pres_W k ▸ ⟨w, connectedComponentIn_subset W x hw, rfl⟩
    · intro y hy
      have hy' : (k : N ≃ₜ N).symm y ∈ connectedComponentIn W x := by
        have hsub : (k : N ≃ₜ N).symm '' connectedComponentIn W ((k : N ≃ₜ N) x) ⊆
            connectedComponentIn W x := by
          apply (isPreconnected_connectedComponentIn.image _
            (k : N ≃ₜ N).symm.continuous.continuousOn).subset_connectedComponentIn
          · exact ⟨(k : N ≃ₜ N) x, mem_connectedComponentIn hkxW, (k : N ≃ₜ N).symm_apply_apply x⟩
          · rintro _ ⟨w, hw, rfl⟩
            have h1 := hInv_pres_W k⁻¹
            change (k : N ≃ₜ N).symm '' W = W at h1
            exact h1 ▸ ⟨w, connectedComponentIn_subset W _ hw, rfl⟩
        exact hsub ⟨y, hy, rfl⟩
      exact ⟨(k : N ≃ₜ N).symm y, hy', (k : N ≃ₜ N).apply_symm_apply y⟩
  -- For each U ∈ Comp, define the subgroup K U ≤ InvarianceGroup g
  let K : ∀ (U : Set N), U ∈ Comp → Subgroup (InvarianceGroup g) := fun U hU =>
    haveI : ConnectedSpace ↥U := isConnected_iff_connectedSpace.mp (hComp_conn U hU)
    (extendBallGenToInv (n := n) (hComp_open U hU) (fun x hx => hWg x (hComp_sub U hU hx))).range
  have hK_eq : ∀ {U V : Set N} (hU : U ∈ Comp) (hV : V ∈ Comp), U = V → K U hU = K V hV := by
    rintro U _ hU hV rfl; rfl
  have hK_fix : ∀ U (hU : U ∈ Comp), ∀ a ∈ K U hU, ∀ x ∉ U, (a : N ≃ₜ N) x = x := by
    intro U hU a ha x hx
    have : ConnectedSpace ↥U := isConnected_iff_connectedSpace.mp (hComp_conn U hU)
    obtain ⟨b, rfl⟩ := ha
    exact extendBallGenToInv_eq_self (hComp_open U hU) _ b hx
  have hK_comm : ∀ U (hU : U ∈ Comp) V (hV : V ∈ Comp), U ≠ V →
      ∀ a ∈ K U hU, ∀ b ∈ K V hV, a * b = b * a := by
    intro U hU V hV hne a ha b hb
    apply Subtype.ext
    apply commute_of_disjoint_supp
    have h1 : supp (a : N ≃ₜ N) ⊆ U := fun x hx => by by_contra h; exact hx (hK_fix U hU a ha x h)
    have h2 : supp (b : N ≃ₜ N) ⊆ V := fun x hx => by by_contra h; exact hx (hK_fix V hV b hb x h)
    exact (hComp_disj U hU V hV hne).mono h1 h2
  have hK_conj : ∀ (k : InvarianceGroup g) U (hU : U ∈ Comp) a,
      a ∈ K U hU → k * a * k⁻¹ ∈ K ((k : N ≃ₜ N) '' U) (hComp_image k U hU) := by
    intro k U hU a ha
    let V := (k : N ≃ₜ N) '' U
    have hV : V ∈ Comp := hComp_image k U hU
    have _ : ConnectedSpace ↥U := isConnected_iff_connectedSpace.mp (hComp_conn U hU)
    have _ : ConnectedSpace ↥V := isConnected_iff_connectedSpace.mp (hComp_conn V hV)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥U := openSubtypeChartedSpace (hComp_open U hU)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥V := openSubtypeChartedSpace (hComp_open V hV)
    let k_UV : ↥U ≃ₜ ↥V :=
      { toFun := fun x => ⟨(k : N ≃ₜ N) x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨(k : N ≃ₜ N).symm y.1, by
          obtain ⟨x, hx, hxy⟩ := y.2
          rw [← hxy, (k : N ≃ₜ N).symm_apply_apply]; exact hx⟩
        left_inv := fun x => Subtype.ext ((k : N ≃ₜ N).symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext ((k : N ≃ₜ N).apply_symm_apply y.1)
        continuous_toFun := ((k : N ≃ₜ N).continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := ((k : N ≃ₜ N).symm.continuous.comp continuous_subtype_val).subtype_mk
          (fun y => by
            obtain ⟨x, hx, hxy⟩ := y.2
            change (k : N ≃ₜ N).symm y.1 ∈ U
            rw [← hxy, (k : N ≃ₜ N).symm_apply_apply]; exact hx) }
    obtain ⟨⟨b, hb2⟩, rfl⟩ := ha
    have hb'_mem : k_UV.symm.trans (b.trans k_UV) ∈ ballGenSubgroup (m := n) ↥V := by
      induction hb2 using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨e, c, r, hr, hcl, hxsupp⟩ := hx
        refine Subgroup.subset_closure ⟨k_UV.symm.toOpenPartialHomeomorph.trans e, c, r, hr, ?_, ?_⟩
        · have ht : (k_UV.symm.toOpenPartialHomeomorph.trans e).target = e.target := by
            ext y; simp
          exact ht.symm ▸ hcl
        · intro y hy
          have hky : k_UV.symm y ∉ e.symm '' Metric.ball c r := fun ⟨w, hw, hweq⟩ =>
            hy ⟨w, hw, by change k_UV (e.symm w) = y; rw [hweq, k_UV.apply_symm_apply]⟩
          change k_UV (x (k_UV.symm y)) = y
          rw [hxsupp _ hky, k_UV.apply_symm_apply]
      | one =>
        have : k_UV.symm.trans ((1 : ↥U ≃ₜ ↥U).trans k_UV) = 1 := by ext y; simp
        rw [this]; exact Subgroup.one_mem _
      | mul x y _ _ ihx ihy =>
        have : k_UV.symm.trans ((x * y).trans k_UV) =
            k_UV.symm.trans (x.trans k_UV) * k_UV.symm.trans (y.trans k_UV) := by
          refine Homeomorph.ext fun z => ?_
          change k_UV (x (y (k_UV.symm z))) = k_UV (x (k_UV.symm (k_UV (y (k_UV.symm z)))))
          simp
        rw [this]; exact Subgroup.mul_mem _ ihx ihy
      | inv x _ ihx =>
        have : k_UV.symm.trans (x⁻¹.trans k_UV) = (k_UV.symm.trans (x.trans k_UV))⁻¹ := by
          ext z; rfl
        rw [this]; exact Subgroup.inv_mem _ ihx
    refine ⟨⟨k_UV.symm.trans (b.trans k_UV), hb'_mem⟩, ?_⟩
    apply Subtype.ext
    ext y
    by_cases hyV : y ∈ V
    · have hkyU : (k : N ≃ₜ N).symm y ∈ U := by
        obtain ⟨x, hx, rfl⟩ := hyV
        rwa [(k : N ≃ₜ N).symm_apply_apply]
      rw [extendBallGenToInv_apply_of_mem (hComp_open V hV) _ _ hyV]
      change (k : N ≃ₜ N) (b ⟨(k : N ≃ₜ N).symm y, hkyU⟩).1 =
        (k : N ≃ₜ N) (((extendBallGenToInv (n := n) (hComp_open U hU) _ ⟨b, hb2⟩ : InvarianceGroup g) : N ≃ₜ N)
          ((k : N ≃ₜ N).symm y))
      rw [extendBallGenToInv_apply_of_mem (hComp_open U hU) _ _ hkyU]
    · have hkyU : (k : N ≃ₜ N).symm y ∉ U := fun hmem =>
        hyV ⟨(k : N ≃ₜ N).symm y, hmem, (k : N ≃ₜ N).apply_symm_apply y⟩
      rw [extendBallGenToInv_eq_self (hComp_open V hV) _ _ hyV]
      change y = (k : N ≃ₜ N) (((extendBallGenToInv (n := n) (hComp_open U hU) _ ⟨b, hb2⟩ : InvarianceGroup g) : N ≃ₜ N)
        ((k : N ≃ₜ N).symm y))
      rw [extendBallGenToInv_eq_self (hComp_open U hU) _ _ hkyU, (k : N ≃ₜ N).apply_symm_apply]
  have hK_nontriv : ∀ U (hU : U ∈ Comp), K U hU ≠ ⊥ := by
    intro U hU hbot
    have : ConnectedSpace ↥U := isConnected_iff_connectedSpace.mp (hComp_conn U hU)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥U := openSubtypeChartedSpace (hComp_open U hU)
    have hne := ballGenSubgroup_nontrivial (M := ↥U) (m := n) hn
    obtain ⟨⟨b, hb⟩, hb1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
    have hmem : extendBallGenToInv (n := n) (hComp_open U hU)
        (fun x hx => hWg x (hComp_sub U hU hx)) ⟨b, hb⟩ ∈ K U hU :=
      ⟨⟨b, hb⟩, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hb1 (extendBallGenToInv_injective (n := n) (hComp_open U hU)
      (fun x hx => hWg x (hComp_sub U hU hx)) (hmem.trans (map_one _).symm))
  have hK_simple : ∀ U (hU : U ∈ Comp), IsSimpleGroup (K U hU) := by
    intro U hU
    have : ConnectedSpace ↥U := isConnected_iff_connectedSpace.mp (hComp_conn U hU)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥U := openSubtypeChartedSpace (hComp_open U hU)
    have hsim := ballGenSubgroup_simple (M := ↥U) (m := n) hn
    have : Nontrivial (ballGenSubgroup (m := n) ↥U) := hsim.toNontrivial
    let eKU : ballGenSubgroup (m := n) ↥U ≃* K U hU :=
      MulEquiv.ofBijective
        ((extendBallGenToInv (n := n) (hComp_open U hU)
          (fun x hx => hWg x (hComp_sub U hU hx))).rangeRestrict)
        ⟨fun a b hab => extendBallGenToInv_injective (n := n) (hComp_open U hU)
          (fun x hx => hWg x (hComp_sub U hU hx)) (congrArg Subtype.val hab),
         fun ⟨y, ⟨a, hay⟩⟩ => ⟨a, Subtype.ext hay⟩⟩
    have hntK : Nontrivial (K U hU) := eKU.injective.nontrivial
    refine { toNontrivial := hntK, eq_bot_or_eq_top_of_normal := fun J hJ => ?_ }
    let J' := J.comap eKU.toMonoidHom
    have : J'.Normal := by
      constructor
      intro a ha b
      change eKU (b * a * b⁻¹) ∈ J
      rw [map_mul, map_mul, map_inv]
      exact hJ.conj_mem (eKU a) ha (eKU b)
    rcases hsim.eq_bot_or_eq_top_of_normal J' with hbot | htop
    · left
      rw [eq_bot_iff]
      intro y hy
      have h1 : eKU.symm y ∈ J' := by change eKU (eKU.symm y) ∈ J; simpa using hy
      rw [hbot] at h1
      have h2 : eKU.symm y = 1 := Subgroup.mem_bot.mp h1
      exact Subgroup.mem_bot.mpr (by rw [← eKU.apply_symm_apply y, h2, map_one])
    · right
      rw [eq_top_iff]
      intro y _
      have h1 : eKU.symm y ∈ J' := htop ▸ Subgroup.mem_top _
      change eKU (eKU.symm y) ∈ J at h1
      simpa using h1
  let K_all : Subgroup (InvarianceGroup g) := ⨆ (U : Set N) (hU : U ∈ Comp), K U hU
  have hK_le_Kall : ∀ U (hU : U ∈ Comp), K U hU ≤ K_all := fun U hU =>
    le_iSup_of_le U (le_iSup_of_le hU le_rfl)
  have hK_all_normal : K_all.Normal := by
    constructor
    intro a ha k
    have hle : K_all ≤ K_all.comap (MulAut.conj k).toMonoidHom := by
      refine iSup_le fun U => iSup_le fun hU x hx => ?_
      change k * x * k⁻¹ ∈ K_all
      exact hK_le_Kall ((k : N ≃ₜ N) '' U) (hComp_image k U hU) (hK_conj k U hU x hx)
    exact hle ha
  have hK_all_ne : K_all ≠ ⊥ := by
    obtain ⟨w₀, hw₀⟩ := hW_ne
    have hU₀ : connectedComponentIn W w₀ ∈ Comp := ⟨w₀, hw₀, rfl⟩
    intro hbot
    apply hK_nontriv _ hU₀
    rw [eq_bot_iff]
    exact (hK_le_Kall (connectedComponentIn W w₀) hU₀).trans hbot.le
  have hS_le_Kall : S ≤ K_all := hS_mono K_all hK_all_normal hK_all_ne
  obtain ⟨y₀, hy₀_supp⟩ := hSN_nonempty
  obtain ⟨_, ⟨s₀, hs₀S, rfl⟩, hs₀y₀⟩ := hy₀_supp
  have hy₀W : y₀ ∈ W := hS_sub_W ⟨s₀.1, ⟨s₀, hs₀S, rfl⟩, hs₀y₀⟩
  let U₀ : Set N := connectedComponentIn W y₀
  have hU₀ : U₀ ∈ Comp := ⟨y₀, hy₀W, rfl⟩
  have hy₀U₀ : y₀ ∈ U₀ := mem_connectedComponentIn hy₀W
  let L : Subgroup (InvarianceGroup g) :=
    ⨆ (U : Set N) (hU : U ∈ Comp) (_ : U ≠ U₀), K U hU
  have hK_le_L : ∀ U (hU : U ∈ Comp), U ≠ U₀ → K U hU ≤ L := fun U hU hne =>
    le_iSup_of_le U (le_iSup_of_le hU (le_iSup_of_le hne le_rfl))
  have hL_fix_U₀ : ∀ a ∈ L, ∀ x ∈ U₀, (a : N ≃ₜ N) x = x := by
    let FixU₀ : Subgroup (InvarianceGroup g) :=
      { carrier := { b | ∀ z ∈ U₀, (b : N ≃ₜ N) z = z }
        mul_mem' := fun {b₁ b₂} hb₁ hb₂ z hz => by
          change (b₁ : N ≃ₜ N) ((b₂ : N ≃ₜ N) z) = z
          rw [hb₂ z hz, hb₁ z hz]
        one_mem' := fun _ _ => rfl
        inv_mem' := fun {b} hb z hz => by
          change (b : N ≃ₜ N).symm z = z
          exact (b : N ≃ₜ N).symm_apply_eq.mpr (hb z hz).symm }
    have hle : L ≤ FixU₀ :=
      iSup_le fun U => iSup_le fun hU => iSup_le fun hne b hb z hz =>
        hK_fix U hU b hb z (fun hzU => (hComp_disj U hU U₀ hU₀ hne).le_bot ⟨hzU, hz⟩)
    exact fun a ha x hx => hle ha x hx
  have hK₀_comm_L : ∀ a ∈ K U₀ hU₀, ∀ b ∈ L, a * b = b * a := by
    intro a ha b hb
    let Cent : Subgroup (InvarianceGroup g) := Subgroup.centralizer {a}
    have hle : L ≤ Cent :=
      iSup_le fun U => iSup_le fun hU => iSup_le fun hne x hx y hy => by
        rw [mem_singleton_iff.mp hy]
        exact hK_comm U₀ hU₀ U hU hne.symm a ha x hx
    exact hle hb a (mem_singleton a)
  have hKall_split : ∀ x ∈ K_all, ∃ a₁ ∈ K U₀ hU₀, ∃ a₂ ∈ L, x = a₁ * a₂ := by
    let ProdSub : Subgroup (InvarianceGroup g) :=
      { carrier := { x | ∃ a₁ ∈ K U₀ hU₀, ∃ a₂ ∈ L, x = a₁ * a₂ }
        mul_mem' := by
          rintro _ _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
          refine ⟨a₁ * b₁, Subgroup.mul_mem _ ha₁ hb₁, a₂ * b₂, Subgroup.mul_mem _ ha₂ hb₂, ?_⟩
          have hcomm := hK₀_comm_L b₁ hb₁ a₂ ha₂
          calc a₁ * a₂ * (b₁ * b₂) = a₁ * (a₂ * b₁) * b₂ := by group
            _ = a₁ * (b₁ * a₂) * b₂ := by rw [← hcomm]
            _ = a₁ * b₁ * (a₂ * b₂) := by group
        one_mem' := ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩
        inv_mem' := by
          rintro _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩
          refine ⟨a₁⁻¹, Subgroup.inv_mem _ ha₁, a₂⁻¹, Subgroup.inv_mem _ ha₂, ?_⟩
          have hcomm := hK₀_comm_L a₁⁻¹ (Subgroup.inv_mem _ ha₁) a₂⁻¹ (Subgroup.inv_mem _ ha₂)
          rw [mul_inv_rev, ← hcomm] }
    have hle : K_all ≤ ProdSub := by
      refine iSup_le fun U => iSup_le fun hU x hx => ?_
      by_cases heq : U = U₀
      · subst heq
        exact ⟨x, hx, 1, Subgroup.one_mem _, by simp⟩
      · exact ⟨1, Subgroup.one_mem _, x, hK_le_L U hU heq hx, by simp⟩
    exact fun x hx => hle hx
  obtain ⟨a₁, ha₁K, a₂, ha₂L, hs₀_eq⟩ := hKall_split s₀ (hS_le_Kall hs₀S)
  have ha₁y₀ : (a₁ : N ≃ₜ N) y₀ ≠ y₀ := by
    have h1 : (s₀ : N ≃ₜ N) y₀ = (a₁ : N ≃ₜ N) ((a₂ : N ≃ₜ N) y₀) := by
      rw [hs₀_eq]; rfl
    rw [hL_fix_U₀ a₂ ha₂L y₀ hy₀U₀] at h1
    rwa [← h1]
  obtain ⟨V₀, hV₀o, hy₀V₀, hV₀disj⟩ := disjoint_open_of_ne (a₁ : N ≃ₜ N) ha₁y₀
  have hU₀V₀ : IsOpen (U₀ ∩ V₀) := (hComp_open U₀ hU₀).inter hV₀o
  obtain ⟨b, hbK, hby₀, hbsupp⟩ : ∃ b ∈ K U₀ hU₀, (b : N ≃ₜ N) y₀ ≠ y₀ ∧
      ∀ x ∉ U₀ ∩ V₀, (b : N ≃ₜ N) x = x := by
    have : ConnectedSpace ↥U₀ := isConnected_iff_connectedSpace.mp (hComp_conn U₀ hU₀)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥U₀ := openSubtypeChartedSpace (hComp_open U₀ hU₀)
    have hopen_sub : IsOpen ((Subtype.val : ↥U₀ → N) ⁻¹' (U₀ ∩ V₀)) :=
      hU₀V₀.preimage continuous_subtype_val
    obtain ⟨e, r, hr, hy₀_src, hcl, hballsub⟩ :=
      exists_chart_ball_in_open (m := n) hopen_sub (⟨hy₀U₀, hy₀V₀⟩ : (⟨y₀, hy₀U₀⟩ : ↥U₀).1 ∈ U₀ ∩ V₀)
    let v := (r / 2) • unitVec hn
    have hv : ‖v‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr), norm_unitVec hn, mul_one]
      linarith
    obtain ⟨b₀, hb₀G, hb₀supp, hb₀y⟩ := exists_ballGen_shift (m := n) e hr hcl hv
    let b := extendBallGenToInv (n := n) (hComp_open U₀ hU₀)
      (fun x hx => hWg x (hComp_sub U₀ hU₀ hx)) ⟨b₀, hb₀G⟩
    refine ⟨b, ⟨⟨b₀, hb₀G⟩, rfl⟩, ?_, ?_⟩
    · intro hfix
      rw [extendBallGenToInv_apply_of_mem (hComp_open U₀ hU₀) _ _ hy₀U₀] at hfix
      have hfix' : b₀ ⟨y₀, hy₀U₀⟩ = ⟨y₀, hy₀U₀⟩ := Subtype.ext hfix
      rw [← e.left_inv hy₀_src, hb₀y] at hfix'
      have hmem1 : e ⟨y₀, hy₀U₀⟩ + v ∈ e.target := hcl (by
        simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hv.le)
      have hmem2 : e ⟨y₀, hy₀U₀⟩ ∈ e.target := hcl (Metric.mem_closedBall_self hr.le)
      have hveq : e ⟨y₀, hy₀U₀⟩ + v = e ⟨y₀, hy₀U₀⟩ := by
        have := congrArg e hfix'
        rwa [e.right_inv hmem1, e.right_inv hmem2] at this
      have hv0 : ‖v‖ = 0 := by
        have : v = 0 := by simpa using hveq
        rw [this, norm_zero]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr), norm_unitVec hn, mul_one] at hv0
      linarith
    · intro x hx
      by_cases hxU₀ : x ∈ U₀
      · rw [extendBallGenToInv_apply_of_mem (hComp_open U₀ hU₀) _ _ hxU₀]
        have hnotb : (⟨x, hxU₀⟩ : ↥U₀) ∉ e.symm '' Metric.ball (e ⟨y₀, hy₀U₀⟩) r := fun hm' =>
          hx (hballsub hm')
        rw [hb₀supp ⟨x, hxU₀⟩ hnotb]
      · exact hK_fix U₀ hU₀ b ⟨⟨b₀, hb₀G⟩, rfl⟩ x hxU₀
  have hcomm_in_S : s₀ * b * s₀⁻¹ * b⁻¹ ∈ S := by
    have heq' : s₀ * b * s₀⁻¹ * b⁻¹ = s₀ * (b * s₀⁻¹ * b⁻¹) := by group
    rw [heq']
    exact Subgroup.mul_mem _ hs₀S (hS_normal.conj_mem s₀⁻¹ (Subgroup.inv_mem _ hs₀S) b)
  have hcomm_eq : s₀ * b * s₀⁻¹ * b⁻¹ = a₁ * b * a₁⁻¹ * b⁻¹ := by
    rw [hs₀_eq]
    have hc := hK₀_comm_L b hbK a₂ ha₂L
    calc a₁ * a₂ * b * (a₁ * a₂)⁻¹ * b⁻¹
        = a₁ * (a₂ * b) * a₂⁻¹ * a₁⁻¹ * b⁻¹ := by group
      _ = a₁ * (b * a₂) * a₂⁻¹ * a₁⁻¹ * b⁻¹ := by rw [← hc]
      _ = a₁ * b * a₁⁻¹ * b⁻¹ := by group
  have hcomm_ne : a₁ * b * a₁⁻¹ * b⁻¹ ≠ 1 := by
    intro h1
    have hcomm : a₁ * b = b * a₁ := by
      calc a₁ * b = (a₁ * b * a₁⁻¹ * b⁻¹) * (b * a₁) := by group
        _ = b * a₁ := by rw [h1, one_mul]
    have hval : (a₁ : N ≃ₜ N) ((b : N ≃ₜ N) y₀) = (b : N ≃ₜ N) ((a₁ : N ≃ₜ N) y₀) :=
      congrArg (fun k : InvarianceGroup g => (k : N ≃ₜ N) y₀) hcomm
    have hay₀_not : (a₁ : N ≃ₜ N) y₀ ∉ U₀ ∩ V₀ := fun hmem =>
      hV₀disj.le_bot ⟨⟨y₀, hy₀V₀, rfl⟩, hmem.2⟩
    rw [hbsupp _ hay₀_not] at hval
    exact hby₀ ((a₁ : N ≃ₜ N).injective hval)
  have hK₀_le_S : K U₀ hU₀ ≤ S := by
    let J : Subgroup (K U₀ hU₀) := S.comap (K U₀ hU₀).subtype
    have : J.Normal := by
      constructor
      intro a ha c
      change (c.1 * a.1 * c.1⁻¹) ∈ S
      exact hS_normal.conj_mem a.1 ha c.1
    rcases (hK_simple U₀ hU₀).eq_bot_or_eq_top_of_normal J with hbot | htop
    · exfalso
      have hmemK : a₁ * b * a₁⁻¹ * b⁻¹ ∈ K U₀ hU₀ :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha₁K hbK)
          (Subgroup.inv_mem _ ha₁K)) (Subgroup.inv_mem _ hbK)
      have hmemJ : (⟨a₁ * b * a₁⁻¹ * b⁻¹, hmemK⟩ : K U₀ hU₀) ∈ J := by
        change a₁ * b * a₁⁻¹ * b⁻¹ ∈ S
        rwa [← hcomm_eq]
      rw [hbot, Subgroup.mem_bot] at hmemJ
      exact hcomm_ne (congrArg Subtype.val hmemJ)
    · intro x hx
      have h1 : (⟨x, hx⟩ : K U₀ hU₀) ∈ J := htop ▸ Subgroup.mem_top _
      exact h1
  have hS_eq_K₀ : S = K U₀ hU₀ := by
    let J : Subgroup S := (K U₀ hU₀).comap S.subtype
    have : J.Normal := by
      constructor
      intro a ha c
      change c.1 * a.1 * c.1⁻¹ ∈ K U₀ hU₀
      obtain ⟨c₁, hc₁, c₂, hc₂, hc_eq⟩ := hKall_split c.1 (hS_le_Kall c.2)
      rw [hc_eq]
      have hcomm := hK₀_comm_L a.1 ha c₂ hc₂
      have heq : c₁ * c₂ * a.1 * (c₁ * c₂)⁻¹ = c₁ * a.1 * c₁⁻¹ := by
        calc c₁ * c₂ * a.1 * (c₁ * c₂)⁻¹
            = c₁ * (c₂ * a.1) * c₂⁻¹ * c₁⁻¹ := by group
          _ = c₁ * (a.1 * c₂) * c₂⁻¹ * c₁⁻¹ := by rw [← hcomm]
          _ = c₁ * a.1 * c₁⁻¹ := by group
      rw [heq]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hc₁ ha) (Subgroup.inv_mem _ hc₁)
    rcases hS_simple.eq_bot_or_eq_top_of_normal J with hbot | htop
    · exfalso
      have hmemK : a₁ * b * a₁⁻¹ * b⁻¹ ∈ K U₀ hU₀ :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha₁K hbK)
          (Subgroup.inv_mem _ ha₁K)) (Subgroup.inv_mem _ hbK)
      have hmemJ : (⟨a₁ * b * a₁⁻¹ * b⁻¹, hK₀_le_S hmemK⟩ : S) ∈ J := hmemK
      rw [hbot, Subgroup.mem_bot] at hmemJ
      exact hcomm_ne (congrArg Subtype.val hmemJ)
    · apply le_antisymm
      · intro x hx
        have h1 : (⟨x, hx⟩ : S) ∈ J := htop ▸ Subgroup.mem_top _
        exact h1
      · exact hK₀_le_S
  have hInv_pres_U₀ : ∀ k : InvarianceGroup g, (k : N ≃ₜ N) '' U₀ = U₀ := by
    intro k
    have hV : (k : N ≃ₜ N) '' U₀ ∈ Comp := hComp_image k U₀ hU₀
    by_contra hne
    have hsub : K ((k : N ≃ₜ N) '' U₀) hV ≤ S := by
      intro x hx
      have h1 : k⁻¹ * x * (k⁻¹)⁻¹ ∈ K ((k⁻¹ : InvarianceGroup g) '' ((k : N ≃ₜ N) '' U₀))
          (hComp_image k⁻¹ _ hV) := hK_conj k⁻¹ _ hV x hx
      have himg : ((k⁻¹ : InvarianceGroup g) : N ≃ₜ N) '' ((k : N ≃ₜ N) '' U₀) = U₀ := by
        ext z; simp only [mem_image]
        exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw,
               fun hz => ⟨(k : N ≃ₜ N) z, ⟨z, hz, rfl⟩, by simp⟩⟩
      have h2 : k⁻¹ * x * (k⁻¹)⁻¹ ∈ K U₀ hU₀ :=
        (hK_eq (hComp_image k⁻¹ _ hV) hU₀ himg) ▸ h1
      have h3 : k * (k⁻¹ * x * (k⁻¹)⁻¹) * k⁻¹ ∈ S :=
        hS_normal.conj_mem _ (hK₀_le_S h2) k
      have heq : k * (k⁻¹ * x * (k⁻¹)⁻¹) * k⁻¹ = x := by group
      rwa [heq] at h3
    obtain ⟨⟨x, hxK⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (hK_nontriv _ hV)
    have hxK₀ : x ∈ K U₀ hU₀ := hS_eq_K₀ ▸ hsub hxK
    apply hx1
    apply Subtype.ext; apply Subtype.ext; ext z
    by_cases hzU₀ : z ∈ U₀
    · exact hK_fix _ hV x hxK z (fun hzV => (hComp_disj _ hV U₀ hU₀ hne).le_bot ⟨hzV, hzU₀⟩)
    · exact hK_fix U₀ hU₀ x hxK₀ z hzU₀
  have hW_eq_U₀ : W = U₀ := by
    apply Subset.antisymm _ (hComp_sub U₀ hU₀)
    intro y hyW
    by_contra hyU₀
    let U₁ := connectedComponentIn W y
    have hU₁ : U₁ ∈ Comp := ⟨y, hyW, rfl⟩
    have hU₁_ne : U₁ ≠ U₀ := fun heq => hyU₀ (heq ▸ mem_connectedComponentIn hyW)
    have hL_normal : L.Normal := by
      constructor
      intro x hx k
      have hle : L ≤ L.comap (MulAut.conj k).toMonoidHom := by
        refine iSup_le fun U => iSup_le fun hU => iSup_le fun hne a ha => ?_
        have hkne : (k : N ≃ₜ N) '' U ≠ U₀ := fun heq => hne (by
          have h1 : (k : N ≃ₜ N) '' U = (k : N ≃ₜ N) '' U₀ := heq.trans (hInv_pres_U₀ k).symm
          exact (k : N ≃ₜ N).injective.image_injective h1)
        exact hK_le_L ((k : N ≃ₜ N) '' U) (hComp_image k U hU) hkne (hK_conj k U hU a ha)
      exact hle hx
    have hL_ne : L ≠ ⊥ := by
      intro hbot
      apply hK_nontriv U₁ hU₁
      rw [eq_bot_iff]
      exact (hK_le_L U₁ hU₁ hU₁_ne).trans hbot.le
    have hS_le_L : S ≤ L := hS_mono L hL_normal hL_ne
    exact hs₀y₀ (hL_fix_U₀ s₀ (hS_le_L hs₀S) y₀ hy₀U₀)
  -- Step 4: Rubin reconstruction on ballGenSubgroup M ≃* ballGenSubgroup ↥W
  have hW_conn : IsConnected W := hW_eq_U₀ ▸ hComp_conn U₀ hU₀
  have hW_cs : ConnectedSpace ↥W := isConnected_iff_connectedSpace.mp hW_conn
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥W := openSubtypeChartedSpace hW_open
  have : LocallyCompactSpace ↥W := hW_open.locallyCompactSpace
  have hW_comp_mem : W ∈ Comp := hW_eq_U₀ ▸ hU₀
  have hS_eq_KW : S = (extendBallGenToInv (n := n) hW_open hWg).range := by
    rw [hS_eq_K₀, ← hK_eq hW_comp_mem hU₀ hW_eq_U₀]
  let eKW_hom : ballGenSubgroup (m := n) ↥W →* S :=
    { toFun := fun b => ⟨extendBallGenToInv (n := n) hW_open hWg b,
        hS_eq_KW ▸ ⟨b, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b) }
  let eKW : ballGenSubgroup (m := n) ↥W ≃* S :=
    MulEquiv.ofBijective eKW_hom
      ⟨fun a b hab => extendBallGenToInv_injective (n := n) hW_open hWg (congrArg Subtype.val hab),
       fun ⟨y, hy⟩ => by
         rw [hS_eq_KW] at hy
         obtain ⟨b, rfl⟩ := hy
         exact ⟨b, rfl⟩⟩
  let Φ_ball : ballGenSubgroup (m := m) M ≃* ballGenSubgroup (m := n) ↥W :=
    Φ_S.trans eKW.symm
  obtain ⟨ψ, hψ_equiv⟩ := rubin_reconstruction
    (manifold_no_isolated_points (M := M) hm)
    (manifold_no_isolated_points (M := ↥W) hn)
    (ballGenSubgroup_isLocallyDense (M := M) (m := m) hm)
    (ballGenSubgroup_isLocallyDense (M := ↥W) (m := n) hn)
    Φ_ball
  have hψ_ball : ∀ (b : ballGenSubgroup (m := m) M) (x : M),
      ((Φ b.1 : InvarianceGroup g) : N ≃ₜ N) (ψ x).1 = (ψ (b.1 x)).1 := by
    intro b x
    have h1 := hψ_equiv b x
    have h2 : eKW (Φ_ball b) = Φ_S b := eKW.apply_symm_apply (Φ_S b)
    have h3 : (Φ b.1 : N ≃ₜ N) = extendBallGenToInv (n := n) hW_open hWg (Φ_ball b) :=
      (congrArg (fun k : S => (k.1 : N ≃ₜ N)) h2).symm
    rw [h3, extendBallGenToInv_apply_of_mem hW_open hWg (Φ_ball b) (ψ x).2]
    exact congrArg Subtype.val h1
  have hψ_all : ∀ (h : M ≃ₜ M) (x : M),
      ((Φ h : InvarianceGroup g) : N ≃ₜ N) (ψ x).1 = (ψ (h x)).1 := by
    intro h
    let hW : ↥W ≃ₜ ↥W :=
      { toFun := fun w => ⟨(Φ h : N ≃ₜ N) w.1, (hInv_pres_W (Φ h)).subset ⟨w.1, w.2, rfl⟩⟩
        invFun := fun w => ⟨(Φ h : N ≃ₜ N).symm w.1, by
          have h1 := hInv_pres_W (Φ h)⁻¹
          change (Φ h : N ≃ₜ N).symm '' W = W at h1
          exact h1.subset ⟨w.1, w.2, rfl⟩⟩
        left_inv := fun w => Subtype.ext ((Φ h : N ≃ₜ N).symm_apply_apply w.1)
        right_inv := fun w => Subtype.ext ((Φ h : N ≃ₜ N).apply_symm_apply w.1)
        continuous_toFun := ((Φ h : N ≃ₜ N).continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := ((Φ h : N ≃ₜ N).symm.continuous.comp continuous_subtype_val).subtype_mk
          (fun w => by
            have h1 := hInv_pres_W (Φ h)⁻¹
            change (Φ h : N ≃ₜ N).symm '' W = W at h1
            exact h1.subset ⟨w.1, w.2, rfl⟩) }
    let α : ↥W ≃ₜ ↥W := (ψ.symm.trans (h.trans ψ))⁻¹ * hW
    have hα_comm : ∀ b : ballGenSubgroup (m := n) ↥W, α * b.1 = b.1 * α := by
      intro b
      let a : ballGenSubgroup (m := m) M := Φ_ball.symm b
      have ha_conj : h * a.1 * h⁻¹ ∈ ballGenSubgroup (m := m) M :=
        (ballGenSubgroup_normal (M := M) (m := m)).conj_mem a.1 a.2 h
      have hconj_eq : hW * b.1 * hW⁻¹ =
          (ψ.symm.trans (h.trans ψ)) * b.1 * (ψ.symm.trans (h.trans ψ))⁻¹ := by
        ext w
        have hLHS : ((hW * b.1 * hW⁻¹) w).1 =
            ((Φ (h * a.1 * h⁻¹) : InvarianceGroup g) : N ≃ₜ N) w.1 := by
          have hba : Φ_ball a = b := Φ_ball.apply_symm_apply b
          have h1 : ∀ z : ↥W, (b.1 z).1 = ((Φ a.1 : InvarianceGroup g) : N ≃ₜ N) z.1 := fun z => by
            have := hψ_ball a (ψ.symm z)
            rw [ψ.apply_symm_apply] at this
            have h2 := hψ_equiv a (ψ.symm z)
            rw [hba, ψ.apply_symm_apply] at h2
            rw [this, ← h2]
          change (Φ h : N ≃ₜ N) (b.1 ⟨(Φ h : N ≃ₜ N).symm w.1, _⟩).1 = _
          rw [h1]
          simp [map_mul, map_inv, Homeomorph.mul_apply]
        have hRHS : (((ψ.symm.trans (h.trans ψ)) * b.1 * (ψ.symm.trans (h.trans ψ))⁻¹) w).1 =
            ((Φ (h * a.1 * h⁻¹) : InvarianceGroup g) : N ≃ₜ N) w.1 := by
          have hba : Φ_ball a = b := Φ_ball.apply_symm_apply b
          have h1 := hψ_ball ⟨h * a.1 * h⁻¹, ha_conj⟩ (ψ.symm w)
          rw [ψ.apply_symm_apply] at h1
          rw [h1]
          have h2 := hψ_equiv a (h.symm (ψ.symm w))
          rw [hba] at h2
          change (ψ (h (ψ.symm (b.1 (ψ (h.symm (ψ.symm w))))))).1 =
            (ψ (h (a.1 (h.symm (ψ.symm w))))).1
          rw [h2, ψ.symm_apply_apply]
        exact hLHS.trans hRHS.symm
      calc α * b.1 = (ψ.symm.trans (h.trans ψ))⁻¹ * (hW * b.1 * hW⁻¹) * hW := by
            dsimp only [α]; group
        _ = (ψ.symm.trans (h.trans ψ))⁻¹ *
            ((ψ.symm.trans (h.trans ψ)) * b.1 * (ψ.symm.trans (h.trans ψ))⁻¹) * hW := by rw [hconj_eq]
        _ = b.1 * α := by dsimp only [α]; group
    have hα_one : α = 1 := by
      refine Homeomorph.ext fun w => ?_
      by_contra hne
      obtain ⟨V, hVo, hwV, hVdisj⟩ := disjoint_open_of_ne α hne
      obtain ⟨e, r, hr, hw_src, hcl, hballV⟩ := exists_chart_ball_in_open (m := n) hVo hwV
      let v := (r / 2) • unitVec hn
      have hv : ‖v‖ < r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr), norm_unitVec hn, mul_one]
        linarith
      obtain ⟨b, hbG, hbsupp, hbw⟩ := exists_ballGen_shift (m := n) e hr hcl hv
      have hcomm := congrArg (fun k : ↥W ≃ₜ ↥W => k w) (hα_comm ⟨b, hbG⟩)
      have hαw_notV : α w ∉ V := fun hm' => hVdisj.le_bot ⟨⟨w, hwV, rfl⟩, hm'⟩
      have hbαw : b (α w) = α w := hbsupp _ (fun hm' => hαw_notV (hballV hm'))
      change α (b w) = b (α w) at hcomm
      rw [hbαw] at hcomm
      have hbw_eq : b w = w := α.injective hcomm
      rw [← e.left_inv hw_src, hbw] at hbw_eq
      have hmem1 : e w + v ∈ e.target := hcl (by
        simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hv.le)
      have hmem2 : e w ∈ e.target := hcl (Metric.mem_closedBall_self hr.le)
      have hveq : e w + v = e w := by
        have := congrArg e hbw_eq
        rwa [e.right_inv hmem1, e.right_inv hmem2] at this
      have hv0 : ‖v‖ = 0 := by
        have : v = 0 := by simpa using hveq
        rw [this, norm_zero]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr), norm_unitVec hn, mul_one] at hv0
      linarith
    intro x
    have hEq : hW = ψ.symm.trans (h.trans ψ) := by
      have : (ψ.symm.trans (h.trans ψ))⁻¹ * hW = 1 := hα_one
      exact (inv_mul_eq_one.mp this).symm
    have hx := congrArg (fun k : ↥W ≃ₜ ↥W => (k (ψ x)).1) hEq
    simpa [hW] using hx
  have hW_ext_prop : ∀ f : ↥W ≃ₜ ↥W, ∃ H : N ≃ₜ N, ∀ w : ↥W, H w.1 = (f w).1 := by
    intro f
    let h : M ≃ₜ M := ψ.trans (f.trans ψ.symm)
    refine ⟨(Φ h : N ≃ₜ N), fun w => ?_⟩
    have := hψ_all h (ψ.symm w)
    rw [ψ.apply_symm_apply] at this
    simpa [h] using this
  -- Step 5: Dimension equality `m = n`, `W ≠ Set.univ`, and `(closure W)ᶜ.Nonempty`
  have hmn : m = n := open_embedding_dim_eq hW_open hW_ne ψ
  have hW_ne_univ : W ≠ Set.univ := by
    intro huniv
    apply hMN
    exact ⟨ψ.trans ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ N))⟩
  have hW_ext : (closure W)ᶜ.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    have hclosed : IsClosed (g ⁻¹' {c₀}) := isClosed_singleton.preimage g.continuous
    have hsub : Set.univ ⊆ g ⁻¹' {c₀} := hemp ▸ closure_minimal interior_subset hclosed
    have hguniv : g ⁻¹' {c₀} = Set.univ := univ_subset_iff.mp hsub
    exact hW_ne_univ (by simp [W, hguniv])
  -- Step 6: Exhaustive 3-case split
  by_cases hM_comp : CompactSpace M
  · have : CompactSpace ↥W := Homeomorph.compactSpace ψ
    have hW_closed : IsClosed W := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
    exact hW_ne_univ (IsClopen.eq_univ ⟨hW_closed, hW_open⟩ hW_ne)
  · have hW_not_comp : ¬ IsCompact W := fun hcomp => by
      have : CompactSpace ↥W := isCompact_iff_compactSpace.mp hcomp
      exact hM_comp (Homeomorph.compactSpace ψ.symm)
    have : NoncompactSpace ↥W :=
      ⟨fun h => hW_not_comp (isCompact_iff_compactSpace.mpr ⟨h⟩)⟩
    by_cases hn2 : 2 ≤ n
    · let K_exh : CompactExhaustion ↥W := countableCompactExhaustion
      obtain ⟨e, hnt⟩ := exists_nontrivial_end_impression hn2 hW_open hW_conn hW_not_comp hW_ext K_exh
      obtain ⟨f, hnoext⟩ := non_extension_of_nontrivial_impression (n := n) hW_open K_exh e hnt
      exact hnoext (hW_ext_prop f)
    · have hn1 : n = 1 := by omega
      have hm1 : m = 1 := hmn.trans hn1
      subst hm1; subst hn1
      have hM_real : Nonempty (M ≃ₜ ℝ) := by
        rcases one_manifold_classification (M := M) with hR | hC
        · exact hR
        · obtain ⟨eC⟩ := hC
          exact absurd (Homeomorph.compactSpace eC.symm) hM_comp
      have hN_circle : Nonempty (N ≃ₜ Circle) := by
        rcases one_manifold_classification (M := N) with hNR | hC
        · obtain ⟨eNR⟩ := hNR
          obtain ⟨eMR⟩ := hM_real
          exact absurd ⟨eMR.trans eNR.symm⟩ hMN
        · exact hC
      rcases hnot with hnotM | hnotN
      · exact hnotM hM_real
      · exact hnotN hN_circle

/-- **Theorem 1.1** (Resolution of Scottish Book Problem 166):
Let `M` and `N` be non-homeomorphic connected, second-countable, Hausdorff topological
manifolds without boundary of dimensions `m, n ≥ 1`. Then there exists `f₀ ∈ C(M, ℝ)`
such that `G^M_{f₀} ≇ G^N_g` as abstract groups for every `g ∈ C(N, ℝ)`. -/
theorem theorem_1_1_proved
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (hMN : ¬ Nonempty (M ≃ₜ N)) :
    ∃ f₀ : C(M, ℝ), ∀ g : C(N, ℝ),
      ¬ Nonempty (InvarianceGroup f₀ ≃* InvarianceGroup g) := by
  by_cases h : Nonempty (M ≃ₜ ℝ) ∧ Nonempty (N ≃ₜ Circle)
  · rcases h with ⟨⟨eM⟩, ⟨eN⟩⟩
    refine ⟨realSin.comp ⟨eM, eM.continuous⟩, fun g ⟨Φ⟩ => ?_⟩
    obtain ⟨_, ⟨eSin⟩, hNoDihed⟩ := theorem_1_2_b_proved
    let g_C : C(Circle, ℝ) := g.comp ⟨eN.symm, eN.symm.continuous⟩
    have h1 : InvarianceGroup g_C ≃* InvarianceGroup g := invarianceGroupCongr eN.symm g
    have h2 : InvarianceGroup (realSin.comp ⟨eM, eM.continuous⟩) ≃* InvarianceGroup realSin :=
      invarianceGroupCongr eM realSin
    exact hNoDihed g_C ⟨h1.trans (Φ.symm.trans (h2.trans eSin))⟩
  · have hnot : ¬ Nonempty (M ≃ₜ ℝ) ∨ ¬ Nonempty (N ≃ₜ Circle) := not_and_or.mp h
    refine ⟨ContinuousMap.const M (0 : ℝ), fun g ⟨Φ⟩ => ?_⟩
    have htop : InvarianceGroup (ContinuousMap.const M (0 : ℝ)) = ⊤ := by
      ext k; simp [InvarianceGroup]
    let eTop : (M ≃ₜ M) ≃* InvarianceGroup (ContinuousMap.const M (0 : ℝ)) :=
      Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr htop.symm)
    exact theorem_1_2_a_proved hm hn hMN hnot g ⟨eTop.trans Φ⟩

end MainTheorems

end ScottishBook166
