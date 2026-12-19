import ChallengeDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sharpness Propositions (Proposition 1.3(a), (b), (c))

Complete proofs of the three sharpness propositions from
*Invariance Groups of Continuous Functions on Manifolds*:
- `proposition_1_3_a_proved`: necessity of connectedness (`ℝ` vs `ℝ ⊕ ℝ`).
- `proposition_1_3_b_proved`: necessity of positive dimension (`PUnit` vs `ℝ`).
- `proposition_1_3_c_proved`: necessity of empty boundary (`[0, 1]` vs `ℝ`).
-/

namespace ScottishBook166

/-! ### Helper: `τ(y) = 1/2 + arctan(y) / π` mapping `ℝ` strictly monotonically onto `(0, 1)` -/

private noncomputable def arctanUnit (y : ℝ) : ℝ :=
  1 / 2 + Real.arctan y / Real.pi

private lemma arctanUnit_pos (y : ℝ) : 0 < arctanUnit y := by
  unfold arctanUnit
  have hpi : 0 < Real.pi := Real.pi_pos
  have h := Real.neg_pi_div_two_lt_arctan y
  have h1 : -(1 / 2 : ℝ) < Real.arctan y / Real.pi := by
    rw [lt_div_iff₀ hpi]
    linarith
  linarith

private lemma arctanUnit_lt_one (y : ℝ) : arctanUnit y < 1 := by
  unfold arctanUnit
  have hpi : 0 < Real.pi := Real.pi_pos
  have h := Real.arctan_lt_pi_div_two y
  have h1 : Real.arctan y / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ hpi]
    linarith
  linarith

private lemma arctanUnit_continuous : Continuous arctanUnit := by
  unfold arctanUnit
  fun_prop

private lemma arctanUnit_injective : Function.Injective arctanUnit := by
  intro y₁ y₂ h
  unfold arctanUnit at h
  have h1 : Real.arctan y₁ / Real.pi = Real.arctan y₂ / Real.pi := by linarith
  have h2 : Real.arctan y₁ = Real.arctan y₂ := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    exact (div_left_inj' hpi).mp h1
  exact Real.arctan_strictMono.injective h2

/-! ### Proposition 1.3(a): Necessity of connectedness -/

private lemma real_not_homeomorph_real_sum_real : ¬ Nonempty (ℝ ≃ₜ (ℝ ⊕ ℝ)) := by
  rintro ⟨e⟩
  have : ConnectedSpace (ℝ ⊕ ℝ) := e.surjective.connectedSpace e.continuous
  let s : Set (ℝ ⊕ ℝ) := Set.range Sum.inl
  have hs_open : IsOpen s := by
    rw [isOpen_sum_iff]
    refine ⟨?_, ?_⟩
    · have : Sum.inl ⁻¹' s = Set.univ := by
        ext x; simp [s]
      rw [this]; exact isOpen_univ
    · have : Sum.inr ⁻¹' s = ∅ := by
        ext x; simp [s]
      rw [this]; exact isOpen_empty
  have hs_closed : IsClosed s := by
    rw [isClosed_sum_iff]
    refine ⟨?_, ?_⟩
    · have : Sum.inl ⁻¹' s = Set.univ := by
        ext x; simp [s]
      rw [this]; exact isClosed_univ
    · have : Sum.inr ⁻¹' s = ∅ := by
        ext x; simp [s]
      rw [this]; exact isClosed_empty
  have hs_univ : s = Set.univ :=
    IsClopen.eq_univ ⟨hs_closed, hs_open⟩ ⟨Sum.inl 0, ⟨0, rfl⟩⟩
  have hmem : Sum.inr (0 : ℝ) ∈ s := hs_univ ▸ Set.mem_univ _
  rcases hmem with ⟨x, hx⟩
  exact Sum.inl_ne_inr hx

/-- **Proposition 1.3(a)** (Necessity of connectedness):
For `M = ℝ` and `N = ℝ ⊔ ℝ`, we have `M ≇ N`, yet for every `f₀ ∈ C(ℝ, ℝ)` there exists
`g ∈ C(ℝ ⊔ ℝ, ℝ)` with `G^N_g ≅ G^M_{f₀}`. -/
theorem proposition_1_3_a_proved :
    ¬ Nonempty (ℝ ≃ₜ (ℝ ⊕ ℝ)) ∧
    ∀ f₀ : C(ℝ, ℝ), ∃ g : C(ℝ ⊕ ℝ, ℝ),
      Nonempty (InvarianceGroup g ≃* InvarianceGroup f₀) := by
  refine ⟨real_not_homeomorph_real_sum_real, fun f₀ => ?_⟩
  let g : C(ℝ ⊕ ℝ, ℝ) :=
    ⟨Sum.elim (fun x => arctanUnit (f₀ x)) (fun t => 2 + arctanUnit t),
      Continuous.sumElim (arctanUnit_continuous.comp f₀.continuous)
        (continuous_const.add arctanUnit_continuous)⟩
  have h_inl : ∀ h : InvarianceGroup g, ∀ x : ℝ, ∃ x' : ℝ, h.1 (Sum.inl x) = Sum.inl x' := by
    intro h x
    cases hx : h.1 (Sum.inl x) with
    | inl x' => exact ⟨x', rfl⟩
    | inr t =>
      have hinv := h.2 (Sum.inl x)
      rw [hx] at hinv
      have hlt : arctanUnit (f₀ x) < 1 := arctanUnit_lt_one (f₀ x)
      have hgt : 0 < arctanUnit t := arctanUnit_pos t
      change 2 + arctanUnit t = arctanUnit (f₀ x) at hinv
      linarith
  have h_inr : ∀ h : InvarianceGroup g, ∀ t : ℝ, h.1 (Sum.inr t) = Sum.inr t := by
    intro h t
    cases ht : h.1 (Sum.inr t) with
    | inl x =>
      have hinv := h.2 (Sum.inr t)
      rw [ht] at hinv
      have hlt : arctanUnit (f₀ x) < 1 := arctanUnit_lt_one (f₀ x)
      have hgt : 0 < arctanUnit t := arctanUnit_pos t
      change arctanUnit (f₀ x) = 2 + arctanUnit t at hinv
      linarith
    | inr t' =>
      have hinv := h.2 (Sum.inr t)
      rw [ht] at hinv
      change 2 + arctanUnit t' = 2 + arctanUnit t at hinv
      have heq : arctanUnit t' = arctanUnit t := by linarith
      rw [arctanUnit_injective heq]
  let extract : (ℝ ⊕ ℝ) → ℝ := Sum.elim id (fun _ => 0)
  have hextract_cont : Continuous extract := Continuous.sumElim continuous_id continuous_const
  have h_inl_eq : ∀ h : InvarianceGroup g, ∀ x : ℝ,
      h.1 (Sum.inl x) = Sum.inl (extract (h.1 (Sum.inl x))) := by
    intro h x
    rcases h_inl h x with ⟨x', hx'⟩
    simp [extract, hx']
  let toFun : InvarianceGroup g → InvarianceGroup f₀ := fun h =>
    ⟨{ toFun := fun x => extract (h.1 (Sum.inl x))
       invFun := fun x => extract (h.1.symm (Sum.inl x))
       left_inv := fun x => by
         dsimp only
         have hx := h_inl_eq h x
         rw [← hx, Homeomorph.symm_apply_apply]
         rfl
       right_inv := fun x => by
         dsimp only
         have hx := h_inl_eq h⁻¹ x
         change h.1.symm (Sum.inl x) = Sum.inl (extract (h.1.symm (Sum.inl x))) at hx
         rw [← hx, Homeomorph.apply_symm_apply]
         rfl
       continuous_toFun := hextract_cont.comp (h.1.continuous.comp continuous_inl)
       continuous_invFun := hextract_cont.comp (h.1.continuous_invFun.comp continuous_inl) },
     fun x => by
       have hinv := h.2 (Sum.inl x)
       have hx := h_inl_eq h x
       rw [hx] at hinv
       exact arctanUnit_injective hinv⟩
  let invFun : InvarianceGroup f₀ → InvarianceGroup g := fun k =>
    ⟨Homeomorph.sumCongr k.1 (Homeomorph.refl ℝ), fun z => by
      cases z with
      | inl x =>
        change arctanUnit (f₀ (k.1 x)) = arctanUnit (f₀ x)
        rw [k.2 x]
      | inr t => rfl⟩
  refine ⟨g, ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun h => by
      apply Subtype.ext
      apply Homeomorph.ext
      intro z
      cases z with
      | inl x =>
        change Sum.inl (extract (h.1 (Sum.inl x))) = h.1 (Sum.inl x)
        exact (h_inl_eq h x).symm
      | inr t =>
        change Sum.inr t = h.1 (Sum.inr t)
        exact (h_inr h t).symm
    right_inv := fun k => by
      apply Subtype.ext
      apply Homeomorph.ext
      intro x
      rfl
    map_mul' := fun h₁ h₂ => by
      apply Subtype.ext
      apply Homeomorph.ext
      intro x
      change extract (h₁.1 (h₂.1 (Sum.inl x))) = extract (h₁.1 (Sum.inl (extract (h₂.1 (Sum.inl x)))))
      rw [← h_inl_eq h₂ x]
  }⟩⟩

/-! ### Proposition 1.3(b): Necessity of positive dimension -/

/-- **Proposition 1.3(b)** (Necessity of positive dimension):
For `M = {*}` and `N = ℝ`, every `f₀ ∈ C(M, ℝ)` has trivial invariance group, which
equals `G^ℝ_g` for `g(x) = x` (and hence `G^ℝ_g ≅ G^M_{f₀}`). -/
theorem proposition_1_3_b_proved :
    (∀ f₀ : C(PUnit.{1}, ℝ), InvarianceGroup f₀ = ⊥) ∧
    InvarianceGroup (ContinuousMap.id ℝ) = ⊥ ∧
    ∀ f₀ : C(PUnit.{1}, ℝ),
      Nonempty (InvarianceGroup (ContinuousMap.id ℝ) ≃* InvarianceGroup f₀) := by
  have h1 : ∀ f₀ : C(PUnit.{1}, ℝ), InvarianceGroup f₀ = ⊥ := by
    intro f₀
    rw [eq_bot_iff]
    intro h _
    rw [Subgroup.mem_bot]
    apply Homeomorph.ext
    intro x
    exact Subsingleton.elim _ _
  have h2 : InvarianceGroup (ContinuousMap.id ℝ) = ⊥ := by
    rw [eq_bot_iff]
    intro h hh
    rw [Subgroup.mem_bot]
    apply Homeomorph.ext
    intro x
    exact hh x
  refine ⟨h1, h2, fun f₀ => ⟨{
    toFun := fun _ => 1
    invFun := fun _ => 1
    left_inv := fun x => by
      apply Subtype.ext
      have hx : x.1 ∈ (⊥ : Subgroup (ℝ ≃ₜ ℝ)) := h2 ▸ x.2
      exact (Subgroup.mem_bot.mp hx).symm
    right_inv := fun x => by
      apply Subtype.ext
      have hx : x.1 ∈ (⊥ : Subgroup (PUnit.{1} ≃ₜ PUnit.{1})) := h1 f₀ ▸ x.2
      exact (Subgroup.mem_bot.mp hx).symm
    map_mul' := fun _ _ => (mul_one 1).symm
  }⟩⟩

/-! ### Proposition 1.3(c): Necessity of empty boundary -/

/-- Conjugation by a homeomorphism `e : X ≃ₜ Y` induces a group isomorphism
`InvarianceGroup f ≃* InvarianceGroup (f.comp ⟨e, e.continuous⟩)`. -/
private def invarianceGroupCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (f : C(Y, ℝ)) :
    InvarianceGroup f ≃* InvarianceGroup (f.comp ⟨e, e.continuous⟩) where
  toFun h :=
    ⟨e.trans (h.1.trans e.symm), fun x => by
      change f (e (e.symm (h.1 (e x)))) = f (e x)
      rw [Homeomorph.apply_symm_apply, h.2 (e x)]⟩
  invFun k :=
    ⟨e.symm.trans (k.1.trans e), fun y => by
      have hk := k.2 (e.symm y)
      change f (e (k.1 (e.symm y))) = f (e (e.symm y)) at hk
      simpa using hk⟩
  left_inv h := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro y
    simp
  right_inv k := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    simp
  map_mul' h₁ h₂ := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    simp

/-- Explicit homeomorphism `(0, 1) ≃ₜ ℝ` via `x ↦ tan(π (x - 1/2))` and `y ↦ 1/2 + arctan(y)/π`. -/
private noncomputable def homeomorphIooReal : Set.Ioo (0 : ℝ) 1 ≃ₜ ℝ where
  toFun x := Real.tan (Real.pi * ((x : ℝ) - 1 / 2))
  invFun y := ⟨arctanUnit y, arctanUnit_pos y, arctanUnit_lt_one y⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    unfold arctanUnit
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlt1 : -(Real.pi / 2) < Real.pi * ((x : ℝ) - 1 / 2) := by
      have hx : 0 < (x : ℝ) := x.2.1
      nlinarith
    have hlt2 : Real.pi * ((x : ℝ) - 1 / 2) < Real.pi / 2 := by
      have hx : (x : ℝ) < 1 := x.2.2
      nlinarith
    rw [Real.arctan_tan hlt1 hlt2]
    field_simp [hpi.ne']
    ring
  right_inv y := by
    dsimp only
    unfold arctanUnit
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have harg : Real.pi * (1 / 2 + Real.arctan y / Real.pi - 1 / 2) = Real.arctan y := by
      field_simp [hpi]
      ring
    rw [harg, Real.tan_arctan]
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlt1 : -(Real.pi / 2) < Real.pi * ((x : ℝ) - 1 / 2) := by
      have hx : 0 < (x : ℝ) := x.2.1
      nlinarith
    have hlt2 : Real.pi * ((x : ℝ) - 1 / 2) < Real.pi / 2 := by
      have hx : (x : ℝ) < 1 := x.2.2
      nlinarith
    have hcos : Real.cos (Real.pi * ((x : ℝ) - 1 / 2)) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨hlt1, hlt2⟩).ne'
    have hlin : Continuous (fun z : Set.Ioo (0 : ℝ) 1 => Real.pi * ((z : ℝ) - 1 / 2)) := by
      fun_prop
    have htan_eq : (fun z : Set.Ioo (0 : ℝ) 1 => Real.tan (Real.pi * ((z : ℝ) - 1 / 2))) =
        fun (z : Set.Ioo (0 : ℝ) 1) =>
          Real.sin (Real.pi * ((z : ℝ) - 1 / 2)) / Real.cos (Real.pi * ((z : ℝ) - 1 / 2)) := by
      funext z
      exact Real.tan_eq_sin_div_cos _
    rw [htan_eq]
    exact (Real.continuous_sin.comp hlin).continuousAt.div
      (Real.continuous_cos.comp hlin).continuousAt hcos
  continuous_invFun := arctanUnit_continuous.subtype_mk _

/-- Reflection `x ↦ 1 - x` on `(0, 1)`. -/
private def reflectIoo : Set.Ioo (0 : ℝ) 1 ≃ₜ Set.Ioo (0 : ℝ) 1 where
  toFun x := ⟨1 - (x : ℝ), by linarith [x.2.2], by linarith [x.2.1]⟩
  invFun x := ⟨1 - (x : ℝ), by linarith [x.2.2], by linarith [x.2.1]⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Reflection `x ↦ 1 - x` on `[0, 1]`. -/
private def reflectIcc : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1 where
  toFun x := ⟨1 - (x : ℝ), by linarith [x.2.2], by linarith [x.2.1]⟩
  invFun x := ⟨1 - (x : ℝ), by linarith [x.2.2], by linarith [x.2.1]⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma reflectIoo_strictAnti : StrictAnti reflectIoo := by
  intro x y hxy
  change 1 - (y : ℝ) < 1 - (x : ℝ)
  have : (x : ℝ) < (y : ℝ) := hxy
  linarith

/-- The inclusion `(0, 1) → [0, 1]`. -/
private def iooToIcc (x : Set.Ioo (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨x.1, Set.Ioo_subset_Icc_self x.2⟩

private lemma denseRange_iooToIcc : DenseRange iooToIcc := by
  rw [DenseRange, dense_iff_closure_eq]
  ext x
  simp only [Set.mem_univ, iff_true]
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hx0 : (x : ℝ) = 0
  · let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨iooToIcc ⟨δ, hδ_pos, hδ_lt1⟩, ⟨⟨δ, hδ_pos, hδ_lt1⟩, rfl⟩, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, hx0]
    simp only [iooToIcc, zero_sub, abs_neg, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  · by_cases hx1 : (x : ℝ) = 1
    · let δ : ℝ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      refine ⟨iooToIcc ⟨1 - δ, by linarith, by linarith⟩,
        ⟨⟨1 - δ, by linarith, by linarith⟩, rfl⟩, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, hx1]
      simp only [iooToIcc]
      have : 1 - (1 - δ) = δ := by ring
      rw [this, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · have hmem : (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne x.2.1 (Ne.symm hx0), lt_of_le_of_ne x.2.2 hx1⟩
      refine ⟨x, ⟨⟨x.1, hmem⟩, rfl⟩, ?_⟩
      simpa using hε

/-- Every homeomorphism `[0, 1] ≃ₜ [0, 1]` maps `(0, 1)` into `(0, 1)`. -/
private lemma homeomorph_icc_maps_ioo (h : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1)
    (x : Set.Ioo (0 : ℝ) 1) : (h (iooToIcc x) : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmono : StrictMono h ∨ StrictAnti h := by
    have : Fact ((0 : ℝ) ≤ 1) := ⟨by norm_num⟩
    exact Continuous.strictMono_of_inj_boundedOrder' h.continuous h.injective
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  let z1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
  have h0x : z0 < iooToIcc x := x.2.1
  have hx1 : iooToIcc x < z1 := x.2.2
  rcases hmono with hm | ha
  · have h1 : (h z0 : ℝ) < (h (iooToIcc x) : ℝ) := hm h0x
    have h2 : (h (iooToIcc x) : ℝ) < (h z1 : ℝ) := hm hx1
    exact ⟨lt_of_le_of_lt (h z0).2.1 h1, lt_of_lt_of_le h2 (h z1).2.2⟩
  · have h1 : (h z1 : ℝ) < (h (iooToIcc x) : ℝ) := ha hx1
    have h2 : (h (iooToIcc x) : ℝ) < (h z0 : ℝ) := ha h0x
    exact ⟨lt_of_le_of_lt (h z1).2.1 h1, lt_of_lt_of_le h2 (h z0).2.2⟩

/-- Restrict a homeomorphism `[0, 1] ≃ₜ [0, 1]` to `(0, 1) ≃ₜ (0, 1)`. -/
private def restrictIccToIoo (h : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1) :
    Set.Ioo (0 : ℝ) 1 ≃ₜ Set.Ioo (0 : ℝ) 1 where
  toFun x := ⟨(h (iooToIcc x) : ℝ), homeomorph_icc_maps_ioo h x⟩
  invFun x := ⟨(h.symm (iooToIcc x) : ℝ), homeomorph_icc_maps_ioo h.symm x⟩
  left_inv x := by
    apply Subtype.ext
    change (h.symm (h (iooToIcc x)) : ℝ) = (x : ℝ)
    simp [iooToIcc]
  right_inv x := by
    apply Subtype.ext
    change (h (h.symm (iooToIcc x)) : ℝ) = (x : ℝ)
    simp [iooToIcc]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (h.continuous.comp (continuous_subtype_val.subtype_mk _))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (h.continuous_invFun.comp (continuous_subtype_val.subtype_mk _))

/-- Extend a strictly increasing homeomorphism `(0, 1) ≃ₜ (0, 1)` to `[0, 1] ≃ₜ [0, 1]`
by fixing `0` and `1`. -/
private noncomputable def extendStrictMonoIooToIcc
    (u : Set.Ioo (0 : ℝ) 1 ≃ₜ Set.Ioo (0 : ℝ) 1) (hu : StrictMono u) :
    Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1 := by
  let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun x =>
    if hx : (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 then
      iooToIcc (u ⟨x.1, hx⟩)
    else x
  have hf_mono : StrictMono f := by
    intro x y hxy
    have hxy' : (x : ℝ) < (y : ℝ) := hxy
    by_cases hx : (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 <;> by_cases hy : (y : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    · simp only [f, hx, hy, ↓reduceDIte]
      exact hu (show (⟨x.1, hx⟩ : Set.Ioo (0 : ℝ) 1) < ⟨y.1, hy⟩ from hxy')
    · simp only [f, hx, hy, ↓reduceDIte]
      have hy1 : (y : ℝ) = 1 := by
        rcases eq_or_lt_of_le y.2.2 with h | h
        · exact h
        · exfalso; exact hy ⟨lt_trans hx.1 hxy', h⟩
      change (u ⟨x.1, hx⟩ : ℝ) < (y : ℝ)
      rw [hy1]
      exact (u ⟨x.1, hx⟩).2.2
    · simp only [f, hx, hy, ↓reduceDIte]
      have hx0 : (x : ℝ) = 0 := by
        rcases eq_or_lt_of_le x.2.1 with h | h
        · exact h.symm
        · exfalso; exact hx ⟨h, lt_trans hxy' hy.2⟩
      change (x : ℝ) < (u ⟨y.1, hy⟩ : ℝ)
      rw [hx0]
      exact (u ⟨y.1, hy⟩).2.1
    · simp only [f, hx, hy, ↓reduceDIte]
      exact hxy
  have hf_surj : Function.Surjective f := by
    intro y
    by_cases hy : (y : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    · let x := u.symm ⟨y.1, hy⟩
      refine ⟨iooToIcc x, ?_⟩
      simp only [f, iooToIcc, x.2, ↓reduceDIte]
      apply Subtype.ext
      change (u (u.symm ⟨y.1, hy⟩) : ℝ) = (y : ℝ)
      simp
    · refine ⟨y, ?_⟩
      simp only [f, hy, ↓reduceDIte]
  exact (StrictMono.orderIsoOfSurjective f hf_mono hf_surj).toHomeomorph

private lemma extendStrictMonoIooToIcc_ioo
    (u : Set.Ioo (0 : ℝ) 1 ≃ₜ Set.Ioo (0 : ℝ) 1) (hu : StrictMono u) (x : Set.Ioo (0 : ℝ) 1) :
    extendStrictMonoIooToIcc u hu (iooToIcc x) = iooToIcc (u x) := by
  change (if hx : (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 then
    iooToIcc (u ⟨x.1, hx⟩) else iooToIcc x) = iooToIcc (u x)
  simp [x.2]

private lemma strictMono_trans_reflectIoo
    (u : Set.Ioo (0 : ℝ) 1 ≃ₜ Set.Ioo (0 : ℝ) 1) (hu : ¬ StrictMono u) :
    StrictMono (u.trans reflectIoo) := by
  have hu_anti : StrictAnti u := by
    have : Inhabited (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
    exact (Continuous.strictMono_of_inj u.continuous u.injective).resolve_left hu
  intro a b hab
  exact reflectIoo_strictAnti (hu_anti hab)

/-- Extend any homeomorphism `(0, 1) ≃ₜ (0, 1)` to `[0, 1] ≃ₜ [0, 1]`. -/
private noncomputable def extendIooToIcc (u : Set.Ioo (0 : ℝ) 1 ≃ₜ Set.Ioo (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1 := by
  classical
  exact if hu : StrictMono u then
    extendStrictMonoIooToIcc u hu
  else
    (extendStrictMonoIooToIcc (u.trans reflectIoo) (strictMono_trans_reflectIoo u hu)).trans
      reflectIcc

private lemma extendIooToIcc_ioo (u : Set.Ioo (0 : ℝ) 1 ≃ₜ Set.Ioo (0 : ℝ) 1)
    (x : Set.Ioo (0 : ℝ) 1) :
    extendIooToIcc u (iooToIcc x) = iooToIcc (u x) := by
  unfold extendIooToIcc
  split_ifs with hu
  · exact extendStrictMonoIooToIcc_ioo u hu x
  · simp only [Homeomorph.trans_apply]
    rw [extendStrictMonoIooToIcc_ioo (u.trans reflectIoo) (strictMono_trans_reflectIoo u hu) x]
    apply Subtype.ext
    simp [iooToIcc, reflectIoo, reflectIcc]

/-- Group isomorphism `(Set.Ioo 0 1 ≃ₜ Set.Ioo 0 1) ≃* (Set.Icc 0 1 ≃ₜ Set.Icc 0 1)`. -/
private noncomputable def homeoIooMulEquivIcc :
    (Set.Ioo (0 : ℝ) 1 ≃ₜ Set.Ioo (0 : ℝ) 1) ≃* (Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1) where
  toFun := extendIooToIcc
  invFun := restrictIccToIoo
  left_inv u := by
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    change (extendIooToIcc u (iooToIcc x) : ℝ) = (u x : ℝ)
    rw [extendIooToIcc_ioo]
    rfl
  right_inv h := by
    apply Homeomorph.ext
    have heq : (extendIooToIcc (restrictIccToIoo h) : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) = h := by
      refine denseRange_iooToIcc.equalizer
        (extendIooToIcc (restrictIccToIoo h)).continuous h.continuous ?_
      funext x
      change extendIooToIcc (restrictIccToIoo h) (iooToIcc x) = h (iooToIcc x)
      rw [extendIooToIcc_ioo]
      apply Subtype.ext
      rfl
    exact congrFun heq
  map_mul' u v := by
    apply Homeomorph.ext
    have heq :
        (extendIooToIcc (u * v) : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) =
        (extendIooToIcc u * extendIooToIcc v : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1) := by
      refine denseRange_iooToIcc.equalizer
        (extendIooToIcc (u * v)).continuous
        (extendIooToIcc u * extendIooToIcc v).continuous ?_
      funext x
      change extendIooToIcc (u * v) (iooToIcc x) = extendIooToIcc u (extendIooToIcc v (iooToIcc x))
      rw [extendIooToIcc_ioo, extendIooToIcc_ioo, extendIooToIcc_ioo]
      rfl
    exact congrFun heq

/-- **Proposition 1.3(c)** (Necessity of empty boundary):
For `M = [0, 1]` and `N = ℝ`, for every `f₀ ∈ C([0, 1], ℝ)` there exists `g ∈ C(ℝ, ℝ)`
with `G^ℝ_g ≅ G^{[0, 1]}_{f₀}`. -/
theorem proposition_1_3_c_proved :
    ∀ f₀ : C(Set.Icc (0 : ℝ) 1, ℝ), ∃ g : C(ℝ, ℝ),
      Nonempty (InvarianceGroup g ≃* InvarianceGroup f₀) := by
  intro f₀
  let incl : C(Set.Ioo (0 : ℝ) 1, Set.Icc (0 : ℝ) 1) :=
    ⟨iooToIcc, continuous_subtype_val.subtype_mk _⟩
  let f₀_open : C(Set.Ioo (0 : ℝ) 1, ℝ) := f₀.comp incl
  let g : C(ℝ, ℝ) := f₀_open.comp ⟨homeomorphIooReal.symm, homeomorphIooReal.continuous_invFun⟩
  -- Step 1: InvarianceGroup g ≃* InvarianceGroup f₀_open
  have h1 : InvarianceGroup g ≃* InvarianceGroup f₀_open := by
    have hcomp : g.comp ⟨homeomorphIooReal, homeomorphIooReal.continuous⟩ = f₀_open := by
      ext x
      simp [g]
    rw [← hcomp]
    exact invarianceGroupCongr homeomorphIooReal g
  -- Step 2: InvarianceGroup f₀_open ≃* InvarianceGroup f₀
  have hmem : ∀ u : Set.Ioo (0 : ℝ) 1 ≃ₜ Set.Ioo (0 : ℝ) 1,
      u ∈ InvarianceGroup f₀_open ↔ homeoIooMulEquivIcc u ∈ InvarianceGroup f₀ := by
    intro u
    constructor
    · intro hu
      have heq : (f₀ ∘ homeoIooMulEquivIcc u : Set.Icc (0 : ℝ) 1 → ℝ) = f₀ := by
        refine denseRange_iooToIcc.equalizer
          (f₀.continuous.comp (homeoIooMulEquivIcc u).continuous) f₀.continuous ?_
        funext x
        change f₀ (extendIooToIcc u (iooToIcc x)) = f₀ (iooToIcc x)
        rw [extendIooToIcc_ioo]
        exact hu x
      intro y
      exact congrFun heq y
    · intro hu x
      have hx := hu (iooToIcc x)
      change f₀ (extendIooToIcc u (iooToIcc x)) = f₀ (iooToIcc x) at hx
      rw [extendIooToIcc_ioo] at hx
      exact hx
  let h2 : InvarianceGroup f₀_open ≃* InvarianceGroup f₀ :=
    { toFun := fun u => ⟨homeoIooMulEquivIcc u.1, (hmem u.1).mp u.2⟩
      invFun := fun h =>
        ⟨homeoIooMulEquivIcc.symm h.1, (hmem (homeoIooMulEquivIcc.symm h.1)).mpr (by simp [h.2])⟩
      left_inv := fun u => by apply Subtype.ext; exact homeoIooMulEquivIcc.left_inv u.1
      right_inv := fun h => by apply Subtype.ext; exact homeoIooMulEquivIcc.right_inv h.1
      map_mul' := fun u v => by apply Subtype.ext; exact homeoIooMulEquivIcc.map_mul u.1 v.1 }
  exact ⟨g, ⟨h1.trans h2⟩⟩

end ScottishBook166
