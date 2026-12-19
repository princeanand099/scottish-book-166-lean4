import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Group.Basic

/-!
# 1D Automatic Continuity on a Subinterval of `Homeo_+([0, 1])` (Rosendal–Solecki 2007)

This file establishes:
1. `HomeoIccSubgroup`: the group of orientation-preserving (endpoint-fixing) homeomorphisms
   of `[0, 1]`, equipped with its complete separable uniform metric
   `d(u, v) = sup_{x ∈ [0,1]} |u x - v x| + sup_{y ∈ [0,1]} |u⁻¹ y - v⁻¹ y|`,
   making it a Polish, Baire topological group.
2. `exists_continuous_path_of_hom_homeoIcc`: for any abstract group homomorphism
   `φ : HomeoIccSubgroup →* H` into a separable topological group `H`, `φ` is continuous
   on the subgroup of homeomorphisms supported in `[1/4, 3/4]`, and hence there exists
   a nontrivial path `γ : [0, 1] → HomeoIccSubgroup` with `γ 0 = 1`, `γ 1 ≠ 1`, and
   `Continuous (fun t => φ (γ t))`.
-/

namespace ScottishBook166.Auto1D

open Topology TopologicalSpace Filter Set
open scoped Pointwise Classical

abbrev UnitIcc := Set.Icc (0 : ℝ) 1

private def icc0 : UnitIcc := ⟨0, by norm_num⟩
private def icc1 : UnitIcc := ⟨1, by norm_num⟩

/-- The subgroup of orientation-preserving (endpoint-fixing) homeomorphisms of `[0, 1]`. -/
def HomeoIccSubgroup : Subgroup (Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1) where
  carrier := {u | u ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ ∧ u ⟨1, by norm_num⟩ = ⟨1, by norm_num⟩}
  mul_mem' {u v} hu hv := by
    constructor
    · change u (v ⟨0, by norm_num⟩) = ⟨0, by norm_num⟩
      rw [hv.1, hu.1]
    · change u (v ⟨1, by norm_num⟩) = ⟨1, by norm_num⟩
      rw [hv.2, hu.2]
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' {u} hu := by
    constructor
    · have h := congrArg u.symm hu.1
      simpa using h.symm
    · have h := congrArg u.symm hu.2
      simpa using h.symm

namespace HomeoIccSubgroup

/-- Underlying continuous map `[0, 1] → [0, 1]` of an element of `HomeoIccSubgroup`. -/
def toContMap (u : HomeoIccSubgroup) : C(UnitIcc, UnitIcc) :=
  ⟨u.1, u.1.continuous⟩

@[simp]
lemma toContMap_apply (u : HomeoIccSubgroup) (x : UnitIcc) :
    toContMap u x = u.1 x := rfl

lemma toContMap_mul (u v : HomeoIccSubgroup) :
    toContMap (u * v) = (toContMap u).comp (toContMap v) := by
  ext x; rfl

lemma toContMap_one : toContMap (1 : HomeoIccSubgroup) = ContinuousMap.id UnitIcc := by
  ext x; rfl

/-- Diagonal embedding `u ↦ (u, u⁻¹)` into `C([0,1], [0,1]) × C([0,1], [0,1])`. -/
private def toProdCont (u : HomeoIccSubgroup) : C(UnitIcc, UnitIcc) × C(UnitIcc, UnitIcc) :=
  (toContMap u, toContMap u⁻¹)

private lemma injective_toProdCont : Function.Injective toProdCont := by
  intro u v h
  have h1 : toContMap u = toContMap v := congrArg Prod.fst h
  apply Subtype.ext
  ext x
  exact congrArg (fun f : C(UnitIcc, UnitIcc) => (f x : ℝ)) h1

private lemma range_toProdCont :
    Set.range toProdCont =
      {p : C(UnitIcc, UnitIcc) × C(UnitIcc, UnitIcc) |
        p.1.comp p.2 = ContinuousMap.id _ ∧
        p.2.comp p.1 = ContinuousMap.id _ ∧
        p.1 icc0 = icc0 ∧ p.1 icc1 = icc1} := by
  ext ⟨f, g⟩
  constructor
  · rintro ⟨u, hEq⟩
    have hf : toContMap u = f := congrArg Prod.fst hEq
    have hg : toContMap u⁻¹ = g := congrArg Prod.snd hEq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hf, ← hg, ← toContMap_mul, mul_inv_cancel, toContMap_one]
    · rw [← hf, ← hg, ← toContMap_mul, inv_mul_cancel, toContMap_one]
    · rw [← hf]; exact u.2.1
    · rw [← hf]; exact u.2.2
  · rintro ⟨hfg, hgf, hf0, hf1⟩
    let h : UnitIcc ≃ₜ UnitIcc :=
      { toFun := f
        invFun := g
        left_inv := fun x => by
          simpa [ContinuousMap.comp_apply] using
            congrArg (fun w : C(UnitIcc, UnitIcc) => w x) hgf
        right_inv := fun x => by
          simpa [ContinuousMap.comp_apply] using
            congrArg (fun w : C(UnitIcc, UnitIcc) => w x) hfg
        continuous_toFun := f.continuous
        continuous_invFun := g.continuous }
    refine ⟨⟨h, hf0, hf1⟩, Prod.ext ?_ ?_⟩
    · ext x; rfl
    · ext x; rfl

private lemma isClosed_range_toProdCont : IsClosed (Set.range toProdCont) := by
  rw [range_toProdCont]
  have h1 : IsClosed {p : C(UnitIcc, UnitIcc) × C(UnitIcc, UnitIcc) |
      p.1.comp p.2 = ContinuousMap.id _} :=
    isClosed_eq (ContinuousMap.continuous_comp'.comp continuous_swap) continuous_const
  have h2 : IsClosed {p : C(UnitIcc, UnitIcc) × C(UnitIcc, UnitIcc) |
      p.2.comp p.1 = ContinuousMap.id _} :=
    isClosed_eq ContinuousMap.continuous_comp' continuous_const
  have h3 : IsClosed {p : C(UnitIcc, UnitIcc) × C(UnitIcc, UnitIcc) | p.1 icc0 = icc0} :=
    isClosed_eq ((continuous_eval_const icc0).comp continuous_fst) continuous_const
  have h4 : IsClosed {p : C(UnitIcc, UnitIcc) × C(UnitIcc, UnitIcc) | p.1 icc1 = icc1} :=
    isClosed_eq ((continuous_eval_const icc1).comp continuous_fst) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

/-- Uniform Polish metric `d(u, v) = sup |u x - v x| + sup |u⁻¹ y - v⁻¹ y|` on
`HomeoIccSubgroup`. -/
noncomputable instance instMetricSpace : MetricSpace HomeoIccSubgroup where
  dist u v := dist (toContMap u) (toContMap v) + dist (toContMap u⁻¹) (toContMap v⁻¹)
  dist_self u := by simp
  dist_comm u v := by rw [dist_comm, dist_comm (toContMap u⁻¹)]
  dist_triangle u v w := by
    have d1 := dist_triangle (toContMap u) (toContMap v) (toContMap w)
    have d2 := dist_triangle (toContMap u⁻¹) (toContMap v⁻¹) (toContMap w⁻¹)
    linarith
  eq_of_dist_eq_zero {u v} h := by
    have hnn1 : 0 ≤ dist (toContMap u) (toContMap v) := dist_nonneg
    have hnn2 : 0 ≤ dist (toContMap u⁻¹) (toContMap v⁻¹) := dist_nonneg
    have h1 : dist (toContMap u) (toContMap v) = 0 := by linarith
    have h2 : dist (toContMap u⁻¹) (toContMap v⁻¹) = 0 := by linarith
    exact injective_toProdCont (Prod.ext (dist_eq_zero.mp h1) (dist_eq_zero.mp h2))

private lemma isUniformInducing_toProdCont : IsUniformInducing toProdCont := by
  rw [Metric.isUniformInducing_iff]
  constructor
  · rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε, hε, fun {u v} hlt => ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    dsimp [toProdCont]
    have hnn1 : 0 ≤ dist (toContMap u) (toContMap v) := dist_nonneg
    have hnn2 : 0 ≤ dist (toContMap u⁻¹) (toContMap v⁻¹) := dist_nonneg
    change dist (toContMap u) (toContMap v) + dist (toContMap u⁻¹) (toContMap v⁻¹) < ε at hlt
    exact ⟨by linarith, by linarith⟩
  · intro ε hε
    refine ⟨ε / 2, half_pos hε, fun {u v} hlt => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hlt
    dsimp [toProdCont] at hlt
    change dist (toContMap u) (toContMap v) + dist (toContMap u⁻¹) (toContMap v⁻¹) < ε
    linarith

private lemma isClosedEmbedding_toProdCont : IsClosedEmbedding toProdCont :=
  ⟨⟨isUniformInducing_toProdCont.isInducing, injective_toProdCont⟩, isClosed_range_toProdCont⟩

instance instPolishSpace : PolishSpace HomeoIccSubgroup := by
  have : CompleteSpace UnitIcc := inferInstance
  have : CompleteSpace C(UnitIcc, UnitIcc) :=
    (ContinuousMap.isometryEquivBoundedOfCompact UnitIcc UnitIcc).completeSpace_iff.mpr
      inferInstance
  have : SecondCountableTopology C(UnitIcc, UnitIcc) :=
    ContinuousMap.instSecondCountableTopology
  have : PolishSpace C(UnitIcc, UnitIcc) := inferInstance
  have : PolishSpace (C(UnitIcc, UnitIcc) × C(UnitIcc, UnitIcc)) := inferInstance
  exact isClosedEmbedding_toProdCont.polishSpace

instance instBaireSpace : BaireSpace HomeoIccSubgroup := inferInstance

instance instIsTopologicalGroup : IsTopologicalGroup HomeoIccSubgroup where
  continuous_mul := by
    rw [isClosedEmbedding_toProdCont.isInducing.continuous_iff]
    have hCont := isClosedEmbedding_toProdCont.continuous
    have hEq : toProdCont ∘ (fun p : HomeoIccSubgroup × HomeoIccSubgroup => p.1 * p.2) =
        fun p : HomeoIccSubgroup × HomeoIccSubgroup =>
          ((toProdCont p.1).1.comp (toProdCont p.2).1,
           (toProdCont p.2).2.comp (toProdCont p.1).2) := by
      funext ⟨u, v⟩
      refine Prod.ext (toContMap_mul u v) ?_
      change toContMap (u * v)⁻¹ = (toContMap v⁻¹).comp (toContMap u⁻¹)
      rw [mul_inv_rev, toContMap_mul]
    rw [hEq]
    refine Continuous.prodMk ?_ ?_
    · exact ContinuousMap.continuous_comp'.comp
        ((continuous_fst.comp (hCont.comp continuous_snd)).prodMk
          (continuous_fst.comp (hCont.comp continuous_fst)))
    · exact ContinuousMap.continuous_comp'.comp
        ((continuous_snd.comp (hCont.comp continuous_fst)).prodMk
          (continuous_snd.comp (hCont.comp continuous_snd)))
  continuous_inv := by
    rw [isClosedEmbedding_toProdCont.isInducing.continuous_iff]
    have hCont := isClosedEmbedding_toProdCont.continuous
    have hEq : toProdCont ∘ (Inv.inv : HomeoIccSubgroup → HomeoIccSubgroup) =
        Prod.swap ∘ toProdCont := by
      funext u
      simp [toProdCont, Prod.swap]
    rw [hEq]
    exact continuous_swap.comp hCont

lemma dist_apply_le_dist (u v : HomeoIccSubgroup) (x : UnitIcc) :
    |(u.1 x : ℝ) - (v.1 x : ℝ)| ≤ dist u v := by
  have h1 : dist (toContMap u x) (toContMap v x) ≤ dist (toContMap u) (toContMap v) :=
    ContinuousMap.dist_apply_le_dist x
  have h2 : 0 ≤ dist (toContMap u⁻¹) (toContMap v⁻¹) := dist_nonneg
  have h3 : |(u.1 x : ℝ) - (v.1 x : ℝ)| = dist (toContMap u x) (toContMap v x) := by
    rw [Subtype.dist_eq, Real.dist_eq]; rfl
  change dist (toContMap u) (toContMap v) + dist (toContMap u⁻¹) (toContMap v⁻¹) ≥ _
  linarith

lemma dist_lt_of_pointwise (u v : HomeoIccSubgroup) {M : ℝ} (hM : 0 < M)
    (h1 : ∀ x : UnitIcc, |(u.1 x : ℝ) - (v.1 x : ℝ)| < M)
    (h2 : ∀ x : UnitIcc, |(u⁻¹.1 x : ℝ) - (v⁻¹.1 x : ℝ)| < M) :
    dist u v < 2 * M := by
  have d1 : dist (toContMap u) (toContMap v) < M := by
    rw [ContinuousMap.dist_lt_iff hM]
    intro x
    rw [Subtype.dist_eq, Real.dist_eq]
    exact h1 x
  have d2 : dist (toContMap u⁻¹) (toContMap v⁻¹) < M := by
    rw [ContinuousMap.dist_lt_iff hM]
    intro x
    rw [Subtype.dist_eq, Real.dist_eq]
    exact h2 x
  change dist (toContMap u) (toContMap v) + dist (toContMap u⁻¹) (toContMap v⁻¹) < 2 * M
  linarith

/-- Every element of `HomeoIccSubgroup` is strictly increasing. -/
lemma strictMono (u : HomeoIccSubgroup) : StrictMono (u.1 : UnitIcc → UnitIcc) := by
  intro a b hab
  by_contra hnot
  push Not at hnot
  have hlt : (u.1 b : ℝ) < (u.1 a : ℝ) := lt_of_le_of_ne hnot (fun h =>
    ne_of_lt hab (u.1.injective (Subtype.ext h)).symm)
  let f : ℝ → ℝ := fun r => (u.1 (Set.projIcc (0 : ℝ) 1 (by norm_num) r) : ℝ)
  have hf_cont : Continuous f :=
    continuous_subtype_val.comp (u.1.continuous.comp continuous_projIcc)
  have hf0 : f 0 = 0 := by
    have hp0 : Set.projIcc (0 : ℝ) 1 (by norm_num) 0 = ⟨0, by norm_num⟩ := by
      apply Subtype.ext; change max 0 (min 1 0) = 0; norm_num
    change (u.1 (Set.projIcc (0 : ℝ) 1 (by norm_num) 0) : ℝ) = 0
    rw [hp0, u.2.1]
  have hfa : f a.1 = (u.1 a : ℝ) := by
    have hpa : Set.projIcc (0 : ℝ) 1 (by norm_num) a.1 = a := Set.projIcc_of_mem _ a.2
    simp [f, hpa]
  have hmem : (u.1 b : ℝ) ∈ Set.Icc (f 0) (f a.1) := by
    rw [hf0, hfa]
    exact ⟨(u.1 b).2.1, hlt.le⟩
  obtain ⟨c, hcIcc, hfc⟩ := intermediate_value_Icc a.2.1 hf_cont.continuousOn hmem
  have hc1 : c ≤ 1 := le_trans hcIcc.2 a.2.2
  let c' : UnitIcc := ⟨c, hcIcc.1, hc1⟩
  have huc : u.1 c' = u.1 b := by
    apply Subtype.ext
    have hproj : Set.projIcc (0 : ℝ) 1 (by norm_num) c = c' := Set.projIcc_of_mem _ c'.2
    simpa [f, hproj] using hfc
  have hcb : c' = b := u.1.injective huc
  have : (c' : ℝ) < (b : ℝ) := lt_of_le_of_lt hcIcc.2 hab
  exact ne_of_lt this (congrArg Subtype.val hcb)

/-- Construct an element of `HomeoIccSubgroup` from a continuous strictly increasing map
`f : ℝ → ℝ` on `[0, 1]` fixing `0` and `1`. -/
noncomputable def mkOfStrictMono (f : ℝ → ℝ) (hcont : ContinuousOn f (Set.Icc 0 1))
    (hmono : StrictMonoOn f (Set.Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    HomeoIccSubgroup := by
  have hmaps : ∀ x : UnitIcc, f x.1 ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    constructor
    · rw [← hf0]
      exact hmono.monotoneOn ⟨le_refl 0, by norm_num⟩ x.2 x.2.1
    · rw [← hf1]
      exact hmono.monotoneOn x.2 ⟨by norm_num, le_refl 1⟩ x.2.2
  let g : UnitIcc → UnitIcc := fun x => ⟨f x.1, hmaps x⟩
  have hg_cont : Continuous g :=
    Continuous.subtype_mk (hcont.comp_continuous continuous_subtype_val (fun x => x.2)) _
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have : f x.1 = f y.1 := congrArg Subtype.val hxy
    exact Subtype.ext (hmono.injOn x.2 y.2 this)
  have hg_surj : Function.Surjective g := by
    intro y
    have hmem : y.1 ∈ Set.Icc (f 0) (f 1) := by rw [hf0, hf1]; exact y.2
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
    exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
  let e : UnitIcc ≃ UnitIcc := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
  let h : UnitIcc ≃ₜ UnitIcc := hg_cont.homeoOfEquivCompactToT2 (f := e)
  refine ⟨h, ?_, ?_⟩
  · apply Subtype.ext; exact hf0
  · apply Subtype.ext; exact hf1

@[simp]
lemma mkOfStrictMono_apply (f : ℝ → ℝ) (hcont : ContinuousOn f (Set.Icc 0 1))
    (hmono : StrictMonoOn f (Set.Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1) (x : UnitIcc) :
    ((mkOfStrictMono f hcont hmono hf0 hf1).1 x : ℝ) = f x.1 := rfl

/-- Orientation-reversing involution `x ↦ 1 - x` on `[0, 1]`. -/
def revHomeo : UnitIcc ≃ₜ UnitIcc where
  toFun x := ⟨1 - x.1, by linarith [x.2.2], by linarith [x.2.1]⟩
  invFun x := ⟨1 - x.1, by linarith [x.2.2], by linarith [x.2.1]⟩
  left_inv x := Subtype.ext (by ring)
  right_inv x := Subtype.ext (by ring)
  continuous_toFun := Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _

@[simp]
lemma revHomeo_val (x : UnitIcc) : (revHomeo x : ℝ) = 1 - x.1 := rfl

/-- Conjugation by `x ↦ 1 - x` is an automorphism of `HomeoIccSubgroup`. -/
def revConj (u : HomeoIccSubgroup) : HomeoIccSubgroup :=
  ⟨revHomeo.trans (u.1.trans revHomeo),
    by
      apply Subtype.ext
      change 1 - (u.1 ⟨1 - 0, _⟩ : ℝ) = 0
      have h1 : (⟨1 - 0, by norm_num, by norm_num⟩ : UnitIcc) = ⟨1, by norm_num⟩ :=
        Subtype.ext (by norm_num)
      rw [h1, u.2.2]; norm_num,
    by
      apply Subtype.ext
      change 1 - (u.1 ⟨1 - 1, _⟩ : ℝ) = 1
      have h0 : (⟨1 - 1, by norm_num, by norm_num⟩ : UnitIcc) = ⟨0, by norm_num⟩ :=
        Subtype.ext (by norm_num)
      rw [h0, u.2.1]; norm_num⟩

lemma revConj_apply (u : HomeoIccSubgroup) (x : UnitIcc) :
    ((revConj u).1 x : ℝ) = 1 - (u.1 (revHomeo x) : ℝ) := rfl

end HomeoIccSubgroup

section PiecewiseLinear

/-- 2-piece piecewise-linear function on `[a, b]` mapping `m₁ ↦ m₂` and acting as the identity
outside `[a, b]`. -/
noncomputable def pwl2Fun (a m₁ m₂ b x : ℝ) : ℝ :=
  if x ≤ a then x
  else if x ≤ m₁ then a + (m₂ - a) * (x - a) / (m₁ - a)
  else if x ≤ b then m₂ + (b - m₂) * (x - m₁) / (b - m₁)
  else x

lemma pwl2Fun_le_left {a m₁ m₂ b x : ℝ} (hx : x ≤ a) : pwl2Fun a m₁ m₂ b x = x := by
  simp [pwl2Fun, hx]

lemma pwl2Fun_ge_right {a m₁ m₂ b x : ℝ} (_ha : a < m₁) (hb : m₁ < b) (hx : b ≤ x) :
    pwl2Fun a m₁ m₂ b x = x := by
  unfold pwl2Fun
  split_ifs with h1 h2 h3
  · rfl
  · linarith
  · have hxb : x = b := le_antisymm h3 hx
    rw [hxb]
    have hbm : b - m₁ ≠ 0 := by linarith
    field_simp
    ring
  · rfl

lemma pwl2Fun_mid {a m₁ m₂ b : ℝ} (ha : a < m₁) : pwl2Fun a m₁ m₂ b m₁ = m₂ := by
  unfold pwl2Fun
  have h1 : ¬ m₁ ≤ a := not_le.mpr ha
  simp only [h1, ↓reduceIte, le_refl]
  have hma : m₁ - a ≠ 0 := by linarith
  field_simp
  ring

lemma continuous_pwl2Fun {a m₁ m₂ b : ℝ} (ha : a < m₁) (hb : m₁ < b) :
    Continuous (pwl2Fun a m₁ m₂ b) := by
  have h1 : Continuous (fun x => if x ≤ b then m₂ + (b - m₂) * (x - m₁) / (b - m₁) else x) := by
    refine Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const ?_
    intro x hx
    rw [hx]
    have hbm : b - m₁ ≠ 0 := by linarith
    field_simp
    ring
  have h2 : Continuous (fun x =>
      if x ≤ m₁ then a + (m₂ - a) * (x - a) / (m₁ - a)
      else if x ≤ b then m₂ + (b - m₂) * (x - m₁) / (b - m₁) else x) := by
    refine Continuous.if_le (by fun_prop) h1 continuous_id continuous_const ?_
    intro x hx
    rw [hx]
    simp only [hb.le, ↓reduceIte]
    have hma : m₁ - a ≠ 0 := by linarith
    field_simp
    ring
  refine Continuous.if_le continuous_id h2 continuous_id continuous_const ?_
  intro x hx
  rw [hx]
  simp [ha.le]

lemma strictMono_pwl2Fun {a m₁ m₂ b : ℝ} (ha₁ : a < m₁) (hb₁ : m₁ < b)
    (ha₂ : a < m₂) (hb₂ : m₂ < b) : StrictMono (pwl2Fun a m₁ m₂ b) := by
  intro x y hxy
  have hleft_val : ∀ z, a ≤ z → z ≤ m₁ →
      pwl2Fun a m₁ m₂ b z = a + (m₂ - a) * (z - a) / (m₁ - a) := by
    intro z hza hzm
    unfold pwl2Fun
    by_cases h1 : z ≤ a
    · have hza' : z = a := le_antisymm h1 hza
      rw [hza']; simp
    · simp only [h1, ↓reduceIte, hzm]
  have hright_val : ∀ z, m₁ ≤ z → z ≤ b →
      pwl2Fun a m₁ m₂ b z = m₂ + (b - m₂) * (z - m₁) / (b - m₁) := by
    intro z hzm hzb
    unfold pwl2Fun
    have h1 : ¬ z ≤ a := by linarith
    by_cases h2 : z ≤ m₁
    · have hzm' : z = m₁ := le_antisymm h2 hzm
      rw [hzm']
      simp only [not_le.mpr ha₁, ↓reduceIte, le_refl]
      have hma : m₁ - a ≠ 0 := by linarith
      field_simp; ring
    · simp only [h1, h2, ↓reduceIte, hzb]
  have h1_mono : ∀ u v, a ≤ u → u < v → v ≤ m₁ →
      pwl2Fun a m₁ m₂ b u < pwl2Fun a m₁ m₂ b v := by
    intro u v hau huv hvm
    rw [hleft_val u hau (le_trans huv.le hvm), hleft_val v (le_trans hau huv.le) hvm]
    have hpos : 0 < (m₂ - a) / (m₁ - a) := div_pos (by linarith) (by linarith)
    have : (m₂ - a) * (u - a) / (m₁ - a) < (m₂ - a) * (v - a) / (m₁ - a) := by
      rw [mul_div_right_comm, mul_div_right_comm]
      exact mul_lt_mul_of_pos_left (by linarith) hpos
    linarith
  have h2_mono : ∀ u v, m₁ ≤ u → u < v → v ≤ b →
      pwl2Fun a m₁ m₂ b u < pwl2Fun a m₁ m₂ b v := by
    intro u v hmu huv hvb
    rw [hright_val u hmu (le_trans huv.le hvb), hright_val v (le_trans hmu huv.le) hvb]
    have hpos : 0 < (b - m₂) / (b - m₁) := div_pos (by linarith) (by linarith)
    have : (b - m₂) * (u - m₁) / (b - m₁) < (b - m₂) * (v - m₁) / (b - m₁) := by
      rw [mul_div_right_comm, mul_div_right_comm]
      exact mul_lt_mul_of_pos_left (by linarith) hpos
    linarith
  have h_le_a : ∀ z ≤ a, pwl2Fun a m₁ m₂ b z = z := fun z hz => pwl2Fun_le_left hz
  have h_ge_b : ∀ z, b ≤ z → pwl2Fun a m₁ m₂ b z = z := fun z hz => pwl2Fun_ge_right ha₁ hb₁ hz
  have h_in_1 : ∀ z, a < z → z ≤ m₁ → a < pwl2Fun a m₁ m₂ b z ∧ pwl2Fun a m₁ m₂ b z ≤ m₂ := by
    intro z haz hzm
    have hlt := h1_mono a z (le_refl a) haz hzm
    rw [h_le_a a (le_refl a)] at hlt
    refine ⟨hlt, ?_⟩
    rcases eq_or_lt_of_le hzm with hzm' | hlt2
    · rw [hzm', pwl2Fun_mid ha₁]
    · exact (lt_of_lt_of_eq (h1_mono z m₁ haz.le hlt2 (le_refl m₁)) (pwl2Fun_mid ha₁)).le
  have h_in_2 : ∀ z, m₁ < z → z ≤ b → m₂ < pwl2Fun a m₁ m₂ b z ∧ pwl2Fun a m₁ m₂ b z ≤ b := by
    intro z hmz hzb
    have hlt := h2_mono m₁ z (le_refl m₁) hmz hzb
    rw [pwl2Fun_mid ha₁] at hlt
    refine ⟨hlt, ?_⟩
    rcases eq_or_lt_of_le hzb with hzb' | hlt2
    · rw [hzb', h_ge_b b (le_refl b)]
    · exact (lt_of_lt_of_eq (h2_mono z b hmz.le hlt2 (le_refl b)) (h_ge_b b (le_refl b))).le
  by_cases hxa : x ≤ a
  · rw [h_le_a x hxa]
    by_cases hya : y ≤ a
    · rw [h_le_a y hya]; exact hxy
    · push Not at hya
      by_cases hym : y ≤ m₁
      · linarith [(h_in_1 y hya hym).1]
      · push Not at hym
        by_cases hyb : y ≤ b
        · linarith [(h_in_2 y hym hyb).1]
        · push Not at hyb
          rw [h_ge_b y hyb.le]; exact hxy
  · push Not at hxa
    by_cases hxm : x ≤ m₁
    · by_cases hym : y ≤ m₁
      · exact h1_mono x y hxa.le hxy hym
      · push Not at hym
        have hxle := (h_in_1 x hxa hxm).2
        by_cases hyb : y ≤ b
        · linarith [(h_in_2 y hym hyb).1]
        · push Not at hyb
          rw [h_ge_b y hyb.le]; linarith
    · push Not at hxm
      by_cases hxb : x ≤ b
      · by_cases hyb : y ≤ b
        · exact h2_mono x y hxm.le hxy hyb
        · push Not at hyb
          rw [h_ge_b y hyb.le]
          linarith [(h_in_2 x hxm hxb).2]
      · push Not at hxb
        rw [h_ge_b x hxb.le, h_ge_b y (le_trans hxb.le hxy.le)]
        exact hxy

/-- 2-piece piecewise-linear homeomorphism in `HomeoIccSubgroup` supported in `[a, b]`
mapping `m₁ ↦ m₂`. -/
noncomputable def pwl2 (a m₁ m₂ b : ℝ) (ha0 : 0 ≤ a) (ha₁ : a < m₁) (hb₁ : m₁ < b)
    (ha₂ : a < m₂) (hb₂ : m₂ < b) (hb1 : b ≤ 1) : HomeoIccSubgroup :=
  HomeoIccSubgroup.mkOfStrictMono (pwl2Fun a m₁ m₂ b)
    (continuous_pwl2Fun ha₁ hb₁).continuousOn
    ((strictMono_pwl2Fun ha₁ hb₁ ha₂ hb₂).strictMonoOn _)
    (pwl2Fun_le_left ha0)
    (pwl2Fun_ge_right ha₁ hb₁ hb1)

lemma pwl2_apply (a m₁ m₂ b : ℝ) (ha0 : 0 ≤ a) (ha₁ : a < m₁) (hb₁ : m₁ < b)
    (ha₂ : a < m₂) (hb₂ : m₂ < b) (hb1 : b ≤ 1) (x : UnitIcc) :
    ((pwl2 a m₁ m₂ b ha0 ha₁ hb₁ ha₂ hb₂ hb1).1 x : ℝ) = pwl2Fun a m₁ m₂ b x.1 := rfl

lemma pwl2_inv (a m₁ m₂ b : ℝ) (ha0 : 0 ≤ a) (ha₁ : a < m₁) (hb₁ : m₁ < b)
    (ha₂ : a < m₂) (hb₂ : m₂ < b) (hb1 : b ≤ 1) :
    (pwl2 a m₁ m₂ b ha0 ha₁ hb₁ ha₂ hb₂ hb1)⁻¹ = pwl2 a m₂ m₁ b ha0 ha₂ hb₂ ha₁ hb₁ hb1 := by
  symm
  rw [eq_inv_iff_mul_eq_one]
  apply Subtype.ext
  ext x
  change pwl2Fun a m₂ m₁ b (pwl2Fun a m₁ m₂ b x.1) = x.1
  by_cases hxa : x.1 ≤ a
  · rw [pwl2Fun_le_left hxa, pwl2Fun_le_left hxa]
  · push Not at hxa
    by_cases hxm : x.1 ≤ m₁
    · have h1 : pwl2Fun a m₁ m₂ b x.1 = a + (m₂ - a) * (x.1 - a) / (m₁ - a) := by
        unfold pwl2Fun; simp only [not_le.mpr hxa, ↓reduceIte, hxm]
      rw [h1]
      have hgt : a < a + (m₂ - a) * (x.1 - a) / (m₁ - a) := by
        have : 0 < (m₂ - a) * (x.1 - a) / (m₁ - a) :=
          div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
        linarith
      have hle : a + (m₂ - a) * (x.1 - a) / (m₁ - a) ≤ m₂ := by
        have : (m₂ - a) * (x.1 - a) / (m₁ - a) ≤ (m₂ - a) * (m₁ - a) / (m₁ - a) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
            (by linarith)
        have hma : m₁ - a ≠ 0 := by linarith
        rw [mul_div_cancel_right₀ _ hma] at this
        linarith
      unfold pwl2Fun
      simp only [not_le.mpr hgt, ↓reduceIte, hle]
      have hma : m₁ - a ≠ 0 := by linarith
      have hm2a : m₂ - a ≠ 0 := by linarith
      field_simp
      ring
    · push Not at hxm
      by_cases hxb : x.1 ≤ b
      · have h1 : pwl2Fun a m₁ m₂ b x.1 = m₂ + (b - m₂) * (x.1 - m₁) / (b - m₁) := by
          unfold pwl2Fun
          simp only [not_le.mpr hxa, not_le.mpr hxm, ↓reduceIte, hxb]
        rw [h1]
        have hgt : m₂ < m₂ + (b - m₂) * (x.1 - m₁) / (b - m₁) := by
          have : 0 < (b - m₂) * (x.1 - m₁) / (b - m₁) :=
            div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
          linarith
        have hle : m₂ + (b - m₂) * (x.1 - m₁) / (b - m₁) ≤ b := by
          have : (b - m₂) * (x.1 - m₁) / (b - m₁) ≤ (b - m₂) * (b - m₁) / (b - m₁) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
              (by linarith)
          have hbm : b - m₁ ≠ 0 := by linarith
          rw [mul_div_cancel_right₀ _ hbm] at this
          linarith
        unfold pwl2Fun
        simp only [not_le.mpr (lt_trans ha₂ hgt), not_le.mpr hgt, ↓reduceIte, hle]
        have hbm1 : b - m₁ ≠ 0 := by linarith
        have hbm2 : b - m₂ ≠ 0 := by linarith
        field_simp
        ring
      · push Not at hxb
        rw [pwl2Fun_ge_right ha₁ hb₁ hxb.le, pwl2Fun_ge_right ha₂ hb₂ hxb.le]

lemma pwl2Fun_gt_self {a m₁ m₂ b x : ℝ} (ha₁ : a < m₁) (_hb₁ : m₁ < b)
    (hm : m₁ < m₂) (hb₂ : m₂ < b) (hax : a < x) (hxb : x < b) :
    x < pwl2Fun a m₁ m₂ b x := by
  unfold pwl2Fun
  simp only [not_le.mpr hax, ↓reduceIte]
  by_cases hxm : x ≤ m₁
  · simp only [hxm, ↓reduceIte]
    have h1 : (m₁ - a) * (x - a) < (m₂ - a) * (x - a) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have h2 : x - a < (m₂ - a) * (x - a) / (m₁ - a) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  · push Not at hxm
    simp only [not_le.mpr hxm, hxb.le, ↓reduceIte]
    have h1 : (b - m₂) * (b - x) < (b - m₁) * (b - x) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have h2 : (b - m₂) * (b - x) / (b - m₁) < b - x := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have h3 : m₂ + (b - m₂) * (x - m₁) / (b - m₁) = b - (b - m₂) * (b - x) / (b - m₁) := by
      have hbm : b - m₁ ≠ 0 := by linarith
      field_simp; ring
    linarith

end PiecewiseLinear

section SupportSubgroup

/-- Subgroup of `HomeoIccSubgroup` fixing every point outside `S ⊆ ℝ`. -/
def SupportedIn (S : Set ℝ) : Subgroup HomeoIccSubgroup where
  carrier := {u | ∀ x : UnitIcc, x.1 ∉ S → u.1 x = x}
  mul_mem' {u v} hu hv x hx := by
    change u.1 (v.1 x) = x
    rw [hv x hx, hu x hx]
  one_mem' _ _ := rfl
  inv_mem' {u} hu x hx := by
    have h1 := hu x hx
    have h2 := congrArg u.1.symm h1
    simpa using h2.symm

lemma supportedIn_mono {S T : Set ℝ} (hST : S ⊆ T) : SupportedIn S ≤ SupportedIn T :=
  fun _ hu x hx => hu x (fun hxS => hx (hST hxS))

lemma pwl2_mem_supportedIn {a m₁ m₂ b : ℝ} (ha0 : 0 ≤ a) (ha₁ : a < m₁) (hb₁ : m₁ < b)
    (ha₂ : a < m₂) (hb₂ : m₂ < b) (hb1 : b ≤ 1) :
    pwl2 a m₁ m₂ b ha0 ha₁ hb₁ ha₂ hb₂ hb1 ∈ SupportedIn (Set.Icc a b) := by
  intro x hx
  apply Subtype.ext
  rw [pwl2_apply]
  by_cases hxa : x.1 ≤ a
  · exact pwl2Fun_le_left hxa
  · push Not at hxa
    have hbx : b < x.1 := by
      by_contra hle; push Not at hle; exact hx ⟨hxa.le, hle⟩
    exact pwl2Fun_ge_right ha₁ hb₁ hbx.le

/-- Any `u ∈ SupportedIn (Icc a b)` fixes `a` when `0 < a`. -/
lemma supportedIn_Icc_fixes_left {a b : ℝ} {u : HomeoIccSubgroup}
    (hu : u ∈ SupportedIn (Set.Icc a b)) (ha : a ∈ Set.Icc (0 : ℝ) 1) (ha0 : 0 < a) :
    u.1 ⟨a, ha⟩ = ⟨a, ha⟩ := by
  by_contra hne
  let seq : ℕ → UnitIcc := fun n =>
    ⟨a - a / ((n : ℝ) + 2),
      by
        have : a / ((n : ℝ) + 2) ≤ a := div_le_self ha0.le (by linarith)
        linarith,
      by
        have : 0 ≤ a / ((n : ℝ) + 2) := by positivity
        linarith [ha.2]⟩
  have hle : ∀ n : ℕ, (u.1 (seq n) : ℝ) = (seq n : ℝ) := by
    intro n
    have hnot : (seq n : ℝ) ∉ Set.Icc a b := by
      intro hm
      have : 0 < a / ((n : ℝ) + 2) := by positivity
      linarith [hm.1]
    exact congrArg Subtype.val (hu (seq n) hnot)
  have htend : Tendsto seq atTop (𝓝 ⟨a, ha⟩) := by
    rw [tendsto_subtype_rng]
    have h0 : Tendsto (fun n : ℕ => a / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h1
    simpa [seq] using tendsto_const_nhds.sub h0
  have hlim1 : Tendsto (fun n : ℕ => (u.1 (seq n) : ℝ)) atTop (𝓝 (u.1 ⟨a, ha⟩ : ℝ)) :=
    (continuous_subtype_val.comp u.1.continuous).continuousAt.tendsto.comp htend
  have hlim2 : Tendsto (fun n : ℕ => (seq n : ℝ)) atTop (𝓝 a) :=
    continuous_subtype_val.continuousAt.tendsto.comp htend
  have hlim1' : Tendsto (fun n : ℕ => (seq n : ℝ)) atTop (𝓝 (u.1 ⟨a, ha⟩ : ℝ)) := by
    simpa [hle] using hlim1
  exact hne (Subtype.ext (tendsto_nhds_unique hlim1' hlim2))

lemma supportedIn_Icc_fixes_right {a b : ℝ} {u : HomeoIccSubgroup}
    (hu : u ∈ SupportedIn (Set.Icc a b)) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hb1 : b < 1) :
    u.1 ⟨b, hb⟩ = ⟨b, hb⟩ := by
  by_contra hne
  let seq : ℕ → UnitIcc := fun n =>
    ⟨b + (1 - b) / ((n : ℝ) + 2),
      by
        have : 0 ≤ (1 - b) / ((n : ℝ) + 2) := by positivity
        linarith [hb.1],
      by
        have : (1 - b) / ((n : ℝ) + 2) ≤ 1 - b := div_le_self (by linarith) (by linarith)
        linarith⟩
  have hle : ∀ n : ℕ, (u.1 (seq n) : ℝ) = (seq n : ℝ) := by
    intro n
    have hnot : (seq n : ℝ) ∉ Set.Icc a b := by
      intro hm
      have : 0 < (1 - b) / ((n : ℝ) + 2) := by positivity
      linarith [hm.2]
    exact congrArg Subtype.val (hu (seq n) hnot)
  have htend : Tendsto seq atTop (𝓝 ⟨b, hb⟩) := by
    rw [tendsto_subtype_rng]
    have h0 : Tendsto (fun n : ℕ => (1 - b) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h1
    simpa [seq] using tendsto_const_nhds.add h0
  have hlim1 : Tendsto (fun n : ℕ => (u.1 (seq n) : ℝ)) atTop (𝓝 (u.1 ⟨b, hb⟩ : ℝ)) :=
    (continuous_subtype_val.comp u.1.continuous).continuousAt.tendsto.comp htend
  have hlim2 : Tendsto (fun n : ℕ => (seq n : ℝ)) atTop (𝓝 b) :=
    continuous_subtype_val.continuousAt.tendsto.comp htend
  have hlim1' : Tendsto (fun n : ℕ => (seq n : ℝ)) atTop (𝓝 (u.1 ⟨b, hb⟩ : ℝ)) := by
    simpa [hle] using hlim1
  exact hne (Subtype.ext (tendsto_nhds_unique hlim1' hlim2))

lemma supportedIn_Icc_mapsTo {a b : ℝ} {u : HomeoIccSubgroup}
    (hu : u ∈ SupportedIn (Set.Icc a b)) (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b < 1)
    {x : UnitIcc} (hx : x.1 ∈ Set.Icc a b) : (u.1 x : ℝ) ∈ Set.Icc a b := by
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.le, le_trans hab hb1.le⟩
  have hb : b ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha0.le hab, hb1.le⟩
  have hfa := supportedIn_Icc_fixes_left hu ha ha0
  have hfb := supportedIn_Icc_fixes_right hu hb hb1
  have hm := (HomeoIccSubgroup.strictMono u).monotone
  have h1 : (u.1 ⟨a, ha⟩ : ℝ) ≤ (u.1 x : ℝ) := hm hx.1
  have h2 : (u.1 x : ℝ) ≤ (u.1 ⟨b, hb⟩ : ℝ) := hm hx.2
  rw [hfa] at h1
  rw [hfb] at h2
  exact ⟨h1, h2⟩

/-- If `u` is supported in a finite pairwise-disjoint union of closed intervals `[a j, b j]`
strictly inside `(0, 1)`, then `u` preserves each `[a j, b j]`. -/
lemma supportedIn_iUnion_mapsTo {k : ℕ} {a b : Fin k → ℝ} {u : HomeoIccSubgroup}
    (ha0 : ∀ j, 0 < a j) (hab : ∀ j, a j ≤ b j) (hb1 : ∀ j, b j < 1)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j)))
    (hu : u ∈ SupportedIn (⋃ j : Fin k, Set.Icc (a j) (b j)))
    (j : Fin k) {x : UnitIcc} (hx : x.1 ∈ Set.Icc (a j) (b j)) :
    (u.1 x : ℝ) ∈ Set.Icc (a j) (b j) := by
  have hcl_other : IsClosed (⋃ i ∈ ({j}ᶜ : Set (Fin k)), Set.Icc (a i) (b i)) :=
    (Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_Icc
  have hnot_a : a j ∉ ⋃ i ∈ ({j}ᶜ : Set (Fin k)), Set.Icc (a i) (b i) := by
    simp only [mem_iUnion, mem_compl_iff, mem_singleton_iff, not_exists]
    intro i hij hmem
    exact Set.disjoint_left.mp (hdisj j i (Ne.symm hij)) ⟨le_refl _, hab j⟩ hmem
  have hnot_b : b j ∉ ⋃ i ∈ ({j}ᶜ : Set (Fin k)), Set.Icc (a i) (b i) := by
    simp only [mem_iUnion, mem_compl_iff, mem_singleton_iff, not_exists]
    intro i hij hmem
    exact Set.disjoint_left.mp (hdisj j i (Ne.symm hij)) ⟨hab j, le_refl _⟩ hmem
  obtain ⟨δa, hδa_pos, hδa⟩ := Metric.isOpen_iff.mp hcl_other.isOpen_compl (a j) hnot_a
  obtain ⟨δb, hδb_pos, hδb⟩ := Metric.isOpen_iff.mp hcl_other.isOpen_compl (b j) hnot_b
  have ha_mem : a j ∈ Set.Icc (0 : ℝ) 1 := ⟨(ha0 j).le, le_trans (hab j) (hb1 j).le⟩
  have hb_mem : b j ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (ha0 j).le (hab j), (hb1 j).le⟩
  have hfix_a : u.1 ⟨a j, ha_mem⟩ = ⟨a j, ha_mem⟩ := by
    let r : ℝ := min (a j) (δa / 2)
    have hr : 0 < r := lt_min (ha0 j) (half_pos hδa_pos)
    let seq : ℕ → UnitIcc := fun n =>
      ⟨a j - r / ((n : ℝ) + 2),
        by
          have : r / ((n : ℝ) + 2) ≤ r := div_le_self hr.le (by linarith)
          linarith [min_le_left (a j) (δa / 2)],
        by
          have : 0 ≤ r / ((n : ℝ) + 2) := by positivity
          linarith [ha_mem.2]⟩
    have hfix_seq : ∀ n : ℕ, (u.1 (seq n) : ℝ) = (seq n : ℝ) := by
      intro n
      have hnot : (seq n : ℝ) ∉ ⋃ i : Fin k, Set.Icc (a i) (b i) := by
        simp only [mem_iUnion, not_exists]
        intro i hi
        by_cases hij : i = j
        · subst hij
          have : 0 < r / ((n : ℝ) + 2) := by positivity
          linarith [hi.1]
        · have hdist : dist (seq n : ℝ) (a j) < δa := by
            rw [Real.dist_eq]
            have hpos : 0 < r / ((n : ℝ) + 2) := by positivity
            have hle : r / ((n : ℝ) + 2) ≤ r := div_le_self hr.le (by linarith)
            have hlt : r < δa := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδa_pos)
            have : (seq n : ℝ) - a j = -(r / ((n : ℝ) + 2)) := by simp [seq]
            rw [this, abs_neg, abs_of_pos hpos]
            linarith
          have hcomp := hδa hdist
          simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, not_exists] at hcomp
          exact hcomp i hij hi
      exact congrArg Subtype.val (hu (seq n) hnot)
    have htend : Tendsto seq atTop (𝓝 ⟨a j, ha_mem⟩) := by
      rw [tendsto_subtype_rng]
      have h0 : Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.sub h0
    have hlim0 : Tendsto (fun n : ℕ => (u.1 (seq n) : ℝ)) atTop (𝓝 (u.1 ⟨a j, ha_mem⟩ : ℝ)) :=
      (continuous_subtype_val.comp u.1.continuous).continuousAt.tendsto.comp htend
    have hlim1 : Tendsto (fun n : ℕ => (seq n : ℝ)) atTop (𝓝 (u.1 ⟨a j, ha_mem⟩ : ℝ)) := by
      simpa [hfix_seq] using hlim0
    have hlim2 : Tendsto (fun n : ℕ => (seq n : ℝ)) atTop (𝓝 (a j)) :=
      continuous_subtype_val.continuousAt.tendsto.comp htend
    exact Subtype.ext (tendsto_nhds_unique hlim1 hlim2)
  have hfix_b : u.1 ⟨b j, hb_mem⟩ = ⟨b j, hb_mem⟩ := by
    let r : ℝ := min (1 - b j) (δb / 2)
    have hr : 0 < r := lt_min (by linarith [hb1 j]) (half_pos hδb_pos)
    let seq : ℕ → UnitIcc := fun n =>
      ⟨b j + r / ((n : ℝ) + 2),
        by
          have : 0 ≤ r / ((n : ℝ) + 2) := by positivity
          linarith [hb_mem.1],
        by
          have : r / ((n : ℝ) + 2) ≤ r := div_le_self hr.le (by linarith)
          linarith [min_le_left (1 - b j) (δb / 2)]⟩
    have hfix_seq : ∀ n : ℕ, (u.1 (seq n) : ℝ) = (seq n : ℝ) := by
      intro n
      have hnot : (seq n : ℝ) ∉ ⋃ i : Fin k, Set.Icc (a i) (b i) := by
        simp only [mem_iUnion, not_exists]
        intro i hi
        by_cases hij : i = j
        · subst hij
          have : 0 < r / ((n : ℝ) + 2) := by positivity
          linarith [hi.2]
        · have hdist : dist (seq n : ℝ) (b j) < δb := by
            rw [Real.dist_eq]
            have hpos : 0 < r / ((n : ℝ) + 2) := by positivity
            have hle : r / ((n : ℝ) + 2) ≤ r := div_le_self hr.le (by linarith)
            have hlt : r < δb := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδb_pos)
            have : (seq n : ℝ) - b j = r / ((n : ℝ) + 2) := by simp [seq]
            rw [this, abs_of_pos hpos]
            linarith
          have hcomp := hδb hdist
          simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, not_exists] at hcomp
          exact hcomp i hij hi
      exact congrArg Subtype.val (hu (seq n) hnot)
    have htend : Tendsto seq atTop (𝓝 ⟨b j, hb_mem⟩) := by
      rw [tendsto_subtype_rng]
      have h0 : Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.add h0
    have hlim0 : Tendsto (fun n : ℕ => (u.1 (seq n) : ℝ)) atTop (𝓝 (u.1 ⟨b j, hb_mem⟩ : ℝ)) :=
      (continuous_subtype_val.comp u.1.continuous).continuousAt.tendsto.comp htend
    have hlim1 : Tendsto (fun n : ℕ => (seq n : ℝ)) atTop (𝓝 (u.1 ⟨b j, hb_mem⟩ : ℝ)) := by
      simpa [hfix_seq] using hlim0
    have hlim2 : Tendsto (fun n : ℕ => (seq n : ℝ)) atTop (𝓝 (b j)) :=
      continuous_subtype_val.continuousAt.tendsto.comp htend
    exact Subtype.ext (tendsto_nhds_unique hlim1 hlim2)
  have hm := (HomeoIccSubgroup.strictMono u).monotone
  have h1 : (u.1 ⟨a j, ha_mem⟩ : ℝ) ≤ (u.1 x : ℝ) := hm hx.1
  have h2 : (u.1 x : ℝ) ≤ (u.1 ⟨b j, hb_mem⟩ : ℝ) := hm hx.2
  rw [hfix_a] at h1
  rw [hfix_b] at h2
  exact ⟨h1, h2⟩

/-- Restrict any `f : HomeoIccSubgroup` fixing `p` and `q` (`0 ≤ p < q ≤ 1`) to `[p, q]`,
acting as the identity outside `[p, q]`. -/
private noncomputable def restrictToIcc (f : HomeoIccSubgroup) {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1)
    (hfp : f.1 ⟨p, hp0, le_trans hpq.le hq1⟩ = ⟨p, hp0, le_trans hpq.le hq1⟩)
    (hfq : f.1 ⟨q, le_trans hp0 hpq.le, hq1⟩ = ⟨q, le_trans hp0 hpq.le, hq1⟩) :
    HomeoIccSubgroup := by
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, le_trans hpq.le hq1⟩
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hp0 hpq.le, hq1⟩
  have hf_maps : ∀ x : UnitIcc, x.1 ∈ Set.Icc p q → (f.1 x : ℝ) ∈ Set.Icc p q := by
    intro x hx
    have h1 : (f.1 ⟨p, hp_mem⟩ : ℝ) ≤ (f.1 x : ℝ) := (HomeoIccSubgroup.strictMono f).monotone hx.1
    have h2 : (f.1 x : ℝ) ≤ (f.1 ⟨q, hq_mem⟩ : ℝ) := (HomeoIccSubgroup.strictMono f).monotone hx.2
    rw [hfp] at h1; rw [hfq] at h2
    exact ⟨h1, h2⟩
  let gFun : ℝ → ℝ := fun x =>
    if x ≤ p then x
    else if x ≤ q then (f.1 (Set.projIcc (0 : ℝ) 1 (by norm_num) x) : ℝ)
    else x
  have hg_cont : ContinuousOn gFun (Set.Icc 0 1) := by
    have hc1 : Continuous (fun x : ℝ =>
        if x ≤ q then (f.1 (Set.projIcc (0 : ℝ) 1 (by norm_num) x) : ℝ) else x) := by
      refine Continuous.if_le
        (continuous_subtype_val.comp (f.1.continuous.comp continuous_projIcc))
        continuous_id continuous_id continuous_const ?_
      intro x hx; rw [hx]
      have hproj : Set.projIcc (0 : ℝ) 1 (by norm_num) q = ⟨q, hq_mem⟩ :=
        Set.projIcc_of_mem _ hq_mem
      rw [hproj, hfq]
    have hc2 : Continuous gFun := by
      refine Continuous.if_le continuous_id hc1 continuous_id continuous_const ?_
      intro x hx; rw [hx]; simp only [hpq.le, ↓reduceIte]
      have hproj : Set.projIcc (0 : ℝ) 1 (by norm_num) p = ⟨p, hp_mem⟩ :=
        Set.projIcc_of_mem _ hp_mem
      rw [hproj, hfp]
    exact hc2.continuousOn
  have hg_val_in : ∀ x : UnitIcc, x.1 ∈ Set.Icc p q → gFun x.1 = (f.1 x : ℝ) := by
    intro x hx
    dsimp [gFun]
    by_cases hxp : x.1 ≤ p
    · have hxeq : x.1 = p := le_antisymm hxp hx.1
      simp only [hxp, ↓reduceIte]
      have hxe : x = ⟨p, hp_mem⟩ := Subtype.ext hxeq
      rw [hxe, hfp]
    · simp only [hxp, hx.2, ↓reduceIte, Set.projIcc_of_mem _ x.2]
  have hg_val_out : ∀ x : ℝ, x ∉ Set.Icc p q → gFun x = x := by
    intro x hx
    dsimp [gFun]
    by_cases hxp : x ≤ p
    · simp [hxp]
    · push Not at hxp
      have hxq : ¬ x ≤ q := fun hle => hx ⟨hxp.le, hle⟩
      simp [not_le.mpr hxp, hxq]
  have hg_mono : StrictMonoOn gFun (Set.Icc 0 1) := by
    intro x hx y hy hxy
    by_cases hxm : x ∈ Set.Icc p q
    · rw [hg_val_in ⟨x, hx⟩ hxm]
      have hfx := hf_maps ⟨x, hx⟩ hxm
      by_cases hym : y ∈ Set.Icc p q
      · rw [hg_val_in ⟨y, hy⟩ hym]
        exact HomeoIccSubgroup.strictMono f (show (⟨x, hx⟩ : UnitIcc) < ⟨y, hy⟩ from hxy)
      · rw [hg_val_out y hym]
        have hqy : q < y := by
          by_contra hle; push Not at hle; exact hym ⟨le_trans hxm.1 hxy.le, hle⟩
        linarith [hfx.2]
    · rw [hg_val_out x hxm]
      by_cases hym : y ∈ Set.Icc p q
      · rw [hg_val_in ⟨y, hy⟩ hym]
        have hfy := hf_maps ⟨y, hy⟩ hym
        have hxp : x < p := by
          by_contra hle; push Not at hle; exact hxm ⟨hle, le_trans hxy.le hym.2⟩
        linarith [hfy.1]
      · rw [hg_val_out y hym]; exact hxy
  have hg0 : gFun 0 = 0 := by simp [gFun, hp0]
  have hg1 : gFun 1 = 1 := by
    dsimp [gFun]
    by_cases h1p : (1 : ℝ) ≤ p
    · simp [h1p]
    · by_cases h1q : (1 : ℝ) ≤ q
      · have hqeq : q = 1 := le_antisymm hq1 h1q
        simp only [h1p, h1q, ↓reduceIte]
        have hproj : Set.projIcc (0 : ℝ) 1 (by norm_num) 1 = ⟨q, hq_mem⟩ := by
          apply Subtype.ext; simp [Set.projIcc, hqeq]
        rw [hproj, hfq]
        exact hqeq
      · simp [h1p, h1q]
  exact HomeoIccSubgroup.mkOfStrictMono gFun hg_cont hg_mono hg0 hg1

private lemma restrictToIcc_apply_mem (f : HomeoIccSubgroup) {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1)
    (hfp : f.1 ⟨p, hp0, le_trans hpq.le hq1⟩ = ⟨p, hp0, le_trans hpq.le hq1⟩)
    (hfq : f.1 ⟨q, le_trans hp0 hpq.le, hq1⟩ = ⟨q, le_trans hp0 hpq.le, hq1⟩)
    {x : UnitIcc} (hx : x.1 ∈ Set.Icc p q) :
    (restrictToIcc f hp0 hpq hq1 hfp hfq).1 x = f.1 x := by
  apply Subtype.ext
  change (if x.1 ≤ p then x.1 else if x.1 ≤ q then
    (f.1 (Set.projIcc (0 : ℝ) 1 (by norm_num) x.1) : ℝ) else x.1) = (f.1 x : ℝ)
  by_cases hxp : x.1 ≤ p
  · have hxeq : x.1 = p := le_antisymm hxp hx.1
    simp only [hxp, ↓reduceIte]
    have hxe : x = ⟨p, hp0, le_trans hpq.le hq1⟩ := Subtype.ext hxeq
    rw [hxe, hfp]
  · simp only [hxp, hx.2, ↓reduceIte, Set.projIcc_of_mem _ x.2]

private lemma restrictToIcc_mem_supportedIn (f : HomeoIccSubgroup) {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1)
    (hfp : f.1 ⟨p, hp0, le_trans hpq.le hq1⟩ = ⟨p, hp0, le_trans hpq.le hq1⟩)
    (hfq : f.1 ⟨q, le_trans hp0 hpq.le, hq1⟩ = ⟨q, le_trans hp0 hpq.le, hq1⟩) :
    restrictToIcc f hp0 hpq hq1 hfp hfq ∈ SupportedIn (Set.Icc p q) := by
  intro x hx
  apply Subtype.ext
  change (if x.1 ≤ p then x.1 else if x.1 ≤ q then
    (f.1 (Set.projIcc (0 : ℝ) 1 (by norm_num) x.1) : ℝ) else x.1) = x.1
  by_cases hxp : x.1 ≤ p
  · simp [hxp]
  · push Not at hxp
    have hxq : ¬ x.1 ≤ q := fun hle => hx ⟨hxp.le, hle⟩
    simp [not_le.mpr hxp, hxq]

/-- Product of a list of elements with pairwise-disjoint supports. -/
lemma list_prod_mem_supportedIn {S : Set ℝ} {L : List HomeoIccSubgroup}
    (hL : ∀ u ∈ L, u ∈ SupportedIn S) : L.prod ∈ SupportedIn S := by
  induction L with
  | nil => exact (SupportedIn S).one_mem
  | cons u us ih =>
    simp only [List.prod_cons]
    exact (SupportedIn S).mul_mem (hL u (by simp)) (ih fun v hv => hL v (by simp [hv]))

/-- Evaluating a list product of elements supported on disjoint intervals. -/
lemma finRange_prod_apply_of_disjoint {k : ℕ} {a b : Fin k → ℝ}
    (ha0 : ∀ j, 0 < a j) (hab : ∀ j, a j ≤ b j) (hb1 : ∀ j, b j < 1)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j)))
    (f : Fin k → HomeoIccSubgroup)
    (hf : ∀ j, f j ∈ SupportedIn (Set.Icc (a j) (b j)))
    (j : Fin k) {x : UnitIcc} (hx : x.1 ∈ Set.Icc (a j) (b j)) :
    (((List.finRange k).map f).prod.1 x : UnitIcc) = (f j).1 x := by
  have haux : ∀ (l : List (Fin k)), l.Nodup →
      (∀ y : UnitIcc, y.1 ∈ Set.Icc (a j) (b j) →
        ((l.map f).prod.1 y : UnitIcc) = if j ∈ l then (f j).1 y else y) := by
    intro l
    induction l with
    | nil => intro _ y _; simp
    | cons i is ih =>
      intro hnod y hy
      rw [List.nodup_cons] at hnod
      simp only [List.map_cons, List.prod_cons]
      have hy_is := ih hnod.2 y hy
      by_cases hij : j = i
      · subst hij
        simp only [List.mem_cons, true_or, ↓reduceIte]
        simp only [hnod.1, ↓reduceIte] at hy_is
        change (f j).1 (((is.map f).prod).1 y) = (f j).1 y
        rw [hy_is]
      · have hmem : (j ∈ i :: is) ↔ j ∈ is := by simp [hij]
        simp only [hmem]
        change (f i).1 (((is.map f).prod).1 y) = _
        rw [hy_is]
        split_ifs with hjis
        · have hfy : ((f j).1 y : ℝ) ∈ Set.Icc (a j) (b j) :=
            supportedIn_Icc_mapsTo (hf j) (ha0 j) (hab j) (hb1 j) hy
          have hnot : ((f j).1 y : ℝ) ∉ Set.Icc (a i) (b i) :=
            Set.disjoint_left.mp (hdisj j i hij) hfy
          exact hf i _ hnot
        · have hnot : y.1 ∉ Set.Icc (a i) (b i) :=
            Set.disjoint_left.mp (hdisj j i hij) hy
          exact hf i y hnot
  have h := haux (List.finRange k) (List.nodup_finRange k) x hx
  simpa [List.mem_finRange] using h

end SupportSubgroup

section InfiniteGluingAndCommutator

/-- Glue a sequence `u : ∀ n, SupportedIn (⋃ j, [a j n, b j n])` on pairwise disjoint intervals
converging from the right to `α j` into a single `HomeoIccSubgroup`. -/
private noncomputable def glueIntervals
    {k : ℕ} {α β : Fin k → ℝ} {a b : Fin k → ℕ → ℝ}
    (hα0 : ∀ j, 0 < α j) (hαβ : ∀ j, α j < β j) (hβ1 : ∀ j, β j < 1)
    (hdisjM : ∀ i j : Fin k, i ≠ j → Disjoint (Set.Icc (α i) (β i)) (Set.Icc (α j) (β j)))
    (ha_gt : ∀ j n, α j < a j n) (hab : ∀ j n, a j n < b j n) (hb_lt : ∀ j n, b j n < β j)
    (hstep : ∀ j n, b j (n + 1) < a j n)
    (htend : ∀ j, Tendsto (b j) atTop (𝓝 (α j))) :
    (∀ n : ℕ, SupportedIn (⋃ j : Fin k, Set.Icc (a j n) (b j n))) →* HomeoIccSubgroup := by
  have hb_lt_a : ∀ j n₁ n₂, n₁ < n₂ → b j n₂ < a j n₁ := by
    intro j n₁ n₂ hlt
    induction n₂ with
    | zero => exact absurd hlt (Nat.not_lt_zero _)
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
      · exact lt_trans (lt_trans (hstep j m) (hab j m)) (ih h1)
      · exact hstep j n₁
  have hdisj_all : ∀ j₁ n₁ j₂ n₂, (j₁, n₁) ≠ (j₂, n₂) →
      Disjoint (Set.Icc (a j₁ n₁) (b j₁ n₁)) (Set.Icc (a j₂ n₂) (b j₂ n₂)) := by
    intro j₁ n₁ j₂ n₂ hne
    by_cases hj : j₁ = j₂
    · subst hj
      have hn : n₁ ≠ n₂ := fun h => hne (by rw [h])
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · linarith [hb_lt_a j₁ n₁ n₂ hlt, hx1.1, hx2.2]
      · linarith [hb_lt_a j₁ n₂ n₁ hgt, hx2.1, hx1.2]
    · exact Disjoint.mono
        (Set.Icc_subset_Icc (ha_gt j₁ n₁).le (hb_lt j₁ n₁).le)
        (Set.Icc_subset_Icc (ha_gt j₂ n₂).le (hb_lt j₂ n₂).le)
        (hdisjM j₁ j₂ hj)
  have hmaps : ∀ (n : ℕ) (u : SupportedIn (⋃ j : Fin k, Set.Icc (a j n) (b j n)))
      (j : Fin k) (x : UnitIcc), x.1 ∈ Set.Icc (a j n) (b j n) →
      (u.1.1 x : ℝ) ∈ Set.Icc (a j n) (b j n) := by
    intro n u j x hx
    exact supportedIn_iUnion_mapsTo
      (fun i => lt_trans (hα0 i) (ha_gt i n))
      (fun i => (hab i n).le)
      (fun i => lt_trans (hb_lt i n) (hβ1 i))
      (fun i₁ i₂ hne => hdisj_all i₁ n i₂ n (fun h => hne (Prod.mk.inj h).1))
      u.2 j hx
  let glueFun : (∀ n : ℕ, SupportedIn (⋃ j : Fin k, Set.Icc (a j n) (b j n))) → ℝ → ℝ :=
    fun u x =>
      if h : ∃ j : Fin k, ∃ n : ℕ, x ∈ Set.Icc (a j n) (b j n) then
        let n := h.choose_spec.choose
        have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans (hα0 h.choose).le (le_trans (ha_gt h.choose n).le h.choose_spec.choose_spec.1),
           le_trans h.choose_spec.choose_spec.2 (le_trans (hb_lt h.choose n).le (hβ1 h.choose).le)⟩
        ((u n).1.1 ⟨x, hx01⟩ : ℝ)
      else x
  have hglue_mem : ∀ u j n (x : UnitIcc), x.1 ∈ Set.Icc (a j n) (b j n) →
      glueFun u x.1 = ((u n).1.1 x : ℝ) := by
    intro u j n x hx
    have hex : ∃ j' : Fin k, ∃ n' : ℕ, x.1 ∈ Set.Icc (a j' n') (b j' n') := ⟨j, n, hx⟩
    dsimp [glueFun]
    simp only [hex, ↓reduceDIte]
    have huniq : (hex.choose, hex.choose_spec.choose) = (j, n) := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj_all _ _ _ _ hne) hex.choose_spec.choose_spec hx
    have hn : hex.choose_spec.choose = n := (Prod.mk.inj huniq).2
    subst hn
    rfl
  have hglue_notMem : ∀ u (x : ℝ), (∀ j n, x ∉ Set.Icc (a j n) (b j n)) →
      glueFun u x = x := by
    intro u x hx
    have hnex : ¬ ∃ j : Fin k, ∃ n : ℕ, x ∈ Set.Icc (a j n) (b j n) := by
      rintro ⟨j, n, hmem⟩; exact hx j n hmem
    dsimp [glueFun]
    simp only [hnex, ↓reduceDIte]
  have hglue_mono : ∀ u, StrictMonoOn (glueFun u) (Set.Icc 0 1) := by
    intro u x hx y hy hxy
    by_cases h1 : ∃ j₁ n₁, x ∈ Set.Icc (a j₁ n₁) (b j₁ n₁)
    · obtain ⟨j₁, n₁, hx1⟩ := h1
      rw [hglue_mem u j₁ n₁ ⟨x, hx⟩ hx1]
      have hux1 : ((u n₁).1.1 ⟨x, hx⟩ : ℝ) ∈ Set.Icc (a j₁ n₁) (b j₁ n₁) :=
        hmaps n₁ (u n₁) j₁ ⟨x, hx⟩ hx1
      by_cases h2 : ∃ j₂ n₂, y ∈ Set.Icc (a j₂ n₂) (b j₂ n₂)
      · obtain ⟨j₂, n₂, hy2⟩ := h2
        rw [hglue_mem u j₂ n₂ ⟨y, hy⟩ hy2]
        by_cases heq : (j₁, n₁) = (j₂, n₂)
        · have hn : n₁ = n₂ := (Prod.mk.inj heq).2
          subst hn
          exact HomeoIccSubgroup.strictMono (u n₁).1 (show (⟨x, hx⟩ : UnitIcc) < ⟨y, hy⟩ from hxy)
        · have huy2 : ((u n₂).1.1 ⟨y, hy⟩ : ℝ) ∈ Set.Icc (a j₂ n₂) (b j₂ n₂) :=
            hmaps n₂ (u n₂) j₂ ⟨y, hy⟩ hy2
          have hlt_int : b j₁ n₁ < a j₂ n₂ := by
            by_contra hnot
            push Not at hnot
            have hdisj := hdisj_all j₁ n₁ j₂ n₂ heq
            have hle : b j₂ n₂ < a j₁ n₁ := by
              by_contra hnot2
              push Not at hnot2
              have hmid : max (a j₁ n₁) (a j₂ n₂) ∈
                  Set.Icc (a j₁ n₁) (b j₁ n₁) ∩ Set.Icc (a j₂ n₂) (b j₂ n₂) := by
                refine ⟨⟨le_max_left _ _, max_le (hab j₁ n₁).le hnot⟩,
                  ⟨le_max_right _ _, max_le hnot2 (hab j₂ n₂).le⟩⟩
              exact Set.disjoint_left.mp hdisj hmid.1 hmid.2
            linarith [hx1.1, hy2.2]
          linarith [hux1.2, huy2.1]
      · push Not at h2
        rw [hglue_notMem u y h2]
        have hby : b j₁ n₁ < y := by
          by_contra hle; push Not at hle
          exact h2 j₁ n₁ ⟨le_trans hx1.1 hxy.le, hle⟩
        linarith [hux1.2]
    · push Not at h1
      rw [hglue_notMem u x h1]
      by_cases h2 : ∃ j₂ n₂, y ∈ Set.Icc (a j₂ n₂) (b j₂ n₂)
      · obtain ⟨j₂, n₂, hy2⟩ := h2
        rw [hglue_mem u j₂ n₂ ⟨y, hy⟩ hy2]
        have huy2 : ((u n₂).1.1 ⟨y, hy⟩ : ℝ) ∈ Set.Icc (a j₂ n₂) (b j₂ n₂) :=
          hmaps n₂ (u n₂) j₂ ⟨y, hy⟩ hy2
        have hxa : x < a j₂ n₂ := by
          by_contra hle; push Not at hle
          exact h1 j₂ n₂ ⟨hle, le_trans hxy.le hy2.2⟩
        linarith [huy2.1]
      · push Not at h2
        rw [hglue_notMem u y h2]
        exact hxy
  have hglue_cont : ∀ u, ContinuousOn (glueFun u) (Set.Icc 0 1) := by
    intro u
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    by_cases hacc : ∃ j : Fin k, x = α j
    · obtain ⟨j, rfl⟩ := hacc
      have hα_not : ∀ i n, α j ∉ Set.Icc (a i n) (b i n) := by
        intro i n hmem
        by_cases hij : i = j
        · subst hij; linarith [ha_gt i n, hmem.1]
        · exact Set.disjoint_left.mp (hdisjM j i (Ne.symm hij))
            ⟨le_refl _, (hαβ j).le⟩
            ⟨le_trans (ha_gt i n).le hmem.1, le_trans hmem.2 (hb_lt i n).le⟩
      rw [hglue_notMem u (α j) hα_not]
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (htend j) ε hε)
      have hN₀_lt : b j N₀ < α j + ε := by
        have h := hN₀ N₀ (le_refl N₀)
        rw [Real.dist_eq, abs_lt] at h
        linarith
      have hcl_other : IsClosed (⋃ i ∈ ({j}ᶜ : Set (Fin k)), Set.Icc (α i) (β i)) :=
        (Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_Icc
      have hnot_other : α j ∉ ⋃ i ∈ ({j}ᶜ : Set (Fin k)), Set.Icc (α i) (β i) := by
        simp only [mem_iUnion, mem_compl_iff, mem_singleton_iff, not_exists]
        intro i hij hm
        exact Set.disjoint_left.mp (hdisjM j i (Ne.symm hij)) ⟨le_refl _, (hαβ j).le⟩ hm
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.isOpen_iff.mp hcl_other.isOpen_compl (α j) hnot_other
      let δ : ℝ := min ε (min δ₁ (a j N₀ - α j))
      have hδ_pos : 0 < δ := lt_min hε (lt_min hδ₁_pos (by linarith [ha_gt j N₀]))
      refine ⟨δ, hδ_pos, fun y hy hdist => ?_⟩
      by_cases hy_mem : ∃ i n, y ∈ Set.Icc (a i n) (b i n)
      · obtain ⟨i, n, hyn⟩ := hy_mem
        have hij : i = j := by
          by_contra hne
          have hd : dist y (α j) < δ₁ :=
            lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
          have hc := hδ₁ hd
          simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, not_exists] at hc
          exact hc i hne ⟨le_trans (ha_gt i n).le hyn.1, le_trans hyn.2 (hb_lt i n).le⟩
        rw [hij] at hyn
        have hn_gt : N₀ < n := by
          by_contra hle
          push Not at hle
          have hy_lt : y < a j N₀ := by
            have hd : |y - α j| < a j N₀ - α j := by
              rw [← Real.dist_eq]
              exact lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
            linarith [(abs_lt.mp hd).2]
          rcases eq_or_lt_of_le hle with rfl | hlt
          · linarith [hyn.1]
          · linarith [hb_lt_a j n N₀ hlt, hab j N₀, hyn.1]
        rw [hglue_mem u j n ⟨y, hy⟩ hyn]
        have huy : ((u n).1.1 ⟨y, hy⟩ : ℝ) ∈ Set.Icc (a j n) (b j n) :=
          hmaps n (u n) j ⟨y, hy⟩ hyn
        have hbn : b j n < α j + ε :=
          lt_trans (lt_trans (hb_lt_a j N₀ n hn_gt) (hab j N₀)) hN₀_lt
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [huy.1, ha_gt j n], by linarith [huy.2, hbn]⟩
      · push Not at hy_mem
        rw [hglue_notMem u y hy_mem]
        exact lt_of_lt_of_le hdist (min_le_left _ _)
    · push Not at hacc
      have hN_ex : ∀ j : Fin k, ∃ N : ℕ, ∃ δj > 0, ∀ y, |y - x| < δj →
          ∀ n ≥ N, y ∉ Set.Icc (a j n) (b j n) := by
        intro j
        rcases lt_or_gt_of_ne (hacc j) with hlt | hgt
        · refine ⟨0, α j - x, by linarith, fun y hy n _ hmem => ?_⟩
          have : y < α j := by linarith [(abs_lt.mp hy).2]
          linarith [ha_gt j n, hmem.1]
        · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (htend j) ((x - α j) / 2) (by linarith)
          refine ⟨N, (x - α j) / 2, by linarith, fun y hy n hn hmem => ?_⟩
          have hb_lt_mid : b j n < (x + α j) / 2 := by
            have h := hN n hn
            rw [Real.dist_eq, abs_lt] at h
            linarith
          have hy_gt : (x + α j) / 2 < y := by linarith [(abs_lt.mp hy).1]
          linarith [hmem.2]
      choose N_of δ_of hδ_of_pos hδ_of using hN_ex
      let Nmax : ℕ := Finset.univ.sup N_of
      let δ_tail : ℝ := if hk : k = 0 then 1 else
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩) δ_of
      have hδ_tail_pos : 0 < δ_tail := by
        dsimp [δ_tail]
        split_ifs with hk
        · norm_num
        · rw [Finset.lt_inf'_iff]; intro j _; exact hδ_of_pos j
      have htail : ∀ y, |y - x| < δ_tail → ∀ j : Fin k, ∀ n ≥ Nmax,
          y ∉ Set.Icc (a j n) (b j n) := by
        intro y hy j n hn
        have hle_δ : δ_tail ≤ δ_of j := by
          dsimp [δ_tail]
          have hne0 : k ≠ 0 := by intro hk; subst hk; exact j.elim0
          simp only [hne0, ↓reduceDIte]
          exact Finset.inf'_le _ (Finset.mem_univ j)
        exact hδ_of j y (lt_of_lt_of_le hy hle_δ) n (le_trans (Finset.le_sup (Finset.mem_univ j)) hn)
      by_cases hx_in : ∃ j : Fin k, ∃ n : ℕ, x ∈ Set.Icc (a j n) (b j n)
      · obtain ⟨j₀, n₀, hxn₀⟩ := hx_in
        let S_other : Set ℝ := ⋃ (p : Fin k × Fin (Nmax + 1)) (_ : (p.1, p.2.1) ≠ (j₀, n₀)),
          Set.Icc (a p.1 p.2.1) (b p.1 p.2.1)
        have hS_closed : IsClosed S_other :=
          isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_Icc
        have hx_not_S : x ∉ S_other := by
          simp only [S_other, mem_iUnion, not_exists]
          intro p hp hmem
          exact Set.disjoint_left.mp (hdisj_all p.1 p.2.1 j₀ n₀ hp) hmem hxn₀
        obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp hS_closed.isOpen_compl x hx_not_S
        have hcont_un : ContinuousAt (fun y : UnitIcc => ((u n₀).1.1 y : ℝ)) ⟨x, hx⟩ :=
          (continuous_subtype_val.comp (u n₀).1.1.continuous).continuousAt
        obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.continuousAt_iff.mp hcont_un ε hε
        let δ : ℝ := min δ_tail (min δ₂ δ₃)
        have hδ_pos : 0 < δ := lt_min hδ_tail_pos (lt_min hδ₂_pos hδ₃_pos)
        refine ⟨δ, hδ_pos, fun y hy hdist => ?_⟩
        have hEq_y : glueFun u y = ((u n₀).1.1 ⟨y, hy⟩ : ℝ) := by
          by_cases hy_mem : ∃ i m, y ∈ Set.Icc (a i m) (b i m)
          · obtain ⟨i, m, hym⟩ := hy_mem
            have him : (i, m) = (j₀, n₀) := by
              by_contra hne
              by_cases hm_lt : m < Nmax + 1
              · have hd2 : dist y x < δ₂ :=
                  lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
                have hc := hδ₂ hd2
                simp only [S_other, mem_compl_iff, mem_iUnion, not_exists] at hc
                exact hc ⟨i, ⟨m, hm_lt⟩⟩ hne hym
              · push Not at hm_lt
                have hd1 : |y - x| < δ_tail := by
                  rw [← Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_left _ _)
                exact htail y hd1 i m (Nat.le_of_succ_le hm_lt) hym
            have hm : m = n₀ := (Prod.mk.inj him).2
            subst hm
            exact hglue_mem u i m ⟨y, hy⟩ hym
          · push Not at hy_mem
            rw [hglue_notMem u y hy_mem]
            have hnot_n0 : y ∉ ⋃ i : Fin k, Set.Icc (a i n₀) (b i n₀) := by
              simp only [mem_iUnion, not_exists]; intro i; exact hy_mem i n₀
            exact (congrArg Subtype.val ((u n₀).2 ⟨y, hy⟩ hnot_n0)).symm
        rw [hEq_y, hglue_mem u j₀ n₀ ⟨x, hx⟩ hxn₀]
        have hd3 : dist (⟨y, hy⟩ : UnitIcc) ⟨x, hx⟩ < δ₃ := by
          rw [Subtype.dist_eq]
          exact lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
        exact hδ₃ hd3
      · push Not at hx_in
        let S_all : Set ℝ := ⋃ (p : Fin k × Fin (Nmax + 1)), Set.Icc (a p.1 p.2.1) (b p.1 p.2.1)
        have hS_closed : IsClosed S_all := isClosed_iUnion_of_finite fun _ => isClosed_Icc
        have hx_not_S : x ∉ S_all := by
          simp only [S_all, mem_iUnion, not_exists]
          intro p; exact hx_in p.1 p.2.1
        obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp hS_closed.isOpen_compl x hx_not_S
        let δ : ℝ := min ε (min δ_tail δ₂)
        have hδ_pos : 0 < δ := lt_min hε (lt_min hδ_tail_pos hδ₂_pos)
        refine ⟨δ, hδ_pos, fun y hy hdist => ?_⟩
        have hy_not : ∀ i m, y ∉ Set.Icc (a i m) (b i m) := by
          intro i m hym
          by_cases hm_lt : m < Nmax + 1
          · have hd2 : dist y x < δ₂ :=
              lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
            have hc := hδ₂ hd2
            simp only [S_all, mem_compl_iff, mem_iUnion, not_exists] at hc
            exact hc ⟨i, ⟨m, hm_lt⟩⟩ hym
          · push Not at hm_lt
            have hd1 : |y - x| < δ_tail := by
              rw [← Real.dist_eq]
              exact lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
            exact htail y hd1 i m (Nat.le_of_succ_le hm_lt) hym
        rw [hglue_notMem u y hy_not, hglue_notMem u x hx_in]
        exact lt_of_lt_of_le hdist (min_le_left _ _)
  have hglue0 : ∀ u, glueFun u 0 = 0 := fun u =>
    hglue_notMem u 0 fun j n h => by linarith [hα0 j, ha_gt j n, h.1]
  have hglue1 : ∀ u, glueFun u 1 = 1 := fun u =>
    hglue_notMem u 1 fun j n h => by linarith [hβ1 j, hb_lt j n, h.2]
  refine
    { toFun := fun u =>
        HomeoIccSubgroup.mkOfStrictMono (glueFun u) (hglue_cont u) (hglue_mono u)
          (hglue0 u) (hglue1 u)
      map_one' := by
        apply Subtype.ext; ext x
        change glueFun 1 x.1 = x.1
        by_cases hx : ∃ j n, x.1 ∈ Set.Icc (a j n) (b j n)
        · obtain ⟨j, n, hxn⟩ := hx
          rw [hglue_mem 1 j n x hxn]; rfl
        · push Not at hx; exact hglue_notMem 1 x.1 hx
      map_mul' := fun u v => by
        apply Subtype.ext; ext x
        change glueFun (u * v) x.1 = glueFun u (glueFun v x.1)
        by_cases hx : ∃ j n, x.1 ∈ Set.Icc (a j n) (b j n)
        · obtain ⟨j, n, hxn⟩ := hx
          rw [hglue_mem (u * v) j n x hxn, hglue_mem v j n x hxn]
          have hvn : ((v n).1.1 x : ℝ) ∈ Set.Icc (a j n) (b j n) := hmaps n (v n) j x hxn
          rw [hglue_mem u j n ((v n).1.1 x) hvn]; rfl
        · push Not at hx
          rw [hglue_notMem (u * v) x.1 hx, hglue_notMem v x.1 hx, hglue_notMem u x.1 hx] }

private lemma glueIntervals_apply_mem
    {k : ℕ} {α β : Fin k → ℝ} {a b : Fin k → ℕ → ℝ}
    (hα0 : ∀ j, 0 < α j) (hαβ : ∀ j, α j < β j) (hβ1 : ∀ j, β j < 1)
    (hdisjM : ∀ i j : Fin k, i ≠ j → Disjoint (Set.Icc (α i) (β i)) (Set.Icc (α j) (β j)))
    (ha_gt : ∀ j n, α j < a j n) (hab : ∀ j n, a j n < b j n) (hb_lt : ∀ j n, b j n < β j)
    (hstep : ∀ j n, b j (n + 1) < a j n)
    (htend : ∀ j, Tendsto (b j) atTop (𝓝 (α j)))
    (u : ∀ n : ℕ, SupportedIn (⋃ j : Fin k, Set.Icc (a j n) (b j n)))
    (j : Fin k) (n : ℕ) (x : UnitIcc) (hx : x.1 ∈ Set.Icc (a j n) (b j n)) :
    (glueIntervals hα0 hαβ hβ1 hdisjM ha_gt hab hb_lt hstep htend u).1 x = (u n).1.1 x := by
  apply Subtype.ext
  change (if h : ∃ j' : Fin k, ∃ n' : ℕ, x.1 ∈ Set.Icc (a j' n') (b j' n') then _ else _) = _
  have hex : ∃ j' : Fin k, ∃ n' : ℕ, x.1 ∈ Set.Icc (a j' n') (b j' n') := ⟨j, n, hx⟩
  simp only [hex, ↓reduceDIte]
  have hb_lt_a : ∀ i n₁ n₂, n₁ < n₂ → b i n₂ < a i n₁ := by
    intro i n₁ n₂ hlt
    induction n₂ with
    | zero => exact absurd hlt (Nat.not_lt_zero _)
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
      · exact lt_trans (lt_trans (hstep i m) (hab i m)) (ih h1)
      · exact hstep i n₁
  have huniq_n : ∀ j' n', x.1 ∈ Set.Icc (a j' n') (b j' n') → n' = n := by
    intro j' n' hm
    have hj : j' = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisjM j' j hne)
        ⟨le_trans (ha_gt _ _).le hm.1, le_trans hm.2 (hb_lt _ _).le⟩
        ⟨le_trans (ha_gt _ _).le hx.1, le_trans hx.2 (hb_lt _ _).le⟩
    subst hj
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · linarith [hb_lt_a j' n' n hlt, hm.1, hx.2]
    · linarith [hb_lt_a j' n n' hgt, hx.1, hm.2]
  have hn : hex.choose_spec.choose = n := huniq_n hex.choose hex.choose_spec.choose hex.choose_spec.choose_spec
  subst hn
  rfl

private lemma glueIntervals_apply_notMem
    {k : ℕ} {α β : Fin k → ℝ} {a b : Fin k → ℕ → ℝ}
    (hα0 : ∀ j, 0 < α j) (hαβ : ∀ j, α j < β j) (hβ1 : ∀ j, β j < 1)
    (hdisjM : ∀ i j : Fin k, i ≠ j → Disjoint (Set.Icc (α i) (β i)) (Set.Icc (α j) (β j)))
    (ha_gt : ∀ j n, α j < a j n) (hab : ∀ j n, a j n < b j n) (hb_lt : ∀ j n, b j n < β j)
    (hstep : ∀ j n, b j (n + 1) < a j n)
    (htend : ∀ j, Tendsto (b j) atTop (𝓝 (α j)))
    (u : ∀ n : ℕ, SupportedIn (⋃ j : Fin k, Set.Icc (a j n) (b j n)))
    (x : UnitIcc) (hx : ∀ j n, x.1 ∉ Set.Icc (a j n) (b j n)) :
    (glueIntervals hα0 hαβ hβ1 hdisjM ha_gt hab hb_lt hstep htend u).1 x = x := by
  apply Subtype.ext
  change (if h : ∃ j' : Fin k, ∃ n' : ℕ, x.1 ∈ Set.Icc (a j' n') (b j' n') then _ else _) = _
  have hnex : ¬ ∃ j' : Fin k, ∃ n' : ℕ, x.1 ∈ Set.Icc (a j' n') (b j' n') := by
    rintro ⟨j, n, h⟩; exact hx j n h
  simp only [hnex, ↓reduceDIte]

/-- **1D Anderson Shift Trick**: Any `f ∈ SupportedIn (Icc p' q')` supported in the middle third
of `[p, q] ⊂ (0, 1)` is a single commutator `f = k * s * k⁻¹ * s⁻¹` with
`k, s ∈ SupportedIn (Icc p q)`. -/
private theorem commutator_of_supported_middle_third
    {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1)
    {f : HomeoIccSubgroup}
    (hf : f ∈ SupportedIn (Set.Icc (p + (q - p) / 3) (p + 2 * (q - p) / 3))) :
    ∃ k s : HomeoIccSubgroup,
      k ∈ SupportedIn (Set.Icc p q) ∧ s ∈ SupportedIn (Set.Icc p q) ∧
      f = k * s * k⁻¹ * s⁻¹ := by
  let p' : ℝ := p + (q - p) / 3
  let q' : ℝ := p + 2 * (q - p) / 3
  let m₂ : ℝ := p + 5 * (q - p) / 6
  have hp_lt_p' : p < p' := by dsimp [p']; linarith
  have hp'_lt_q' : p' < q' := by dsimp [p', q']; linarith
  have hq'_lt_m₂ : q' < m₂ := by dsimp [q', m₂]; linarith
  have hm₂_lt_q : m₂ < q := by dsimp [m₂]; linarith
  let s : HomeoIccSubgroup :=
    pwl2 p p' m₂ q hp0.le hp_lt_p' (lt_trans hp'_lt_q' (lt_trans hq'_lt_m₂ hm₂_lt_q))
      (lt_trans hp_lt_p' (lt_trans hp'_lt_q' hq'_lt_m₂)) hm₂_lt_q hq1.le
  have hs_supp : s ∈ SupportedIn (Set.Icc p q) := pwl2_mem_supportedIn _ _ _ _ _ _
  have hs_gt : ∀ x : UnitIcc, p < x.1 → x.1 < q → x.1 < (s.1 x : ℝ) := fun x h1 h2 =>
    pwl2Fun_gt_self hp_lt_p' (lt_trans hp'_lt_q' (lt_trans hq'_lt_m₂ hm₂_lt_q))
      (lt_trans hp'_lt_q' hq'_lt_m₂) hm₂_lt_q h1 h2
  have hs_maps_Ioo : ∀ x : UnitIcc, p < x.1 → x.1 < q → p < (s.1 x : ℝ) ∧ (s.1 x : ℝ) < q := by
    intro x h1 h2
    have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hq1.le⟩
    have hfix_q := supportedIn_Icc_fixes_right hs_supp hq_mem hq1
    have hlt_q : (s.1 x : ℝ) < (s.1 ⟨q, hq_mem⟩ : ℝ) :=
      HomeoIccSubgroup.strictMono s (show x < ⟨q, hq_mem⟩ from h2)
    rw [hfix_q] at hlt_q
    exact ⟨lt_trans h1 (hs_gt x h1 h2), hlt_q⟩
  have hp'_mem : p' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hq'_mem : q' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let l : ℕ → ℝ := fun n => ((s ^ n).1 ⟨p', hp'_mem⟩ : ℝ)
  let r : ℕ → ℝ := fun n => ((s ^ n).1 ⟨q', hq'_mem⟩ : ℝ)
  have hl_in : ∀ n, p < l n ∧ l n < q := by
    intro n
    induction n with
    | zero => exact ⟨hp_lt_p', lt_trans hp'_lt_q' (lt_trans hq'_lt_m₂ hm₂_lt_q)⟩
    | succ m ih =>
      have hEq : (s ^ (m + 1)).1 ⟨p', hp'_mem⟩ = s.1 ((s ^ m).1 ⟨p', hp'_mem⟩) := by
        rw [pow_succ']; rfl
      change p < ((s ^ (m + 1)).1 ⟨p', hp'_mem⟩ : ℝ) ∧ ((s ^ (m + 1)).1 ⟨p', hp'_mem⟩ : ℝ) < q
      rw [hEq]
      exact hs_maps_Ioo _ ih.1 ih.2
  have hr_in : ∀ n, p < r n ∧ r n < q := by
    intro n
    induction n with
    | zero => exact ⟨lt_trans hp_lt_p' hp'_lt_q', lt_trans hq'_lt_m₂ hm₂_lt_q⟩
    | succ m ih =>
      have hEq : (s ^ (m + 1)).1 ⟨q', hq'_mem⟩ = s.1 ((s ^ m).1 ⟨q', hq'_mem⟩) := by
        rw [pow_succ']; rfl
      change p < ((s ^ (m + 1)).1 ⟨q', hq'_mem⟩ : ℝ) ∧ ((s ^ (m + 1)).1 ⟨q', hq'_mem⟩ : ℝ) < q
      rw [hEq]
      exact hs_maps_Ioo _ ih.1 ih.2
  have hlr : ∀ n, l n < r n := fun n =>
    HomeoIccSubgroup.strictMono (s ^ n) (show (⟨p', hp'_mem⟩ : UnitIcc) < ⟨q', hq'_mem⟩ from hp'_lt_q')
  have hstep_lr : ∀ n, r n < l (n + 1) := by
    intro n
    have hsp' : (s.1 ⟨p', hp'_mem⟩ : ℝ) = m₂ := pwl2Fun_mid hp_lt_p'
    have hlt0 : (⟨q', hq'_mem⟩ : UnitIcc) < s.1 ⟨p', hp'_mem⟩ := by
      change q' < (s.1 ⟨p', hp'_mem⟩ : ℝ); rw [hsp']; exact hq'_lt_m₂
    have hEq : (s ^ (n + 1)).1 ⟨p', hp'_mem⟩ = (s ^ n).1 (s.1 ⟨p', hp'_mem⟩) := by
      rw [pow_succ]; rfl
    change ((s ^ n).1 ⟨q', hq'_mem⟩ : ℝ) < ((s ^ (n + 1)).1 ⟨p', hp'_mem⟩ : ℝ)
    rw [hEq]
    exact HomeoIccSubgroup.strictMono (s ^ n) hlt0
  have hr0_lt_lsucc : ∀ n, r 0 < l (n + 1) := by
    intro n
    induction n with
    | zero => exact hstep_lr 0
    | succ m ih => exact lt_trans ih (lt_trans (hlr (m + 1)) (hstep_lr (m + 1)))
  have hl_mono : Monotone l :=
    monotone_nat_of_le_succ fun n => (lt_trans (hlr n) (hstep_lr n)).le
  have hl_bdd : BddAbove (Set.range l) := ⟨q, by rintro _ ⟨n, rfl⟩; exact (hl_in n).2.le⟩
  have hl_tend : Tendsto l atTop (𝓝 (⨆ n, l n)) := tendsto_atTop_ciSup hl_mono hl_bdd
  have hL_eq : (⨆ n, l n) = q := by
    set L := ⨆ n, l n
    have hpL : p < L := lt_of_lt_of_le (hl_in 0).1 (le_ciSup hl_bdd 0)
    have hLq : L ≤ q := ciSup_le fun n => (hl_in n).2.le
    have hL_mem : L ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hlim_s : Tendsto (fun n => (s.1 ((s ^ n).1 ⟨p', hp'_mem⟩) : ℝ)) atTop
        (𝓝 (s.1 ⟨L, hL_mem⟩ : ℝ)) := by
      have ht : Tendsto (fun n => (s ^ n).1 ⟨p', hp'_mem⟩) atTop (𝓝 ⟨L, hL_mem⟩) := by
        rw [tendsto_subtype_rng]; exact hl_tend
      exact (continuous_subtype_val.comp s.1.continuous).continuousAt.tendsto.comp ht
    have hlim_shift : Tendsto (fun n => (s.1 ((s ^ n).1 ⟨p', hp'_mem⟩) : ℝ)) atTop (𝓝 L) := by
      have hEq : (fun n => (s.1 ((s ^ n).1 ⟨p', hp'_mem⟩) : ℝ)) = fun n => l (n + 1) := by
        funext n; change (s.1 ((s ^ n).1 ⟨p', hp'_mem⟩) : ℝ) = ((s ^ (n + 1)).1 ⟨p', hp'_mem⟩ : ℝ)
        rw [pow_succ']; rfl
      rw [hEq]
      exact hl_tend.comp (tendsto_add_atTop_nat 1)
    have hsL : (s.1 ⟨L, hL_mem⟩ : ℝ) = L := tendsto_nhds_unique hlim_s hlim_shift
    rcases eq_or_lt_of_le hLq with hEq | hlt
    · exact hEq
    · exfalso; linarith [hs_gt ⟨L, hL_mem⟩ hpL hlt]
  have hl_tend_q : Tendsto l atTop (𝓝 q) := hL_eq ▸ hl_tend
  -- Reverse via `revConj` so `1 - r n < 1 - l n` converges to `1 - q` from the right.
  let α : Fin 1 → ℝ := fun _ => 1 - q
  let β : Fin 1 → ℝ := fun _ => 1 - p
  let a : Fin 1 → ℕ → ℝ := fun _ n => 1 - r n
  let b : Fin 1 → ℕ → ℝ := fun _ n => 1 - l n
  have hα0 : ∀ j, 0 < α j := fun _ => by dsimp [α]; linarith
  have hαβ : ∀ j, α j < β j := fun _ => by dsimp [α, β]; linarith
  have hβ1 : ∀ j, β j < 1 := fun _ => by dsimp [β]; linarith
  have hdisjM : ∀ i j : Fin 1, i ≠ j → Disjoint (Set.Icc (α i) (β i)) (Set.Icc (α j) (β j)) :=
    fun i j hij => absurd (Subsingleton.elim i j) hij
  have ha_gt : ∀ j n, α j < a j n := fun _ n => by dsimp [α, a]; linarith [(hr_in n).2]
  have hab : ∀ j n, a j n < b j n := fun _ n => by dsimp [a, b]; linarith [hlr n]
  have hb_lt : ∀ j n, b j n < β j := fun _ n => by dsimp [b, β]; linarith [(hl_in n).1]
  have hstep' : ∀ j n, b j (n + 1) < a j n := fun _ n => by dsimp [a, b]; linarith [hstep_lr n]
  have htend' : ∀ j, Tendsto (b j) atTop (𝓝 (α j)) := fun _ => by
    simpa [b, α] using tendsto_const_nhds.sub hl_tend_q
  let fn : ∀ n : ℕ, SupportedIn (⋃ j : Fin 1, Set.Icc (a j n) (b j n)) := fun n =>
    ⟨HomeoIccSubgroup.revConj (s ^ n * f * (s ^ n)⁻¹), by
      intro x hx
      have hx' : x.1 ∉ Set.Icc (1 - r n) (1 - l n) := by
        intro hm; exact hx (Set.mem_iUnion.mpr ⟨0, hm⟩)
      have hrev_not : (HomeoIccSubgroup.revHomeo x : ℝ) ∉ Set.Icc (l n) (r n) := by
        intro hm; apply hx'
        rw [HomeoIccSubgroup.revHomeo_val] at hm
        exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
      have hsn_not : (((s ^ n)⁻¹).1 (HomeoIccSubgroup.revHomeo x) : ℝ) ∉ Set.Icc p' q' := by
        intro hm
        apply hrev_not
        have hm1 : (⟨p', hp'_mem⟩ : UnitIcc) ≤ ((s ^ n)⁻¹).1 (HomeoIccSubgroup.revHomeo x) := hm.1
        have hm2 : ((s ^ n)⁻¹).1 (HomeoIccSubgroup.revHomeo x) ≤ ⟨q', hq'_mem⟩ := hm.2
        have h1 := (HomeoIccSubgroup.strictMono (s ^ n)).monotone hm1
        have h2 := (HomeoIccSubgroup.strictMono (s ^ n)).monotone hm2
        have hcancel : (s ^ n).1 (((s ^ n)⁻¹).1 (HomeoIccSubgroup.revHomeo x)) =
            HomeoIccSubgroup.revHomeo x := by
          change ((s ^ n * (s ^ n)⁻¹).1 (HomeoIccSubgroup.revHomeo x)) = _
          rw [mul_inv_cancel]; rfl
        rw [hcancel] at h1 h2
        exact ⟨h1, h2⟩
      apply Subtype.ext
      rw [HomeoIccSubgroup.revConj_apply]
      change 1 - ((s ^ n).1 (f.1 (((s ^ n)⁻¹).1 (HomeoIccSubgroup.revHomeo x))) : ℝ) = x.1
      rw [hf _ hsn_not]
      have hcancel : (s ^ n).1 (((s ^ n)⁻¹).1 (HomeoIccSubgroup.revHomeo x)) =
          HomeoIccSubgroup.revHomeo x := by
        change ((s ^ n * (s ^ n)⁻¹).1 (HomeoIccSubgroup.revHomeo x)) = _
        rw [mul_inv_cancel]; rfl
      rw [hcancel, HomeoIccSubgroup.revHomeo_val]
      ring⟩
  let k_rev : HomeoIccSubgroup :=
    glueIntervals hα0 hαβ hβ1 hdisjM ha_gt hab hb_lt hstep' htend' fn
  let k : HomeoIccSubgroup := HomeoIccSubgroup.revConj k_rev
  have hk_apply_mem : ∀ n (x : UnitIcc), x.1 ∈ Set.Icc (l n) (r n) →
      k.1 x = (s ^ n * f * (s ^ n)⁻¹).1 x := by
    intro n x hx
    have hrx : (HomeoIccSubgroup.revHomeo x : ℝ) ∈ Set.Icc (a 0 n) (b 0 n) := by
      rw [HomeoIccSubgroup.revHomeo_val]
      dsimp [a, b]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1 := glueIntervals_apply_mem hα0 hαβ hβ1 hdisjM ha_gt hab hb_lt hstep' htend' fn
      0 n (HomeoIccSubgroup.revHomeo x) hrx
    apply Subtype.ext
    rw [HomeoIccSubgroup.revConj_apply, h1]
    change (1 : ℝ) - ((HomeoIccSubgroup.revConj (s ^ n * f * (s ^ n)⁻¹)).1
      (HomeoIccSubgroup.revHomeo x) : ℝ) = _
    rw [HomeoIccSubgroup.revConj_apply]
    have hr : HomeoIccSubgroup.revHomeo (HomeoIccSubgroup.revHomeo x) = x :=
      Subtype.ext (by simp [HomeoIccSubgroup.revHomeo_val])
    rw [hr]; ring
  have hk_apply_notMem : ∀ (x : UnitIcc), (∀ n, x.1 ∉ Set.Icc (l n) (r n)) → k.1 x = x := by
    intro x hx
    have hrx : ∀ j n, (HomeoIccSubgroup.revHomeo x : ℝ) ∉ Set.Icc (a j n) (b j n) := by
      intro _ n hm
      apply hx n
      rw [HomeoIccSubgroup.revHomeo_val] at hm
      dsimp [a, b] at hm
      exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
    have h1 := glueIntervals_apply_notMem hα0 hαβ hβ1 hdisjM ha_gt hab hb_lt hstep' htend' fn
      (HomeoIccSubgroup.revHomeo x) hrx
    apply Subtype.ext
    rw [HomeoIccSubgroup.revConj_apply, h1, HomeoIccSubgroup.revHomeo_val]
    ring
  have hk_supp : k ∈ SupportedIn (Set.Icc p q) := by
    intro x hx
    exact hk_apply_notMem x fun n hmem =>
      hx ⟨le_trans (hl_in n).1.le hmem.1, le_trans hmem.2 (hr_in n).2.le⟩
  refine ⟨k, s, hk_supp, hs_supp, ?_⟩
  have hcomm : f * s * k = k * s := by
    apply Subtype.ext; ext x
    change (f.1 (s.1 (k.1 x)) : ℝ) = (k.1 (s.1 x) : ℝ)
    by_cases hx : ∃ n : ℕ, x.1 ∈ Set.Icc (l n) (r n)
    · obtain ⟨n, hxn⟩ := hx
      have hsx : (s.1 x : ℝ) ∈ Set.Icc (l (n + 1)) (r (n + 1)) := by
        have h1 : (s.1 ((s ^ n).1 ⟨p', hp'_mem⟩) : ℝ) ≤ (s.1 x : ℝ) :=
          (HomeoIccSubgroup.strictMono s).monotone (show (s ^ n).1 ⟨p', hp'_mem⟩ ≤ x from hxn.1)
        have h2 : (s.1 x : ℝ) ≤ (s.1 ((s ^ n).1 ⟨q', hq'_mem⟩) : ℝ) :=
          (HomeoIccSubgroup.strictMono s).monotone (show x ≤ (s ^ n).1 ⟨q', hq'_mem⟩ from hxn.2)
        have hl1 : (s.1 ((s ^ n).1 ⟨p', hp'_mem⟩) : ℝ) = l (n + 1) := by
          change (s.1 ((s ^ n).1 ⟨p', hp'_mem⟩) : ℝ) = ((s ^ (n + 1)).1 ⟨p', hp'_mem⟩ : ℝ)
          rw [pow_succ']; rfl
        have hr1 : (s.1 ((s ^ n).1 ⟨q', hq'_mem⟩) : ℝ) = r (n + 1) := by
          change (s.1 ((s ^ n).1 ⟨q', hq'_mem⟩) : ℝ) = ((s ^ (n + 1)).1 ⟨q', hq'_mem⟩ : ℝ)
          rw [pow_succ']; rfl
        rw [hl1] at h1; rw [hr1] at h2
        exact ⟨h1, h2⟩
      rw [hk_apply_mem n x hxn, hk_apply_mem (n + 1) (s.1 x) hsx]
      have hconj_id : s * (s ^ n * f * (s ^ n)⁻¹) = (s ^ (n + 1) * f * (s ^ (n + 1))⁻¹) * s := by
        have hpow1 : s ^ (n + 1) = s * s ^ n := pow_succ' s n
        have hpow2 : s ^ (n + 1) = s ^ n * s := pow_succ s n
        have hcomm_sn : Commute s (s ^ n) := Commute.pow_right rfl n
        have hinv_comm : (s ^ n)⁻¹ = s⁻¹ * (s ^ n)⁻¹ * s := by
          calc (s ^ n)⁻¹ = s⁻¹ * (s * (s ^ n)⁻¹) := by group
            _ = s⁻¹ * ((s ^ n)⁻¹ * s) := by rw [hcomm_sn.inv_right.eq]
            _ = s⁻¹ * (s ^ n)⁻¹ * s := by group
        calc s * (s ^ n * f * (s ^ n)⁻¹)
            = (s * s ^ n) * f * (s ^ n)⁻¹ := by group
          _ = s ^ (n + 1) * f * (s ^ n)⁻¹ := by rw [← hpow1]
          _ = s ^ (n + 1) * f * (s⁻¹ * (s ^ n)⁻¹ * s) := by rw [← hinv_comm]
          _ = (s ^ (n + 1) * f * (s ^ (n + 1))⁻¹) * s := by
              rw [hpow2, mul_inv_rev]; group
      have hEq_lhs : s.1 ((s ^ n * f * (s ^ n)⁻¹).1 x) =
          (s ^ (n + 1) * f * (s ^ (n + 1))⁻¹).1 (s.1 x) :=
        congrArg (fun g : HomeoIccSubgroup => g.1 x) hconj_id
      have hsk_not : ((s ^ (n + 1) * f * (s ^ (n + 1))⁻¹).1 (s.1 x) : ℝ) ∉ Set.Icc p' q' := by
        have hfx_in : (((s ^ n)⁻¹).1 x : ℝ) ∈ Set.Icc p' q' := by
          have h1 := (HomeoIccSubgroup.strictMono (s ^ n)⁻¹).monotone
            (show (s ^ n).1 ⟨p', hp'_mem⟩ ≤ x from hxn.1)
          have h2 := (HomeoIccSubgroup.strictMono (s ^ n)⁻¹).monotone
            (show x ≤ (s ^ n).1 ⟨q', hq'_mem⟩ from hxn.2)
          have hc1 : ((s ^ n)⁻¹).1 ((s ^ n).1 ⟨p', hp'_mem⟩) = ⟨p', hp'_mem⟩ := by
            change (((s ^ n)⁻¹ * s ^ n).1 ⟨p', hp'_mem⟩) = _; rw [inv_mul_cancel]; rfl
          have hc2 : ((s ^ n)⁻¹).1 ((s ^ n).1 ⟨q', hq'_mem⟩) = ⟨q', hq'_mem⟩ := by
            change (((s ^ n)⁻¹ * s ^ n).1 ⟨q', hq'_mem⟩) = _; rw [inv_mul_cancel]; rfl
          rw [hc1] at h1; rw [hc2] at h2; exact ⟨h1, h2⟩
        have hff : (f.1 (((s ^ n)⁻¹).1 x) : ℝ) ∈ Set.Icc p' q' :=
          supportedIn_Icc_mapsTo hf (by linarith) hp'_lt_q'.le (by linarith) hfx_in
        have h1 : (l (n + 1)) ≤ ((s ^ (n + 1)).1 (f.1 (((s ^ n)⁻¹).1 x)) : ℝ) :=
          (HomeoIccSubgroup.strictMono (s ^ (n + 1))).monotone
            (show (⟨p', hp'_mem⟩ : UnitIcc) ≤ f.1 (((s ^ n)⁻¹).1 x) from hff.1)
        have hsimp : (s ^ (n + 1) * f * (s ^ (n + 1))⁻¹).1 (s.1 x) =
            (s ^ (n + 1)).1 (f.1 (((s ^ n)⁻¹).1 x)) := by
          have hg : (s ^ (n + 1) * f * (s ^ (n + 1))⁻¹) * s = s ^ (n + 1) * f * (s ^ n)⁻¹ := by
            rw [← hconj_id, pow_succ']; group
          exact congrArg (fun g : HomeoIccSubgroup => g.1 x) hg
        rw [hsimp]
        intro hmem
        have hq_lt : q' < l (n + 1) := by simpa [r] using hr0_lt_lsucc n
        linarith [h1, hmem.2]
      rw [hEq_lhs, hf _ hsk_not]
    · push Not at hx
      rw [hk_apply_notMem x hx]
      by_cases hsx0 : (s.1 x : ℝ) ∈ Set.Icc p' q'
      · have hsx_in0 : (s.1 x : ℝ) ∈ Set.Icc (l 0) (r 0) := by simpa [l, r] using hsx0
        rw [hk_apply_mem 0 (s.1 x) hsx_in0]
        simp
      · have hsx_not : ∀ n, (s.1 x : ℝ) ∉ Set.Icc (l n) (r n) := by
          intro n hmem
          cases n with
          | zero => exact hsx0 (by simpa [l, r] using hmem)
          | succ m =>
            apply hx m
            have h1 := (HomeoIccSubgroup.strictMono s⁻¹).monotone
              (show s.1 ((s ^ m).1 ⟨p', hp'_mem⟩) ≤ s.1 x from by
                have hEq : s.1 ((s ^ m).1 ⟨p', hp'_mem⟩) = (s ^ (m + 1)).1 ⟨p', hp'_mem⟩ := by
                  rw [pow_succ']; rfl
                rw [hEq]; exact hmem.1)
            have h2 := (HomeoIccSubgroup.strictMono s⁻¹).monotone
              (show s.1 x ≤ s.1 ((s ^ m).1 ⟨q', hq'_mem⟩) from by
                have hEq : s.1 ((s ^ m).1 ⟨q', hq'_mem⟩) = (s ^ (m + 1)).1 ⟨q', hq'_mem⟩ := by
                  rw [pow_succ']; rfl
                rw [hEq]; exact hmem.2)
            have hc : ∀ z : UnitIcc, (s⁻¹).1 (s.1 z) = z := fun z => by
              change ((s⁻¹ * s).1 z) = z; rw [inv_mul_cancel]; rfl
            rw [hc, hc] at h1 h2
            exact ⟨h1, h2⟩
        rw [hf (s.1 x) hsx0, hk_apply_notMem (s.1 x) hsx_not]
  calc f = (f * s * k) * (k⁻¹ * s⁻¹) := by group
    _ = (k * s) * (k⁻¹ * s⁻¹) := by rw [hcomm]
    _ = k * s * k⁻¹ * s⁻¹ := by group

/-- Multi-interval version of the 1D Anderson shift trick. -/
private theorem commutator_of_supported_middle_thirds
    {k : ℕ} {p q : Fin k → ℝ}
    (hp0 : ∀ j, 0 < p j) (hpq : ∀ j, p j < q j) (hq1 : ∀ j, q j < 1)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Set.Icc (p i) (q i)) (Set.Icc (p j) (q j)))
    {f : HomeoIccSubgroup}
    (hf : f ∈ SupportedIn (⋃ j : Fin k,
      Set.Icc (p j + (q j - p j) / 3) (p j + 2 * (q j - p j) / 3))) :
    ∃ u v : HomeoIccSubgroup,
      u ∈ SupportedIn (⋃ j : Fin k, Set.Icc (p j) (q j)) ∧
      v ∈ SupportedIn (⋃ j : Fin k, Set.Icc (p j) (q j)) ∧
      f = u * v * u⁻¹ * v⁻¹ := by
  let p' : Fin k → ℝ := fun j => p j + (q j - p j) / 3
  let q' : Fin k → ℝ := fun j => p j + 2 * (q j - p j) / 3
  have hp'0 : ∀ j, 0 < p' j := fun j => by dsimp [p']; linarith [hp0 j, hpq j]
  have hp'q' : ∀ j, p' j < q' j := fun j => by dsimp [p', q']; linarith [hpq j]
  have hq'1 : ∀ j, q' j < 1 := fun j => by dsimp [q']; linarith [hpq j, hq1 j]
  have hdisj' : ∀ i j : Fin k, i ≠ j → Disjoint (Set.Icc (p' i) (q' i)) (Set.Icc (p' j) (q' j)) :=
    fun i j hij => Disjoint.mono
      (Set.Icc_subset_Icc (by dsimp [p']; linarith [hpq i]) (by dsimp [q']; linarith [hpq i]))
      (Set.Icc_subset_Icc (by dsimp [p']; linarith [hpq j]) (by dsimp [q']; linarith [hpq j]))
      (hdisj i j hij)
  have hfj : ∀ j : Fin k, ∃ fj : HomeoIccSubgroup,
      fj ∈ SupportedIn (Set.Icc (p' j) (q' j)) ∧
      ∀ x : UnitIcc, x.1 ∈ Set.Icc (p' j) (q' j) → fj.1 x = f.1 x := by
    intro j
    have hp'_mem : p' j ∈ Set.Icc (0 : ℝ) 1 := ⟨(hp'0 j).le, le_trans (hp'q' j).le (hq'1 j).le⟩
    have hq'_mem : q' j ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (hp'0 j).le (hp'q' j).le, (hq'1 j).le⟩
    have hfp'_fix : f.1 ⟨p' j, hp'_mem⟩ = ⟨p' j, hp'_mem⟩ := by
      have h1 := supportedIn_iUnion_mapsTo hp'0 (fun i => (hp'q' i).le) hq'1 hdisj' hf j
        (x := ⟨p' j, hp'_mem⟩) ⟨le_refl _, (hp'q' j).le⟩
      have h2 := supportedIn_iUnion_mapsTo hp'0 (fun i => (hp'q' i).le) hq'1 hdisj'
        ((SupportedIn _).inv_mem hf) j (x := ⟨p' j, hp'_mem⟩) ⟨le_refl _, (hp'q' j).le⟩
      apply Subtype.ext
      apply le_antisymm _ h1.1
      have hm : (f.1 ⟨p' j, hp'_mem⟩ : ℝ) ≤ (f.1 (f⁻¹.1 ⟨p' j, hp'_mem⟩) : ℝ) :=
        (HomeoIccSubgroup.strictMono f).monotone
          (show (⟨p' j, hp'_mem⟩ : UnitIcc) ≤ f⁻¹.1 ⟨p' j, hp'_mem⟩ from h2.1)
      have hcancel : f.1 (f⁻¹.1 ⟨p' j, hp'_mem⟩) = ⟨p' j, hp'_mem⟩ := by
        change ((f * f⁻¹).1 _) = _; rw [mul_inv_cancel]; rfl
      rw [hcancel] at hm
      exact hm
    have hfq'_fix : f.1 ⟨q' j, hq'_mem⟩ = ⟨q' j, hq'_mem⟩ := by
      have h1 := supportedIn_iUnion_mapsTo hp'0 (fun i => (hp'q' i).le) hq'1 hdisj' hf j
        (x := ⟨q' j, hq'_mem⟩) ⟨(hp'q' j).le, le_refl _⟩
      have h2 := supportedIn_iUnion_mapsTo hp'0 (fun i => (hp'q' i).le) hq'1 hdisj'
        ((SupportedIn _).inv_mem hf) j (x := ⟨q' j, hq'_mem⟩) ⟨(hp'q' j).le, le_refl _⟩
      apply Subtype.ext
      apply le_antisymm h1.2
      have hm : (f.1 (f⁻¹.1 ⟨q' j, hq'_mem⟩) : ℝ) ≤ (f.1 ⟨q' j, hq'_mem⟩ : ℝ) :=
        (HomeoIccSubgroup.strictMono f).monotone
          (show f⁻¹.1 ⟨q' j, hq'_mem⟩ ≤ ⟨q' j, hq'_mem⟩ from h2.2)
      have hcancel : f.1 (f⁻¹.1 ⟨q' j, hq'_mem⟩) = ⟨q' j, hq'_mem⟩ := by
        change ((f * f⁻¹).1 _) = _; rw [mul_inv_cancel]; rfl
      rw [hcancel] at hm
      exact hm
    exact ⟨restrictToIcc f (hp'0 j).le (hp'q' j) (hq'1 j).le hfp'_fix hfq'_fix,
      restrictToIcc_mem_supportedIn f (hp'0 j).le (hp'q' j) (hq'1 j).le hfp'_fix hfq'_fix,
      fun x hx => restrictToIcc_apply_mem f (hp'0 j).le (hp'q' j) (hq'1 j).le hfp'_fix hfq'_fix hx⟩
  choose fj hfj_supp hfj_eq using hfj
  have hcomm_j : ∀ j : Fin k, ∃ kj sj : HomeoIccSubgroup,
      kj ∈ SupportedIn (Set.Icc (p j) (q j)) ∧ sj ∈ SupportedIn (Set.Icc (p j) (q j)) ∧
      fj j = kj * sj * kj⁻¹ * sj⁻¹ :=
    fun j => commutator_of_supported_middle_third (hp0 j) (hpq j) (hq1 j) (hfj_supp j)
  choose kj sj hkj_supp hsj_supp hcomm_eq using hcomm_j
  let u : HomeoIccSubgroup := ((List.finRange k).map kj).prod
  let v : HomeoIccSubgroup := ((List.finRange k).map sj).prod
  have hu_supp : u ∈ SupportedIn (⋃ j : Fin k, Set.Icc (p j) (q j)) := by
    refine list_prod_mem_supportedIn ?_
    rintro w hw
    rw [List.mem_map] at hw
    obtain ⟨j, _, rfl⟩ := hw
    exact supportedIn_mono (Set.subset_iUnion (fun i => Set.Icc (p i) (q i)) j) (hkj_supp j)
  have hv_supp : v ∈ SupportedIn (⋃ j : Fin k, Set.Icc (p j) (q j)) := by
    refine list_prod_mem_supportedIn ?_
    rintro w hw
    rw [List.mem_map] at hw
    obtain ⟨j, _, rfl⟩ := hw
    exact supportedIn_mono (Set.subset_iUnion (fun i => Set.Icc (p i) (q i)) j) (hsj_supp j)
  refine ⟨u, v, hu_supp, hv_supp, ?_⟩
  apply Subtype.ext; ext x
  by_cases hx : ∃ j : Fin k, x.1 ∈ Set.Icc (p j) (q j)
  · obtain ⟨j, hxj⟩ := hx
    have hu_eq : ∀ y : UnitIcc, y.1 ∈ Set.Icc (p j) (q j) → u.1 y = (kj j).1 y := fun y hy =>
      finRange_prod_apply_of_disjoint hp0 (fun i => (hpq i).le) hq1 hdisj kj hkj_supp j hy
    have hv_eq : ∀ y : UnitIcc, y.1 ∈ Set.Icc (p j) (q j) → v.1 y = (sj j).1 y := fun y hy =>
      finRange_prod_apply_of_disjoint hp0 (fun i => (hpq i).le) hq1 hdisj sj hsj_supp j hy
    have hu_inv_eq : ∀ y : UnitIcc, y.1 ∈ Set.Icc (p j) (q j) → u⁻¹.1 y = (kj j)⁻¹.1 y := by
      intro y hy
      have h1 := supportedIn_Icc_mapsTo ((SupportedIn _).inv_mem (hkj_supp j))
        (hp0 j) (hpq j).le (hq1 j) hy
      have h2 := hu_eq ((kj j)⁻¹.1 y) h1
      have hc1 : (kj j).1 ((kj j)⁻¹.1 y) = y := by
        change ((kj j * (kj j)⁻¹).1 y) = y; rw [mul_inv_cancel]; rfl
      rw [hc1] at h2
      have h3 := congrArg u⁻¹.1 h2
      have hc2 : u⁻¹.1 (u.1 ((kj j)⁻¹.1 y)) = (kj j)⁻¹.1 y := by
        change ((u⁻¹ * u).1 _) = _; rw [inv_mul_cancel]; rfl
      rw [hc2] at h3
      exact h3.symm
    have hv_inv_eq : ∀ y : UnitIcc, y.1 ∈ Set.Icc (p j) (q j) → v⁻¹.1 y = (sj j)⁻¹.1 y := by
      intro y hy
      have h1 := supportedIn_Icc_mapsTo ((SupportedIn _).inv_mem (hsj_supp j))
        (hp0 j) (hpq j).le (hq1 j) hy
      have h2 := hv_eq ((sj j)⁻¹.1 y) h1
      have hc1 : (sj j).1 ((sj j)⁻¹.1 y) = y := by
        change ((sj j * (sj j)⁻¹).1 y) = y; rw [mul_inv_cancel]; rfl
      rw [hc1] at h2
      have h3 := congrArg v⁻¹.1 h2
      have hc2 : v⁻¹.1 (v.1 ((sj j)⁻¹.1 y)) = (sj j)⁻¹.1 y := by
        change ((v⁻¹ * v).1 _) = _; rw [inv_mul_cancel]; rfl
      rw [hc2] at h3
      exact h3.symm
    have hs1 := supportedIn_Icc_mapsTo ((SupportedIn _).inv_mem (hsj_supp j))
      (hp0 j) (hpq j).le (hq1 j) hxj
    have hk1 := supportedIn_Icc_mapsTo ((SupportedIn _).inv_mem (hkj_supp j))
      (hp0 j) (hpq j).le (hq1 j) hs1
    have hs2 := supportedIn_Icc_mapsTo (hsj_supp j) (hp0 j) (hpq j).le (hq1 j) hk1
    have hcomm_x : (u * v * u⁻¹ * v⁻¹).1 x = (fj j).1 x := by
      rw [hcomm_eq j]
      change u.1 (v.1 (u⁻¹.1 (v⁻¹.1 x))) = (kj j).1 ((sj j).1 ((kj j)⁻¹.1 ((sj j)⁻¹.1 x)))
      rw [hv_inv_eq x hxj, hu_inv_eq _ hs1, hv_eq _ hk1, hu_eq _ hs2]
    rw [hcomm_x]
    by_cases hxj' : x.1 ∈ Set.Icc (p' j) (q' j)
    · exact congrArg Subtype.val (hfj_eq j x hxj').symm
    · have hx_not_all : x.1 ∉ ⋃ i : Fin k, Set.Icc (p' i) (q' i) := by
        simp only [mem_iUnion, not_exists]
        intro i hi
        by_cases hij : i = j
        · subst hij; exact hxj' hi
        · exact Set.disjoint_left.mp (hdisj j i (Ne.symm hij)) hxj
            ⟨by dsimp [p'] at hi; linarith [hpq i, hi.1],
             by dsimp [q'] at hi; linarith [hpq i, hi.2]⟩
      rw [hf x hx_not_all, hfj_supp j x hxj']
  · push Not at hx
    have hx_not : x.1 ∉ ⋃ j : Fin k, Set.Icc (p j) (q j) := by
      simp only [mem_iUnion, not_exists]; exact hx
    have hx_not' : x.1 ∉ ⋃ j : Fin k, Set.Icc (p' j) (q' j) := fun hm =>
      hx_not (Set.iUnion_mono (fun j => Set.Icc_subset_Icc
        (by dsimp [p']; linarith [hpq j]) (by dsimp [q']; linarith [hpq j])) hm)
    have hcomm_supp : u * v * u⁻¹ * v⁻¹ ∈ SupportedIn (⋃ j : Fin k, Set.Icc (p j) (q j)) :=
      (SupportedIn _).mul_mem
        ((SupportedIn _).mul_mem ((SupportedIn _).mul_mem hu_supp hv_supp)
          ((SupportedIn _).inv_mem hu_supp))
        ((SupportedIn _).inv_mem hv_supp)
    rw [hf x hx_not', hcomm_supp x hx_not]

end InfiniteGluingAndCommutator

section AutomaticContinuityCore

/-- `mulPow S n` is the `n`-fold pointwise product `S * S * ... * S`. -/
private def mulPow {H : Type*} [Monoid H] (S : Set H) : ℕ → Set H
  | 0 => {1}
  | n + 1 => S * mulPow S n

private lemma mulPow_mono_le {H : Type*} [Monoid H] {S : Set H} (h1 : (1 : H) ∈ S)
    {m n : ℕ} (hmn : m ≤ n) : mulPow S m ⊆ mulPow S n := by
  induction hmn with
  | refl => exact Subset.rfl
  | step _ ih =>
    intro x hx
    exact ⟨1, h1, x, ih hx, one_mul x⟩

private lemma mul_mem_mulPow {H : Type*} [Monoid H] {S : Set H} {m n : ℕ} {x y : H}
    (hx : x ∈ mulPow S m) (hy : y ∈ mulPow S n) : x * y ∈ mulPow S (m + n) := by
  induction m generalizing x with
  | zero =>
    rw [mulPow, Set.mem_singleton_iff] at hx
    subst hx; simpa using hy
  | succ m ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [Nat.succ_add]
    exact ⟨a, ha, b * y, ih hb, (mul_assoc a b y).symm⟩

private lemma mem_mulPow_one {H : Type*} [Monoid H] {S : Set H} {x : H} (hx : x ∈ S) :
    x ∈ mulPow S 1 :=
  ⟨x, hx, 1, Set.mem_singleton 1, mul_one x⟩

private lemma inv_mem_mulPow {H : Type*} [Group H] {S : Set H}
    (hsym : ∀ x ∈ S, x⁻¹ ∈ S) : ∀ {n : ℕ} {x : H}, x ∈ mulPow S n → x⁻¹ ∈ mulPow S n
  | 0, x, hx => by
    rw [mulPow, Set.mem_singleton_iff] at hx; subst hx; simp [mulPow]
  | n + 1, x, hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [mul_inv_rev]
    have h1 := mul_mem_mulPow (inv_mem_mulPow hsym hb) (mem_mulPow_one (hsym a ha))
    simpa [Nat.add_comm] using h1

private lemma exists_symm_open_nhds_mulPow {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {V : Set H} (hV : V ∈ 𝓝 (1 : H)) :
    ∀ k : ℕ, ∃ V₀ : Set H, IsOpen V₀ ∧ (1 : H) ∈ V₀ ∧ (∀ x ∈ V₀, x⁻¹ ∈ V₀) ∧
      mulPow V₀ (2 ^ k) ⊆ V
  | 0 => by
    obtain ⟨U, hUV, hUopen, h1U⟩ := mem_nhds_iff.mp hV
    refine ⟨U ∩ U⁻¹, hUopen.inter hUopen.inv, ⟨h1U, by simpa using h1U⟩, ?_, ?_⟩
    · rintro x ⟨hx1, hx2⟩
      exact ⟨by simpa using hx2, by simpa using hx1⟩
    · rintro x ⟨a, ha, b, hb, rfl⟩
      rw [mulPow, Set.mem_singleton_iff] at hb; subst hb
      change a * 1 ∈ V
      rw [mul_one]; exact hUV ha.1
  | k + 1 => by
    obtain ⟨W, hWopen, h1W, _, hWsub⟩ := exists_symm_open_nhds_mulPow hV k
    obtain ⟨U, hUopen, h1U, hU2⟩ := exists_open_nhds_one_mul_subset (hWopen.mem_nhds h1W)
    refine ⟨U ∩ U⁻¹, hUopen.inter hUopen.inv, ⟨h1U, by simpa using h1U⟩, ?_, ?_⟩
    · rintro x ⟨hx1, hx2⟩
      exact ⟨by simpa using hx2, by simpa using hx1⟩
    · have hpair : ∀ x ∈ mulPow (U ∩ U⁻¹) 2, x ∈ W := by
        rintro x ⟨a, ha, b, ⟨c, hc, d, hd, rfl⟩, rfl⟩
        rw [mulPow, Set.mem_singleton_iff] at hd; subst hd
        change a * (c * 1) ∈ W
        rw [mul_one]
        exact hU2 ⟨a, ha.1, c, hc.1, rfl⟩
      have hpow : ∀ m, mulPow (U ∩ U⁻¹) (2 * m) ⊆ mulPow W m := by
        intro m
        induction m with
        | zero => simp [mulPow]
        | succ m ih =>
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
          intro x hx
          obtain ⟨a, ha, b, ⟨c, hc, d, hd, rfl⟩, rfl⟩ := hx
          refine ⟨a * c, hpair _ ⟨a, ha, c, mem_mulPow_one hc, rfl⟩,
            d, ih hd, by change (a * c) * d = a * (c * d); exact mul_assoc a c d⟩
      rw [pow_succ']
      exact (hpow (2 ^ k)).trans hWsub

/-- Countable open cover of a separable topological group by left translates of any open
neighborhood of `1`. -/
private lemma exists_countable_cover_group {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [SeparableSpace H] {V₀ : Set H}
    (hV₀_open : IsOpen V₀) (h1V₀ : (1 : H) ∈ V₀) (hV₀_sym : ∀ x ∈ V₀, x⁻¹ ∈ V₀) :
    ∃ h : ℕ → H, ∀ y : H, ∃ k : ℕ, y ∈ (fun v => h k * v) '' V₀ := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hD_ne : D.Nonempty := hD_dense.nonempty
  obtain ⟨h, hh⟩ := hD_count.exists_eq_range hD_ne
  refine ⟨h, fun y => ?_⟩
  have hopen : IsOpen ((fun v => y * v) '' V₀) :=
    (Homeomorph.mulLeft y).isOpenMap _ hV₀_open
  have hne : ((fun v => y * v) '' V₀).Nonempty := ⟨y, 1, h1V₀, mul_one y⟩
  obtain ⟨d, ⟨v, hvV₀, hdv⟩, hdD⟩ := hD_dense.inter_open_nonempty _ hopen hne
  rw [hh] at hdD
  obtain ⟨k, rfl⟩ := hdD
  refine ⟨k, v⁻¹, hV₀_sym v hvV₀, ?_⟩
  dsimp at hdv ⊢
  rw [← hdv, mul_assoc, mul_inv_cancel, mul_one]

/-- **Purely Algebraic Diagonalization Lemma** (Rosendal–Solecki 2007):
Given a homomorphism `Ψ : (∀ n : ℕ, G n) →* H` and a countable cover of `H` by left translates
of a symmetric set `V₀`, there exists `k : ℕ` such that every `a : G k` extends to some
`x : ∀ n, G n` with `x k = a` and `Ψ x ∈ mulPow V₀ 2`. -/
private theorem diagonal_product_lemma
    {G : ℕ → Type*} [∀ n, Group (G n)]
    {H : Type*} [Group H]
    (Ψ : (∀ n : ℕ, G n) →* H)
    {V₀ : Set H} (hV₀_sym : ∀ v ∈ V₀, v⁻¹ ∈ V₀)
    {h : ℕ → H} (hcov : ∀ y : H, ∃ k : ℕ, y ∈ (fun v => h k * v) '' V₀) :
    ∃ k : ℕ, ∀ a : G k, ∃ x : (∀ n : ℕ, G n), x k = a ∧ Ψ x ∈ mulPow V₀ 2 := by
  by_contra hnot
  push Not at hnot
  choose a ha using hnot
  let A : ℕ → Set (∀ n : ℕ, G n) := fun k => {u | Ψ u ∈ (fun v => h k * v) '' V₀}
  let z : ∀ k : ℕ, G k := fun k =>
    if hk : (A k).Nonempty then hk.some k * a k else 1
  obtain ⟨k, v₂, hv₂, hv₂_eq⟩ := hcov (Ψ z)
  have hz_mem : z ∈ A k := ⟨v₂, hv₂, hv₂_eq⟩
  have hk_ne : (A k).Nonempty := ⟨z, hz_mem⟩
  let u := hk_ne.some
  have hu_mem : u ∈ A k := hk_ne.some_mem
  obtain ⟨v₁, hv₁, hv₁_eq⟩ := hu_mem
  let x : ∀ n : ℕ, G n := u⁻¹ * z
  have hxk : x k = a k := by
    change (u k)⁻¹ * z k = a k
    have hzk : z k = u k * a k := by dsimp [z, u]; simp only [hk_ne, ↓reduceDIte]
    rw [hzk, inv_mul_cancel_left]
  have hΨx : Ψ x ∈ mulPow V₀ 2 := by
    change Ψ (u⁻¹ * z) ∈ mulPow V₀ 2
    rw [map_mul, map_inv, ← hv₁_eq, ← hv₂_eq, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact ⟨v₁⁻¹, hV₀_sym v₁ hv₁, v₂, mem_mulPow_one hv₂, rfl⟩
  exact ha k x hxk hΨx

/-- **Baire Category Density Lemma**: For any homomorphism `φ : HomeoIccSubgroup →* H` into a
separable topological group `H` and any open symmetric neighborhood `V₀` of `1` in `H`,
`φ ⁻¹' mulPow V₀ 4` is dense in some open ball `Metric.ball 1 ε` around `1`. -/
private theorem baire_dense_ball
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SeparableSpace H]
    (φ : HomeoIccSubgroup →* H)
    {V₀ : Set H} (hV₀_open : IsOpen V₀) (h1V₀ : (1 : H) ∈ V₀)
    (hV₀_sym : ∀ v ∈ V₀, v⁻¹ ∈ V₀) :
    ∃ ε : ℝ, 0 < ε ∧ Metric.ball (1 : HomeoIccSubgroup) ε ⊆
      closure (φ ⁻¹' mulPow V₀ 4) := by
  obtain ⟨h, hcov⟩ := exists_countable_cover_group hV₀_open h1V₀ hV₀_sym
  let A : ℕ → Set HomeoIccSubgroup := fun k => {u | φ u ∈ (fun v => h k * v) '' V₀}
  have hUnion : ⋃ k : ℕ, closure (A k) = Set.univ := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨k, v, hv, hveq⟩ := hcov (φ u)
    exact ⟨k, subset_closure ⟨v, hv, hveq⟩⟩
  obtain ⟨k, hne_int⟩ := nonempty_interior_of_iUnion_of_closed (fun k => isClosed_closure) hUnion
  obtain ⟨y, hy_int⟩ := hne_int
  have hy_cl : y ∈ closure (A k) := interior_subset hy_int
  obtain ⟨u₀, hu₀_int, hu₀_Ak⟩ :=
    mem_closure_iff.mp hy_cl (interior (closure (A k))) isOpen_interior hy_int
  let U : Set HomeoIccSubgroup := (fun w => u₀⁻¹ * w) '' interior (closure (A k))
  have hU_open : IsOpen U := (Homeomorph.mulLeft u₀⁻¹).isOpenMap _ isOpen_interior
  have h1U : (1 : HomeoIccSubgroup) ∈ U := ⟨u₀, hu₀_int, inv_mul_cancel u₀⟩
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hU_open 1 h1U
  refine ⟨ε, hε_pos, ?_⟩
  intro x hx
  have hxU : x ∈ U := hball hx
  obtain ⟨w, hw_int, rfl⟩ := hxU
  have hw_cl : w ∈ closure (A k) := interior_subset hw_int
  have hsub : (fun z => u₀⁻¹ * z) '' A k ⊆ φ ⁻¹' mulPow V₀ 4 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v₁, hv₁, hv₁_eq⟩ := hu₀_Ak
    obtain ⟨v₂, hv₂, hv₂_eq⟩ := hz
    change φ (u₀⁻¹ * z) ∈ mulPow V₀ 4
    rw [map_mul, map_inv, ← hv₁_eq, ← hv₂_eq, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    have h2 : v₁⁻¹ * v₂ ∈ mulPow V₀ 2 := ⟨v₁⁻¹, hV₀_sym v₁ hv₁, v₂, mem_mulPow_one hv₂, rfl⟩
    exact mulPow_mono_le h1V₀ (by norm_num : 2 ≤ 4) h2
  have hcont : Continuous (fun z : HomeoIccSubgroup => u₀⁻¹ * z) :=
    continuous_const.mul continuous_id
  have hmem1 : u₀⁻¹ * w ∈ closure ((fun z => u₀⁻¹ * z) '' A k) :=
    image_closure_subset_closure_image hcont ⟨w, hw_cl, rfl⟩
  exact closure_mono hsub hmem1

/-- **Key Rosendal–Solecki Localization Lemma**:
If `φ ⁻¹' mulPow V₀ 4` is dense in `Metric.ball 1 ε`, and `M_j = [α j, β j] ⊂ (0, 1)` are
pairwise-disjoint closed intervals of length `< ε / 2` containing `J_j = [c j, d j]` in their
interiors, then every `f ∈ SupportedIn (⋃ j, [c j, d j])` satisfies `φ f ∈ mulPow V₀ 16`. -/
private theorem prod_supported_in_V0_16
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SeparableSpace H]
    (φ : HomeoIccSubgroup →* H)
    {V₀ : Set H} (hV₀_open : IsOpen V₀) (h1V₀ : (1 : H) ∈ V₀)
    (hV₀_sym : ∀ v ∈ V₀, v⁻¹ ∈ V₀)
    {ε : ℝ} (hε : 0 < ε)
    (hdense : Metric.ball (1 : HomeoIccSubgroup) ε ⊆ closure (φ ⁻¹' mulPow V₀ 4))
    {k : ℕ} {α β c d : Fin k → ℝ}
    (hα0 : ∀ j, 0 < α j) (hαc : ∀ j, α j < c j) (hcd : ∀ j, c j < d j)
    (hdβ : ∀ j, d j < β j) (hβ1 : ∀ j, β j < 1)
    (hlen : ∀ j, β j - α j < ε / 2)
    (hdisjM : ∀ i j : Fin k, i ≠ j → Disjoint (Set.Icc (α i) (β i)) (Set.Icc (α j) (β j)))
    {f : HomeoIccSubgroup}
    (hf : f ∈ SupportedIn (⋃ j : Fin k, Set.Icc (c j) (d j))) :
    φ f ∈ mulPow V₀ 16 := by
  obtain ⟨hcov_fn, hcov⟩ := exists_countable_cover_group hV₀_open h1V₀ hV₀_sym
  have hαβ : ∀ j, α j < β j := fun j => lt_trans (hαc j) (lt_trans (hcd j) (hdβ j))
  -- Step 1: Build pairwise disjoint `A j n = [a j n, b j n] ⊂ (α j, β j)` converging to `α j`.
  let a : Fin k → ℕ → ℝ := fun j n => α j + (β j - α j) / (2 : ℝ) ^ (n + 2)
  let b : Fin k → ℕ → ℝ := fun j n => α j + 3 * (β j - α j) / (2 : ℝ) ^ (n + 3)
  have ha_gt : ∀ j n, α j < a j n := fun j n => by
    dsimp [a]; have : 0 < (β j - α j) / (2 : ℝ) ^ (n + 2) :=
      div_pos (by linarith [hαβ j]) (by positivity)
    linarith
  have hab : ∀ j n, a j n < b j n := fun j n => by
    dsimp [a, b]
    have hpow : (2 : ℝ) ^ (n + 3) = 2 * (2 : ℝ) ^ (n + 2) := pow_succ' 2 (n + 2)
    have hpos : 0 < (β j - α j) / (2 : ℝ) ^ (n + 3) :=
      div_pos (by linarith [hαβ j]) (by positivity)
    have heq : (β j - α j) / (2 : ℝ) ^ (n + 2) = 2 * ((β j - α j) / (2 : ℝ) ^ (n + 3)) := by
      rw [hpow]; ring
    have heq2 : 3 * (β j - α j) / (2 : ℝ) ^ (n + 3) = 3 * ((β j - α j) / (2 : ℝ) ^ (n + 3)) := by
      ring
    linarith
  have hb_lt : ∀ j n, b j n < β j := fun j n => by
    dsimp [b]
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (n + 3) := by
      have : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (n + 3) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 3 n)
      linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
    have hdiv : 3 * (β j - α j) / (2 : ℝ) ^ (n + 3) ≤ 3 * (β j - α j) / 8 :=
      div_le_div_of_nonneg_left (by linarith [hαβ j]) (by norm_num) h8
    linarith [hαβ j]
  have hstepA : ∀ j n, b j (n + 1) < a j n := fun j n => by
    dsimp [a, b]
    have hpow : (2 : ℝ) ^ (n + 1 + 3) = 4 * (2 : ℝ) ^ (n + 2) := by
      have : n + 1 + 3 = (n + 2) + 2 := by omega
      rw [this, pow_add]; ring
    have hpos : 0 < (β j - α j) / (2 : ℝ) ^ (n + 1 + 3) :=
      div_pos (by linarith [hαβ j]) (by positivity)
    have heq : (β j - α j) / (2 : ℝ) ^ (n + 2) = 4 * ((β j - α j) / (2 : ℝ) ^ (n + 1 + 3)) := by
      rw [hpow]; ring
    have heq2 : 3 * (β j - α j) / (2 : ℝ) ^ (n + 1 + 3) =
        3 * ((β j - α j) / (2 : ℝ) ^ (n + 1 + 3)) := by ring
    linarith
  have htendA : ∀ j, Tendsto (b j) atTop (𝓝 (α j)) := fun j => by
    have h0 : Tendsto (fun n : ℕ => 3 * (β j - α j) / (2 : ℝ) ^ (n + 3)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ (n + 3)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
          (tendsto_add_atTop_nat 3)
      exact tendsto_const_nhds.div_atTop hpow
    simpa [b] using tendsto_const_nhds.add h0
  let ΨA := glueIntervals hα0 hαβ hβ1 hdisjM ha_gt hab hb_lt hstepA htendA
  obtain ⟨n₀, hn₀⟩ := diagonal_product_lemma (φ.comp ΨA) hV₀_sym hcov
  -- Step 2: Inside each `A j n₀ = [a j n₀, b j n₀]`, build `B j m = [p j m, q j m]`.
  let αB : Fin k → ℝ := fun j => a j n₀
  let βB : Fin k → ℝ := fun j => b j n₀
  have hαB0 : ∀ j, 0 < αB j := fun j => lt_trans (hα0 j) (ha_gt j n₀)
  have hαBβB : ∀ j, αB j < βB j := fun j => hab j n₀
  have hβB1 : ∀ j, βB j < 1 := fun j => lt_trans (hb_lt j n₀) (hβ1 j)
  have hdisjB : ∀ i j : Fin k, i ≠ j →
      Disjoint (Set.Icc (αB i) (βB i)) (Set.Icc (αB j) (βB j)) := fun i j hij =>
    Disjoint.mono
      (Set.Icc_subset_Icc (ha_gt i n₀).le (hb_lt i n₀).le)
      (Set.Icc_subset_Icc (ha_gt j n₀).le (hb_lt j n₀).le)
      (hdisjM i j hij)
  let pB : Fin k → ℕ → ℝ := fun j m => αB j + (βB j - αB j) / (2 : ℝ) ^ (m + 2)
  let qB : Fin k → ℕ → ℝ := fun j m => αB j + 3 * (βB j - αB j) / (2 : ℝ) ^ (m + 3)
  have hpB_gt : ∀ j m, αB j < pB j m := fun j m => by
    dsimp [pB]; have : 0 < (βB j - αB j) / (2 : ℝ) ^ (m + 2) :=
      div_pos (by linarith [hαBβB j]) (by positivity)
    linarith
  have hpBqB : ∀ j m, pB j m < qB j m := fun j m => by
    dsimp [pB, qB]
    have hpow : (2 : ℝ) ^ (m + 3) = 2 * (2 : ℝ) ^ (m + 2) := pow_succ' 2 (m + 2)
    have hpos : 0 < (βB j - αB j) / (2 : ℝ) ^ (m + 3) :=
      div_pos (by linarith [hαBβB j]) (by positivity)
    have heq : (βB j - αB j) / (2 : ℝ) ^ (m + 2) = 2 * ((βB j - αB j) / (2 : ℝ) ^ (m + 3)) := by
      rw [hpow]; ring
    have heq2 : 3 * (βB j - αB j) / (2 : ℝ) ^ (m + 3) =
        3 * ((βB j - αB j) / (2 : ℝ) ^ (m + 3)) := by ring
    linarith
  have hqB_lt : ∀ j m, qB j m < βB j := fun j m => by
    dsimp [qB]
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (m + 3) := by
      have : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (m + 3) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 3 m)
      linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
    have hdiv : 3 * (βB j - αB j) / (2 : ℝ) ^ (m + 3) ≤ 3 * (βB j - αB j) / 8 :=
      div_le_div_of_nonneg_left (by linarith [hαBβB j]) (by norm_num) h8
    linarith [hαBβB j]
  have hstepB : ∀ j m, qB j (m + 1) < pB j m := fun j m => by
    dsimp [pB, qB]
    have hpow : (2 : ℝ) ^ (m + 1 + 3) = 4 * (2 : ℝ) ^ (m + 2) := by
      have : m + 1 + 3 = (m + 2) + 2 := by omega
      rw [this, pow_add]; ring
    have hpos : 0 < (βB j - αB j) / (2 : ℝ) ^ (m + 1 + 3) :=
      div_pos (by linarith [hαBβB j]) (by positivity)
    have heq : (βB j - αB j) / (2 : ℝ) ^ (m + 2) =
        4 * ((βB j - αB j) / (2 : ℝ) ^ (m + 1 + 3)) := by
      rw [hpow]; ring
    have heq2 : 3 * (βB j - αB j) / (2 : ℝ) ^ (m + 1 + 3) =
        3 * ((βB j - αB j) / (2 : ℝ) ^ (m + 1 + 3)) := by ring
    linarith
  have htendB : ∀ j, Tendsto (qB j) atTop (𝓝 (αB j)) := fun j => by
    have h0 : Tendsto (fun m : ℕ => 3 * (βB j - αB j) / (2 : ℝ) ^ (m + 3)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun m : ℕ => (2 : ℝ) ^ (m + 3)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
          (tendsto_add_atTop_nat 3)
      exact tendsto_const_nhds.div_atTop hpow
    simpa [qB] using tendsto_const_nhds.add h0
  let ΨB := glueIntervals hαB0 hαBβB hβB1 hdisjB hpB_gt hpBqB hqB_lt hstepB htendB
  obtain ⟨m₀, hm₀⟩ := diagonal_product_lemma (φ.comp ΨB) hV₀_sym hcov
  -- Step 3: Every `g` supported in the middle thirds `B' j` of `B j m₀` has `φ g ∈ mulPow V₀ 8`.
  let p0 : Fin k → ℝ := fun j => pB j m₀
  let q0 : Fin k → ℝ := fun j => qB j m₀
  let p' : Fin k → ℝ := fun j => p0 j + (q0 j - p0 j) / 3
  let q' : Fin k → ℝ := fun j => p0 j + 2 * (q0 j - p0 j) / 3
  have hp0_pos : ∀ j, 0 < p0 j := fun j => lt_trans (hαB0 j) (hpB_gt j m₀)
  have hp0q0 : ∀ j, p0 j < q0 j := fun j => hpBqB j m₀
  have hq0_lt1 : ∀ j, q0 j < 1 := fun j => lt_trans (hqB_lt j m₀) (hβB1 j)
  have hdisj0 : ∀ i j : Fin k, i ≠ j → Disjoint (Set.Icc (p0 i) (q0 i)) (Set.Icc (p0 j) (q0 j)) :=
    fun i j hij => Disjoint.mono
      (Set.Icc_subset_Icc (hpB_gt i m₀).le (hqB_lt i m₀).le)
      (Set.Icc_subset_Icc (hpB_gt j m₀).le (hqB_lt j m₀).le)
      (hdisjB i j hij)
  have hmid_in_V0_8 : ∀ g : HomeoIccSubgroup,
      g ∈ SupportedIn (⋃ j : Fin k, Set.Icc (p' j) (q' j)) → φ g ∈ mulPow V₀ 8 := by
    intro g hg
    obtain ⟨u, v, hu_supp, hv_supp, rfl⟩ :=
      commutator_of_supported_middle_thirds hp0_pos hp0q0 hq0_lt1 hdisj0 hg
    have hu_in_A : u ∈ SupportedIn (⋃ j : Fin k, Set.Icc (a j n₀) (b j n₀)) :=
      supportedIn_mono (Set.iUnion_mono fun j =>
        Set.Icc_subset_Icc (hpB_gt j m₀).le (hqB_lt j m₀).le) hu_supp
    obtain ⟨wu, hwu_eq, hwu_V⟩ := hn₀ ⟨u, hu_in_A⟩
    obtain ⟨wv, hwv_eq, hwv_V⟩ := hm₀ ⟨v, hv_supp⟩
    let wA : HomeoIccSubgroup := ΨA wu
    let wB : HomeoIccSubgroup := ΨB wv
    have hwB_supp_A : wB ∈ SupportedIn (⋃ j : Fin k, Set.Icc (a j n₀) (b j n₀)) := by
      intro x hx
      refine glueIntervals_apply_notMem hαB0 hαBβB hβB1 hdisjB hpB_gt hpBqB hqB_lt hstepB htendB
        wv x fun j m hmem => hx (Set.mem_iUnion.mpr ⟨j,
          le_trans (hpB_gt j m).le hmem.1, le_trans hmem.2 (hqB_lt j m).le⟩)
    have hwA_eq_u : ∀ x : UnitIcc, x.1 ∈ ⋃ j : Fin k, Set.Icc (a j n₀) (b j n₀) →
        wA.1 x = u.1 x := by
      intro x hx
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
      have h1 := glueIntervals_apply_mem hα0 hαβ hβ1 hdisjM ha_gt hab hb_lt hstepA htendA
        wu j n₀ x hxj
      rw [hwu_eq] at h1
      exact h1
    have hwA_maps_A : ∀ x : UnitIcc, x.1 ∈ ⋃ j : Fin k, Set.Icc (a j n₀) (b j n₀) →
        (wA.1 x : ℝ) ∈ ⋃ j : Fin k, Set.Icc (a j n₀) (b j n₀) := by
      intro x hx
      rw [hwA_eq_u x hx]
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨j, supportedIn_iUnion_mapsTo hαB0 (fun i => (hαBβB i).le) hβB1
        hdisjB hu_in_A j hxj⟩
    have hwA_inv_eq_u : ∀ x : UnitIcc, x.1 ∈ ⋃ j : Fin k, Set.Icc (a j n₀) (b j n₀) →
        wA⁻¹.1 x = u⁻¹.1 x := by
      intro x hx
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
      have huinv_x : (u⁻¹.1 x : ℝ) ∈ ⋃ i : Fin k, Set.Icc (a i n₀) (b i n₀) :=
        Set.mem_iUnion.mpr ⟨j, supportedIn_iUnion_mapsTo hαB0 (fun i => (hαBβB i).le) hβB1
          hdisjB ((SupportedIn _).inv_mem hu_in_A) j hxj⟩
      have h1 := hwA_eq_u (u⁻¹.1 x) huinv_x
      have hc1 : u.1 (u⁻¹.1 x) = x := by
        change ((u * u⁻¹).1 x) = x; rw [mul_inv_cancel]; rfl
      rw [hc1] at h1
      have h2 := congrArg wA⁻¹.1 h1
      have hc2 : wA⁻¹.1 (wA.1 (u⁻¹.1 x)) = u⁻¹.1 x := by
        change ((wA⁻¹ * wA).1 _) = _; rw [inv_mul_cancel]; rfl
      rw [hc2] at h2
      exact h2.symm
    have hwB_eq_v : ∀ x : UnitIcc, x.1 ∈ ⋃ j : Fin k, Set.Icc (p0 j) (q0 j) →
        wB.1 x = v.1 x := by
      intro x hx
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
      have h1 := glueIntervals_apply_mem hαB0 hαBβB hβB1 hdisjB hpB_gt hpBqB hqB_lt hstepB htendB
        wv j m₀ x hxj
      rw [hwv_eq] at h1
      exact h1
    have hwB_inv_eq_v : ∀ x : UnitIcc, x.1 ∈ ⋃ j : Fin k, Set.Icc (p0 j) (q0 j) →
        wB⁻¹.1 x = v⁻¹.1 x := by
      intro x hx
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
      have hvinv_x : (v⁻¹.1 x : ℝ) ∈ ⋃ i : Fin k, Set.Icc (p0 i) (q0 i) :=
        Set.mem_iUnion.mpr ⟨j, supportedIn_iUnion_mapsTo hp0_pos (fun i => (hp0q0 i).le) hq0_lt1
          hdisj0 ((SupportedIn _).inv_mem hv_supp) j hxj⟩
      have h1 := hwB_eq_v (v⁻¹.1 x) hvinv_x
      have hc1 : v.1 (v⁻¹.1 x) = x := by
        change ((v * v⁻¹).1 x) = x; rw [mul_inv_cancel]; rfl
      rw [hc1] at h1
      have h2 := congrArg wB⁻¹.1 h1
      have hc2 : wB⁻¹.1 (wB.1 (v⁻¹.1 x)) = v⁻¹.1 x := by
        change ((wB⁻¹ * wB).1 _) = _; rw [inv_mul_cancel]; rfl
      rw [hc2] at h2
      exact h2.symm
    have hcomm_eq : wA * wB * wA⁻¹ * wB⁻¹ = u * v * u⁻¹ * v⁻¹ := by
      apply Subtype.ext; ext x
      change (wA.1 (wB.1 (wA⁻¹.1 (wB⁻¹.1 x))) : ℝ) = (u.1 (v.1 (u⁻¹.1 (v⁻¹.1 x))) : ℝ)
      by_cases hxB : x.1 ∈ ⋃ j : Fin k, Set.Icc (p0 j) (q0 j)
      · have hv1 : (v⁻¹.1 x : ℝ) ∈ ⋃ j : Fin k, Set.Icc (p0 j) (q0 j) := by
          obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxB
          exact Set.mem_iUnion.mpr ⟨j, supportedIn_iUnion_mapsTo hp0_pos (fun i => (hp0q0 i).le)
            hq0_lt1 hdisj0 ((SupportedIn _).inv_mem hv_supp) j hxj⟩
        have hv1A : (v⁻¹.1 x : ℝ) ∈ ⋃ j : Fin k, Set.Icc (a j n₀) (b j n₀) :=
          Set.iUnion_mono (fun j => Set.Icc_subset_Icc (hpB_gt j m₀).le (hqB_lt j m₀).le) hv1
        have hu1 : (u⁻¹.1 (v⁻¹.1 x) : ℝ) ∈ ⋃ j : Fin k, Set.Icc (p0 j) (q0 j) := by
          obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hv1
          exact Set.mem_iUnion.mpr ⟨j, supportedIn_iUnion_mapsTo hp0_pos (fun i => (hp0q0 i).le)
            hq0_lt1 hdisj0 ((SupportedIn _).inv_mem hu_supp) j hxj⟩
        have hv2 : (v.1 (u⁻¹.1 (v⁻¹.1 x)) : ℝ) ∈ ⋃ j : Fin k, Set.Icc (p0 j) (q0 j) := by
          obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hu1
          exact Set.mem_iUnion.mpr ⟨j, supportedIn_iUnion_mapsTo hp0_pos (fun i => (hp0q0 i).le)
            hq0_lt1 hdisj0 hv_supp j hxj⟩
        have hv2A : (v.1 (u⁻¹.1 (v⁻¹.1 x)) : ℝ) ∈ ⋃ j : Fin k, Set.Icc (a j n₀) (b j n₀) :=
          Set.iUnion_mono (fun j => Set.Icc_subset_Icc (hpB_gt j m₀).le (hqB_lt j m₀).le) hv2
        rw [hwB_inv_eq_v x hxB, hwA_inv_eq_u _ hv1A, hwB_eq_v _ hu1, hwA_eq_u _ hv2A]
      · have hcomm_id : u.1 (v.1 (u⁻¹.1 (v⁻¹.1 x))) = x := by
          have hsupp : u * v * u⁻¹ * v⁻¹ ∈ SupportedIn (⋃ j : Fin k, Set.Icc (p0 j) (q0 j)) :=
            (SupportedIn _).mul_mem
              ((SupportedIn _).mul_mem ((SupportedIn _).mul_mem hu_supp hv_supp)
                ((SupportedIn _).inv_mem hu_supp))
              ((SupportedIn _).inv_mem hv_supp)
          exact hsupp x hxB
        rw [hcomm_id]
        by_cases hxA : x.1 ∈ ⋃ j : Fin k, Set.Icc (a j n₀) (b j n₀)
        · have hwBxA : (wB⁻¹.1 x : ℝ) ∈ ⋃ j : Fin k, Set.Icc (a j n₀) (b j n₀) := by
            obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxA
            exact Set.mem_iUnion.mpr ⟨j, supportedIn_iUnion_mapsTo hαB0 (fun i => (hαBβB i).le)
              hβB1 hdisjB ((SupportedIn _).inv_mem hwB_supp_A) j hxj⟩
          have hwBx_notB : (wB⁻¹.1 x : ℝ) ∉ ⋃ j : Fin k, Set.Icc (p0 j) (q0 j) := by
            intro hm
            have h1 := hwB_eq_v (wB⁻¹.1 x) hm
            have hc : wB.1 (wB⁻¹.1 x) = x := by
              change ((wB * wB⁻¹).1 x) = x; rw [mul_inv_cancel]; rfl
            rw [hc] at h1
            obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hm
            have hv_in : (v.1 (wB⁻¹.1 x) : ℝ) ∈ ⋃ i : Fin k, Set.Icc (p0 i) (q0 i) :=
              Set.mem_iUnion.mpr ⟨j, supportedIn_iUnion_mapsTo hp0_pos (fun i => (hp0q0 i).le)
                hq0_lt1 hdisj0 hv_supp j hxj⟩
            rw [← h1] at hv_in
            exact hxB hv_in
          rw [hwA_inv_eq_u _ hwBxA, ((SupportedIn _).inv_mem hu_supp) _ hwBx_notB]
          have hc : wB.1 (wB⁻¹.1 x) = x := by
            change ((wB * wB⁻¹).1 x) = x; rw [mul_inv_cancel]; rfl
          rw [hc, hwA_eq_u x hxA, hu_supp x hxB]
        · have h1 : wB⁻¹.1 x = x := ((SupportedIn _).inv_mem hwB_supp_A) x hxA
          have h2 : (wA⁻¹.1 x : ℝ) ∉ ⋃ j : Fin k, Set.Icc (a j n₀) (b j n₀) := by
            intro hm
            have h3 := hwA_maps_A (wA⁻¹.1 x) hm
            have hc : wA.1 (wA⁻¹.1 x) = x := by
              change ((wA * wA⁻¹).1 x) = x; rw [mul_inv_cancel]; rfl
            rw [hc] at h3; exact hxA h3
          rw [h1, hwB_supp_A _ h2]
          have hc : wA.1 (wA⁻¹.1 x) = x := by
            change ((wA * wA⁻¹).1 x) = x; rw [mul_inv_cancel]; rfl
          rw [hc]
    rw [← hcomm_eq]
    have h4 : φ (wA * wB) ∈ mulPow V₀ 4 := by
      rw [map_mul]; exact mul_mem_mulPow hwu_V hwv_V
    have h4' : φ (wA⁻¹ * wB⁻¹) ∈ mulPow V₀ 4 := by
      rw [map_mul, map_inv, map_inv]
      exact mul_mem_mulPow (inv_mem_mulPow hV₀_sym hwu_V) (inv_mem_mulPow hV₀_sym hwv_V)
    have h8 : φ (wA * wB * wA⁻¹ * wB⁻¹) ∈ mulPow V₀ 8 := by
      have : wA * wB * wA⁻¹ * wB⁻¹ = (wA * wB) * (wA⁻¹ * wB⁻¹) := by group
      rw [this, map_mul]
      exact mul_mem_mulPow h4 h4'
    exact h8
  -- Step 4: Construct `u_conj ∈ Metric.ball 1 ε` mapping each `[c j, d j]` into `(p' j, q' j)`.
  let l' : Fin k → ℝ := fun j => p' j + (q' j - p' j) / 3
  let r' : Fin k → ℝ := fun j => p' j + 2 * (q' j - p' j) / 3
  have hp'q' : ∀ j, p' j < q' j := fun j => by dsimp [p', q']; linarith [hp0q0 j]
  have hα_lt_l' : ∀ j, α j < l' j := fun j => by
    dsimp [l', p', q', p0, q0]; linarith [ha_gt j n₀, hpB_gt j m₀, hpBqB j m₀]
  have hl'_lt_r' : ∀ j, l' j < r' j := fun j => by dsimp [l', r']; linarith [hp'q' j]
  have hr'_lt_β : ∀ j, r' j < β j := fun j => by
    dsimp [r', p', q', p0, q0]; linarith [hb_lt j n₀, hqB_lt j m₀, hpBqB j m₀]
  let uj1 : Fin k → HomeoIccSubgroup := fun j =>
    pwl2 (α j) (c j) (l' j) (β j) (hα0 j).le (hαc j) (lt_trans (hcd j) (hdβ j))
      (hα_lt_l' j) (lt_trans (hl'_lt_r' j) (hr'_lt_β j)) (hβ1 j).le
  have hc_mem : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1 := fun j =>
    ⟨le_trans (hα0 j).le (hαc j).le, le_trans (hcd j).le (le_trans (hdβ j).le (hβ1 j).le)⟩
  have hd_mem : ∀ j, d j ∈ Set.Icc (0 : ℝ) 1 := fun j =>
    ⟨le_trans (hα0 j).le (le_trans (hαc j).le (hcd j).le), le_trans (hdβ j).le (hβ1 j).le⟩
  have huj1_c : ∀ j, ((uj1 j).1 ⟨c j, hc_mem j⟩ : ℝ) = l' j := fun j =>
    pwl2Fun_mid (hαc j)
  have huj1_d_gt : ∀ j, l' j < ((uj1 j).1 ⟨d j, hd_mem j⟩ : ℝ) := fun j => by
    rw [← huj1_c j]
    exact HomeoIccSubgroup.strictMono (uj1 j)
      (show (⟨c j, hc_mem j⟩ : UnitIcc) < ⟨d j, hd_mem j⟩ from hcd j)
  have huj1_d_lt : ∀ j, ((uj1 j).1 ⟨d j, hd_mem j⟩ : ℝ) < β j := fun j => by
    have hβ_mem : β j ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (hα0 j).le (hαβ j).le, (hβ1 j).le⟩
    have hfix := supportedIn_Icc_fixes_right
      (pwl2_mem_supportedIn _ _ _ _ _ _ : uj1 j ∈ SupportedIn _) hβ_mem (hβ1 j)
    have hlt := HomeoIccSubgroup.strictMono (uj1 j)
      (show (⟨d j, hd_mem j⟩ : UnitIcc) < ⟨β j, hβ_mem⟩ from hdβ j)
    rw [hfix] at hlt; exact hlt
  let uj2 : Fin k → HomeoIccSubgroup := fun j =>
    pwl2 (l' j) ((uj1 j).1 ⟨d j, hd_mem j⟩ : ℝ) (r' j) (β j)
      (le_trans (hα0 j).le (hα_lt_l' j).le) (huj1_d_gt j) (huj1_d_lt j)
      (hl'_lt_r' j) (hr'_lt_β j) (hβ1 j).le
  let uj : Fin k → HomeoIccSubgroup := fun j => uj2 j * uj1 j
  have huj_supp : ∀ j, uj j ∈ SupportedIn (Set.Icc (α j) (β j)) := fun j =>
    (SupportedIn _).mul_mem
      (supportedIn_mono (Set.Icc_subset_Icc (hα_lt_l' j).le (le_refl _))
        (pwl2_mem_supportedIn _ _ _ _ _ _))
      (pwl2_mem_supportedIn _ _ _ _ _ _)
  let u_conj : HomeoIccSubgroup := ((List.finRange k).map uj).prod
  have hu_conj_supp : u_conj ∈ SupportedIn (⋃ j : Fin k, Set.Icc (α j) (β j)) := by
    refine list_prod_mem_supportedIn ?_
    rintro w hw
    rw [List.mem_map] at hw
    obtain ⟨j, _, rfl⟩ := hw
    exact supportedIn_mono (Set.subset_iUnion (fun i => Set.Icc (α i) (β i)) j) (huj_supp j)
  have hu_conj_ball : u_conj ∈ Metric.ball (1 : HomeoIccSubgroup) ε := by
    rw [Metric.mem_ball]
    have hpt : ∀ (g : HomeoIccSubgroup),
        g ∈ SupportedIn (⋃ j : Fin k, Set.Icc (α j) (β j)) →
        ∀ x : UnitIcc, |(g.1 x : ℝ) - x.1| < ε / 2 := by
      intro g hg x
      by_cases hx : ∃ j : Fin k, x.1 ∈ Set.Icc (α j) (β j)
      · obtain ⟨j, hxj⟩ := hx
        have hgx := supportedIn_iUnion_mapsTo hα0 (fun i => (hαβ i).le) hβ1 hdisjM hg j hxj
        rw [abs_lt]
        exact ⟨by linarith [hgx.1, hxj.2, hlen j], by linarith [hgx.2, hxj.1, hlen j]⟩
      · push Not at hx
        have hnot : x.1 ∉ ⋃ j : Fin k, Set.Icc (α j) (β j) := by
          simp only [mem_iUnion, not_exists]; exact hx
        rw [hg x hnot, sub_self, abs_zero]
        exact half_pos hε
    have hlt := HomeoIccSubgroup.dist_lt_of_pointwise u_conj 1 (half_pos hε)
      (hpt u_conj hu_conj_supp) (hpt u_conj⁻¹ ((SupportedIn _).inv_mem hu_conj_supp))
    linarith
  have hu_conj_c : ∀ j, (u_conj.1 ⟨c j, hc_mem j⟩ : ℝ) = l' j := by
    intro j
    have h1 := finRange_prod_apply_of_disjoint hα0 (fun i => (hαβ i).le) hβ1 hdisjM uj huj_supp j
      (x := ⟨c j, hc_mem j⟩) ⟨(hαc j).le, le_trans (hcd j).le (hdβ j).le⟩
    change (u_conj.1 ⟨c j, hc_mem j⟩ : ℝ) = l' j
    rw [h1]
    change ((uj2 j).1 ((uj1 j).1 ⟨c j, hc_mem j⟩) : ℝ) = l' j
    rw [pwl2_apply, huj1_c j, pwl2Fun_le_left (le_refl _)]
  have hu_conj_d : ∀ j, (u_conj.1 ⟨d j, hd_mem j⟩ : ℝ) = r' j := by
    intro j
    have h1 := finRange_prod_apply_of_disjoint hα0 (fun i => (hαβ i).le) hβ1 hdisjM uj huj_supp j
      (x := ⟨d j, hd_mem j⟩) ⟨le_trans (hαc j).le (hcd j).le, (hdβ j).le⟩
    change (u_conj.1 ⟨d j, hd_mem j⟩ : ℝ) = r' j
    rw [h1]
    change ((uj2 j).1 ((uj1 j).1 ⟨d j, hd_mem j⟩) : ℝ) = r' j
    rw [pwl2_apply, pwl2Fun_mid (huj1_d_gt j)]
  -- Step 5: Pick `w ∈ φ ⁻¹' mulPow V₀ 4` close to `u_conj` so `w([c j, d j]) ⊆ [p' j, q' j]`.
  let η : ℝ := if hk : k = 0 then 1 else
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩)
      (fun j => (q' j - p' j) / 4)
  have hη_pos : 0 < η := by
    dsimp [η]
    split_ifs with hk
    · norm_num
    · rw [Finset.lt_inf'_iff]; intro j _; linarith [hp'q' j]
  obtain ⟨w, hw_V, hw_ball⟩ := Metric.mem_closure_iff.mp (hdense hu_conj_ball) η hη_pos
  have hw_c : ∀ j, p' j < (w.1 ⟨c j, hc_mem j⟩ : ℝ) := by
    intro j
    have hd := HomeoIccSubgroup.dist_apply_le_dist u_conj w ⟨c j, hc_mem j⟩
    rw [hu_conj_c j] at hd
    have hηj : η ≤ (q' j - p' j) / 4 := by
      dsimp [η]
      have hne0 : k ≠ 0 := by intro hk; subst hk; exact j.elim0
      simp only [hne0, ↓reduceDIte]
      exact Finset.inf'_le _ (Finset.mem_univ j)
    have hlt : |l' j - (w.1 ⟨c j, hc_mem j⟩ : ℝ)| < (q' j - p' j) / 4 :=
      lt_of_le_of_lt hd (lt_of_lt_of_le hw_ball hηj)
    dsimp [l'] at hlt
    linarith [(abs_lt.mp hlt).2]
  have hw_d : ∀ j, (w.1 ⟨d j, hd_mem j⟩ : ℝ) < q' j := by
    intro j
    have hd := HomeoIccSubgroup.dist_apply_le_dist u_conj w ⟨d j, hd_mem j⟩
    rw [hu_conj_d j] at hd
    have hηj : η ≤ (q' j - p' j) / 4 := by
      dsimp [η]
      have hne0 : k ≠ 0 := by intro hk; subst hk; exact j.elim0
      simp only [hne0, ↓reduceDIte]
      exact Finset.inf'_le _ (Finset.mem_univ j)
    have hlt : |r' j - (w.1 ⟨d j, hd_mem j⟩ : ℝ)| < (q' j - p' j) / 4 :=
      lt_of_le_of_lt hd (lt_of_lt_of_le hw_ball hηj)
    dsimp [r'] at hlt
    linarith [(abs_lt.mp hlt).1]
  have hconj_supp : w * f * w⁻¹ ∈ SupportedIn (⋃ j : Fin k, Set.Icc (p' j) (q' j)) := by
    intro x hx
    have hwinv_not : (w⁻¹.1 x : ℝ) ∉ ⋃ j : Fin k, Set.Icc (c j) (d j) := by
      simp only [mem_iUnion, not_exists]
      intro j hmem
      apply hx
      refine Set.mem_iUnion.mpr ⟨j, ?_, ?_⟩
      · have h1 : (w.1 ⟨c j, hc_mem j⟩ : ℝ) ≤ (w.1 (w⁻¹.1 x) : ℝ) :=
          (HomeoIccSubgroup.strictMono w).monotone
            (show (⟨c j, hc_mem j⟩ : UnitIcc) ≤ w⁻¹.1 x from hmem.1)
        have hc : w.1 (w⁻¹.1 x) = x := by
          change ((w * w⁻¹).1 x) = x; rw [mul_inv_cancel]; rfl
        rw [hc] at h1
        linarith [hw_c j]
      · have h2 : (w.1 (w⁻¹.1 x) : ℝ) ≤ (w.1 ⟨d j, hd_mem j⟩ : ℝ) :=
          (HomeoIccSubgroup.strictMono w).monotone
            (show w⁻¹.1 x ≤ ⟨d j, hd_mem j⟩ from hmem.2)
        have hc : w.1 (w⁻¹.1 x) = x := by
          change ((w * w⁻¹).1 x) = x; rw [mul_inv_cancel]; rfl
        rw [hc] at h2
        linarith [hw_d j]
    change w.1 (f.1 (w⁻¹.1 x)) = x
    rw [hf _ hwinv_not]
    change ((w * w⁻¹).1 x) = x; rw [mul_inv_cancel]; rfl
  have hconj_V : φ (w * f * w⁻¹) ∈ mulPow V₀ 8 := hmid_in_V0_8 _ hconj_supp
  have hf_eq : f = w⁻¹ * (w * f * w⁻¹) * w := by group
  rw [hf_eq, map_mul, map_mul, map_inv]
  have h12 : (φ w)⁻¹ * φ (w * f * w⁻¹) ∈ mulPow V₀ 12 :=
    mul_mem_mulPow (inv_mem_mulPow hV₀_sym hw_V) hconj_V
  exact mul_mem_mulPow h12 hw_V

end AutomaticContinuityCore

section FragmentationAndMainTheorem

/-- **Even-odd splitting of a homeomorphism fixing grid endpoints**:
Given `hL` supported in `[a 0, b (m - 1)]` fixing every endpoint of a partition
`a 0 < b 0 = a 1 < b 1 = ... < b (m - 1)`, `hL` factors as `hLeven * hLodd` supported
on the even-indexed and odd-indexed intervals respectively. -/
private theorem split_even_odd_pieces
    {M : ℕ} (hM : 0 < M) {aL bL : Fin M → ℝ}
    (haL_gt0 : ∀ m, 0 < aL m) (haL_lt_bL : ∀ m, aL m < bL m) (hbL_lt1 : ∀ m, bL m < 1)
    (hstep : ∀ m₁ m₂ : Fin M, m₁.1 < m₂.1 → bL m₁ ≤ aL m₂)
    (hadj : ∀ m : Fin M, ∀ hm : m.1 + 1 < M, bL m = aL ⟨m.1 + 1, hm⟩)
    {hL : HomeoIccSubgroup}
    (hhL_supp : hL ∈ SupportedIn (Set.Icc (aL ⟨0, hM⟩) (bL ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩)))
    (hhL_fix_aL : ∀ m : Fin M,
      hL.1 ⟨aL m, (haL_gt0 m).le, (lt_trans (haL_lt_bL m) (hbL_lt1 m)).le⟩ =
      ⟨aL m, (haL_gt0 m).le, (lt_trans (haL_lt_bL m) (hbL_lt1 m)).le⟩)
    (hhL_fix_bL : ∀ m : Fin M,
      hL.1 ⟨bL m, (lt_trans (haL_gt0 m) (haL_lt_bL m)).le, (hbL_lt1 m).le⟩ =
      ⟨bL m, (lt_trans (haL_gt0 m) (haL_lt_bL m)).le, (hbL_lt1 m).le⟩) :
    ∃ hLeven hLodd : HomeoIccSubgroup,
      hLeven ∈ SupportedIn (⋃ j : Fin ((M + 1) / 2),
        Set.Icc (aL ⟨2 * j.1, by omega⟩) (bL ⟨2 * j.1, by omega⟩)) ∧
      hLodd ∈ SupportedIn (⋃ j : Fin (M / 2),
        Set.Icc (aL ⟨2 * j.1 + 1, by omega⟩) (bL ⟨2 * j.1 + 1, by omega⟩)) ∧
      hL = hLeven * hLodd := by
  let ke : ℕ := (M + 1) / 2
  let ko : ℕ := M / 2
  let idxE : Fin ke → Fin M := fun j => ⟨2 * j.1, by omega⟩
  let idxO : Fin ko → Fin M := fun j => ⟨2 * j.1 + 1, by omega⟩
  have hlt_strict : ∀ m₁ m₂ : Fin M, m₁.1 + 2 ≤ m₂.1 → bL m₁ < aL m₂ := by
    intro m₁ m₂ h2
    have hmid_lt : m₁.1 + 1 < M := by omega
    have h1 : bL m₁ ≤ aL ⟨m₁.1 + 1, hmid_lt⟩ := hstep m₁ ⟨m₁.1 + 1, hmid_lt⟩ (by dsimp; omega)
    have h2' : bL ⟨m₁.1 + 1, hmid_lt⟩ ≤ aL m₂ := hstep ⟨m₁.1 + 1, hmid_lt⟩ m₂ (by dsimp; omega)
    linarith [haL_lt_bL ⟨m₁.1 + 1, hmid_lt⟩]
  have hdisjE : ∀ i j : Fin ke, i ≠ j →
      Disjoint (Set.Icc (aL (idxE i)) (bL (idxE i))) (Set.Icc (aL (idxE j)) (bL (idxE j))) := by
    intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · linarith [hlt_strict (idxE i) (idxE j) (by dsimp [idxE]; omega), hxi.2, hxj.1]
    · linarith [hlt_strict (idxE j) (idxE i) (by dsimp [idxE]; omega), hxj.2, hxi.1]
  have hdisjO : ∀ i j : Fin ko, i ≠ j →
      Disjoint (Set.Icc (aL (idxO i)) (bL (idxO i))) (Set.Icc (aL (idxO j)) (bL (idxO j))) := by
    intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · linarith [hlt_strict (idxO i) (idxO j) (by dsimp [idxO]; omega), hxi.2, hxj.1]
    · linarith [hlt_strict (idxO j) (idxO i) (by dsimp [idxO]; omega), hxj.2, hxi.1]
  let piece : Fin M → HomeoIccSubgroup := fun m =>
    restrictToIcc hL (haL_gt0 m).le (haL_lt_bL m) (hbL_lt1 m).le (hhL_fix_aL m) (hhL_fix_bL m)
  have hpiece_supp : ∀ m, piece m ∈ SupportedIn (Set.Icc (aL m) (bL m)) := fun m =>
    restrictToIcc_mem_supportedIn _ _ _ _ _ _
  have hpiece_apply : ∀ m (x : UnitIcc), x.1 ∈ Set.Icc (aL m) (bL m) → (piece m).1 x = hL.1 x :=
    fun m _ hx => restrictToIcc_apply_mem _ _ _ _ _ _ hx
  let hLeven : HomeoIccSubgroup := ((List.finRange ke).map (fun j => piece (idxE j))).prod
  let hLodd : HomeoIccSubgroup := ((List.finRange ko).map (fun j => piece (idxO j))).prod
  have hLeven_supp : hLeven ∈ SupportedIn (⋃ j : Fin ke, Set.Icc (aL (idxE j)) (bL (idxE j))) := by
    refine list_prod_mem_supportedIn ?_
    rintro w hw; rw [List.mem_map] at hw; obtain ⟨j, _, rfl⟩ := hw
    exact supportedIn_mono (Set.subset_iUnion _ j) (hpiece_supp (idxE j))
  have hLodd_supp : hLodd ∈ SupportedIn (⋃ j : Fin ko, Set.Icc (aL (idxO j)) (bL (idxO j))) := by
    refine list_prod_mem_supportedIn ?_
    rintro w hw; rw [List.mem_map] at hw; obtain ⟨j, _, rfl⟩ := hw
    exact supportedIn_mono (Set.subset_iUnion _ j) (hpiece_supp (idxO j))
  refine ⟨hLeven, hLodd, hLeven_supp, hLodd_supp, ?_⟩
  have hcover : ∀ x : ℝ, x ∈ Set.Icc (aL ⟨0, hM⟩) (bL ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) →
      ∃ m : Fin M, x ∈ Set.Icc (aL m) (bL m) := by
    intro x hx
    have hEx : ∃ m : ℕ, ∃ hm : m < M, x ≤ bL ⟨m, hm⟩ :=
      ⟨M - 1, Nat.sub_lt hM zero_lt_one, hx.2⟩
    let m0 := Nat.find hEx
    obtain ⟨hm0_lt, hm0_le⟩ := Nat.find_spec hEx
    refine ⟨⟨m0, hm0_lt⟩, ?_, hm0_le⟩
    by_cases h0 : m0 = 0
    · have : (⟨m0, hm0_lt⟩ : Fin M) = ⟨0, hM⟩ := Fin.ext h0
      rw [this]; exact hx.1
    · have hprev_lt : m0 - 1 < M := by omega
      have hprev_not : ¬ x ≤ bL ⟨m0 - 1, hprev_lt⟩ := fun hle =>
        Nat.find_min hEx (by omega : m0 - 1 < m0) ⟨hprev_lt, hle⟩
      push Not at hprev_not
      have hEq : bL ⟨m0 - 1, hprev_lt⟩ = aL ⟨m0, hm0_lt⟩ := by
        have h := hadj ⟨m0 - 1, hprev_lt⟩ (by dsimp; omega)
        have hidx : (⟨m0 - 1 + 1, by omega⟩ : Fin M) = ⟨m0, hm0_lt⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at h; exact h
      rw [← hEq]; exact hprev_not.le
  apply Subtype.ext; ext x
  change (hL.1 x : ℝ) = (hLeven.1 (hLodd.1 x) : ℝ)
  by_cases hxq : x.1 ∈ Set.Icc (aL ⟨0, hM⟩) (bL ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩)
  · obtain ⟨m, hxm⟩ := hcover x.1 hxq
    by_cases hpar : m.1 % 2 = 0
    · let j : Fin ke := ⟨m.1 / 2, by omega⟩
      have hidx : idxE j = m := Fin.ext (by dsimp [idxE, j]; omega)
      rw [← hidx] at hxm
      have hLodd_x : hLodd.1 x = x := by
        by_cases hxO : ∃ i : Fin ko, x.1 ∈ Set.Icc (aL (idxO i)) (bL (idxO i))
        · obtain ⟨i, hxi⟩ := hxO
          rw [finRange_prod_apply_of_disjoint
            (fun t => haL_gt0 (idxO t)) (fun t => (haL_lt_bL (idxO t)).le)
            (fun t => hbL_lt1 (idxO t)) hdisjO _ (fun t => hpiece_supp (idxO t)) i hxi,
            hpiece_apply (idxO i) x hxi]
          have hne : idxO i ≠ idxE j := by
            intro h; have := congrArg Fin.val h; dsimp [idxO, idxE] at this; omega
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hxb : x.1 = bL (idxO i) :=
              le_antisymm hxi.2 (le_trans (hstep (idxO i) (idxE j) hlt) hxm.1)
            have hx_eq : x = ⟨bL (idxO i), (lt_trans (haL_gt0 _) (haL_lt_bL _)).le, (hbL_lt1 _).le⟩ :=
              Subtype.ext hxb
            rw [hx_eq, hhL_fix_bL]
          · have hxa : x.1 = aL (idxO i) :=
              le_antisymm (le_trans hxm.2 (hstep (idxE j) (idxO i) hgt)) hxi.1
            have hx_eq : x = ⟨aL (idxO i), (haL_gt0 _).le, (lt_trans (haL_lt_bL _) (hbL_lt1 _)).le⟩ :=
              Subtype.ext hxa
            rw [hx_eq, hhL_fix_aL]
        · push Not at hxO
          exact hLodd_supp x (by simp only [mem_iUnion, not_exists]; exact hxO)
      rw [hLodd_x, finRange_prod_apply_of_disjoint
        (fun t => haL_gt0 (idxE t)) (fun t => (haL_lt_bL (idxE t)).le)
        (fun t => hbL_lt1 (idxE t)) hdisjE _ (fun t => hpiece_supp (idxE t)) j hxm,
        hpiece_apply (idxE j) x hxm]
    · let j : Fin ko := ⟨m.1 / 2, by omega⟩
      have hidx : idxO j = m := Fin.ext (by dsimp [idxO, j]; omega)
      rw [← hidx] at hxm
      have hLodd_x : hLodd.1 x = hL.1 x := by
        rw [finRange_prod_apply_of_disjoint
          (fun t => haL_gt0 (idxO t)) (fun t => (haL_lt_bL (idxO t)).le)
          (fun t => hbL_lt1 (idxO t)) hdisjO _ (fun t => hpiece_supp (idxO t)) j hxm,
          hpiece_apply (idxO j) x hxm]
      have hy_in : (hL.1 x : ℝ) ∈ Set.Icc (aL (idxO j)) (bL (idxO j)) := by
        rw [← hpiece_apply (idxO j) x hxm]
        exact supportedIn_Icc_mapsTo (hpiece_supp (idxO j))
          (haL_gt0 (idxO j)) (haL_lt_bL (idxO j)).le (hbL_lt1 (idxO j)) hxm
      rw [hLodd_x]
      by_cases hyE : ∃ i : Fin ke, (hL.1 x : ℝ) ∈ Set.Icc (aL (idxE i)) (bL (idxE i))
      · obtain ⟨i, hyi⟩ := hyE
        rw [finRange_prod_apply_of_disjoint
          (fun t => haL_gt0 (idxE t)) (fun t => (haL_lt_bL (idxE t)).le)
          (fun t => hbL_lt1 (idxE t)) hdisjE _ (fun t => hpiece_supp (idxE t)) i hyi,
          hpiece_apply (idxE i) (hL.1 x) hyi]
        have hne : idxE i ≠ idxO j := by
          intro h; have := congrArg Fin.val h; dsimp [idxO, idxE] at this; omega
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hyb : (hL.1 x : ℝ) = bL (idxE i) :=
            le_antisymm hyi.2 (le_trans (hstep (idxE i) (idxO j) hlt) hy_in.1)
          have hy_eq : hL.1 x = ⟨bL (idxE i), (lt_trans (haL_gt0 _) (haL_lt_bL _)).le, (hbL_lt1 _).le⟩ :=
            Subtype.ext hyb
          rw [hy_eq, hhL_fix_bL]
        · have hya : (hL.1 x : ℝ) = aL (idxE i) :=
            le_antisymm (le_trans hy_in.2 (hstep (idxO j) (idxE i) hgt)) hyi.1
          have hy_eq : hL.1 x = ⟨aL (idxE i), (haL_gt0 _).le, (lt_trans (haL_lt_bL _) (hbL_lt1 _)).le⟩ :=
            Subtype.ext hya
          rw [hy_eq, hhL_fix_aL]
      · push Not at hyE
        rw [hLeven_supp (hL.1 x) (by simp only [mem_iUnion, not_exists]; exact hyE)]
  · have hnot_all : ∀ m : Fin M, x.1 ∉ Set.Icc (aL m) (bL m) := by
      intro m hmem
      apply hxq
      constructor
      · by_cases hm0 : m.1 = 0
        · have : m = ⟨0, hM⟩ := Fin.ext hm0; rw [← this]; exact hmem.1
        · exact le_trans (haL_lt_bL ⟨0, hM⟩).le (le_trans (hstep ⟨0, hM⟩ m (by dsimp; omega)) hmem.1)
      · by_cases hm1 : m.1 = M - 1
        · have : m = ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ := Fin.ext hm1
          rw [← this]; exact hmem.2
        · exact le_trans hmem.2 (le_trans (hstep m ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ (by dsimp; omega))
            (haL_lt_bL _).le)
    have hnotE : x.1 ∉ ⋃ j : Fin ke, Set.Icc (aL (idxE j)) (bL (idxE j)) := by
      simp only [mem_iUnion, not_exists]; intro j; exact hnot_all (idxE j)
    have hnotO : x.1 ∉ ⋃ j : Fin ko, Set.Icc (aL (idxO j)) (bL (idxO j)) := by
      simp only [mem_iUnion, not_exists]; intro j; exact hnot_all (idxO j)
    rw [hhL_supp x hxq, hLodd_supp x hnotO, hLeven_supp x hnotE]

/-- **Continuity on `SupportedIn [1/4, 3/4]`**:
Any abstract group homomorphism `φ : HomeoIccSubgroup →* H` into a separable topological group `H`
is continuous on the subgroup `SupportedIn (Set.Icc (1/4) (3/4))`. -/
private theorem continuous_on_supported_quarter
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SeparableSpace H]
    (φ : HomeoIccSubgroup →* H) :
    Continuous (fun u : SupportedIn (Set.Icc ((1 : ℝ) / 4) (3 / 4)) => φ u.1) := by
  let ψ : SupportedIn (Set.Icc ((1 : ℝ) / 4) (3 / 4)) →* H := φ.comp (SupportedIn _).subtype
  refine continuous_of_continuousAt_one ψ ?_
  rw [ContinuousAt, map_one, Filter.tendsto_iff_forall_eventually_mem]
  intro V hV
  obtain ⟨V₀, hV₀_open, h1V₀, hV₀_sym, hV₀_sub⟩ := exists_symm_open_nhds_mulPow hV 6
  obtain ⟨ε, hε_pos, hdense⟩ := baire_dense_ball φ hV₀_open h1V₀ hV₀_sym
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (4 / ε) 4)
  let N : ℕ := max N₀ 2
  have hN_gt4 : (4 : ℝ) < (N : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 2))
  have hN_gtε : 4 / ε < (N : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 2))
  let δ : ℝ := 1 / (4 * (N : ℝ))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt_ε : δ < ε / 16 := by
    dsimp [δ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 4 < (N : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hN_gtε
    linarith
  have hδ_lt_16 : δ < 1 / 16 := by
    dsimp [δ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let p : ℕ → ℝ := fun k => 1 / 4 + (k : ℝ) * δ
  have hp0 : p 0 = 1 / 4 := by simp [p]
  have hp2N : p (2 * N) = 3 / 4 := by
    dsimp [p, δ]
    have hN0 : (N : ℝ) ≠ 0 := by linarith
    push_cast; field_simp; ring
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ / 4, by positivity, fun u hu_ball => ?_⟩
  change φ u.1 ∈ V
  have hu_dist : dist u.1 1 < δ / 4 := by simpa [Subtype.dist_eq] using hu_ball
  -- Factor 1: `hR` matching `u` on all odd grid points `p (2j + 1)`.
  let cR : Fin N → ℝ := fun j => p (2 * j.1 + 1) - δ / 3
  let dR : Fin N → ℝ := fun j => p (2 * j.1 + 1) + δ / 3
  let αR : Fin N → ℝ := fun j => p (2 * j.1 + 1) - 2 * δ / 3
  let βR : Fin N → ℝ := fun j => p (2 * j.1 + 1) + 2 * δ / 3
  have hp_odd_mem : ∀ j : Fin N, p (2 * j.1 + 1) ∈ Set.Icc (0 : ℝ) 1 := fun j => by
    have hj : ((2 * j.1 + 1 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * j.1 + 1 ≤ 2 * N)
    constructor
    · dsimp [p]; positivity
    · have : p (2 * j.1 + 1) ≤ p (2 * N) := by dsimp [p]; nlinarith
      linarith [hp2N]
  have hαR0 : ∀ j : Fin N, 0 < αR j := fun j => by dsimp [αR, p]; nlinarith [hδ_lt_16]
  have hαRcR : ∀ j : Fin N, αR j < cR j := fun j => by dsimp [αR, cR]; linarith
  have hcRdR : ∀ j : Fin N, cR j < dR j := fun j => by dsimp [cR, dR]; linarith
  have hdRβR : ∀ j : Fin N, dR j < βR j := fun j => by dsimp [dR, βR]; linarith
  have hβR1 : ∀ j : Fin N, βR j < 1 := fun j => by
    have hj : ((2 * j.1 + 1 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * j.1 + 1 ≤ 2 * N)
    have hp_le : p (2 * j.1 + 1) ≤ 3 / 4 := by rw [← hp2N]; dsimp [p]; nlinarith
    dsimp [βR]; linarith [hδ_lt_16]
  have hlenR : ∀ j : Fin N, βR j - αR j < ε / 2 := fun j => by dsimp [αR, βR]; linarith [hδ_lt_ε]
  have hdisjR : ∀ i j : Fin N, i ≠ j →
      Disjoint (Set.Icc (αR i) (βR i)) (Set.Icc (αR j) (βR j)) := by
    intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hstep : ((2 * i.1 + 1 : ℕ) : ℝ) + 2 ≤ ((2 * j.1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * i.1 + 1 + 2 ≤ 2 * j.1 + 1)
      dsimp [αR, βR, p] at hxi hxj
      nlinarith [hxi.2, hxj.1]
    · have hstep : ((2 * j.1 + 1 : ℕ) : ℝ) + 2 ≤ ((2 * i.1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * j.1 + 1 + 2 ≤ 2 * i.1 + 1)
      dsimp [αR, βR, p] at hxi hxj
      nlinarith [hxj.2, hxi.1]
  have hu_odd_in : ∀ j : Fin N,
      cR j < (u.1.1 ⟨p (2 * j.1 + 1), hp_odd_mem j⟩ : ℝ) ∧
      (u.1.1 ⟨p (2 * j.1 + 1), hp_odd_mem j⟩ : ℝ) < dR j := by
    intro j
    have hd := HomeoIccSubgroup.dist_apply_le_dist u.1 1 ⟨p (2 * j.1 + 1), hp_odd_mem j⟩
    have hlt : |(u.1.1 ⟨p (2 * j.1 + 1), hp_odd_mem j⟩ : ℝ) - p (2 * j.1 + 1)| < δ / 4 :=
      lt_of_le_of_lt hd hu_dist
    dsimp [cR, dR]
    exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
  let fR : Fin N → HomeoIccSubgroup := fun j =>
    pwl2 (cR j) (p (2 * j.1 + 1)) (u.1.1 ⟨p (2 * j.1 + 1), hp_odd_mem j⟩ : ℝ) (dR j)
      (lt_trans (hαR0 j) (hαRcR j)).le (by dsimp [cR]; linarith) (by dsimp [dR]; linarith)
      (hu_odd_in j).1 (hu_odd_in j).2 (lt_trans (hdRβR j) (hβR1 j)).le
  have hfR_supp : ∀ j : Fin N, fR j ∈ SupportedIn (Set.Icc (cR j) (dR j)) := fun j =>
    pwl2_mem_supportedIn _ _ _ _ _ _
  let hR : HomeoIccSubgroup := ((List.finRange N).map fR).prod
  have hhR_supp : hR ∈ SupportedIn (⋃ j : Fin N, Set.Icc (cR j) (dR j)) := by
    refine list_prod_mem_supportedIn ?_
    rintro w hw; rw [List.mem_map] at hw; obtain ⟨j, _, rfl⟩ := hw
    exact supportedIn_mono (Set.subset_iUnion (fun i => Set.Icc (cR i) (dR i)) j) (hfR_supp j)
  have hhR_supp_q : hR ∈ SupportedIn (Set.Icc ((1 : ℝ) / 4) (3 / 4)) := by
    refine supportedIn_mono ?_ hhR_supp
    refine Set.iUnion_subset fun j => Set.Icc_subset_Icc ?_ ?_
    · dsimp [cR, p]; push_cast; nlinarith
    · have hj : ((2 * j.1 + 1 : ℕ) : ℝ) + 1 ≤ ((2 * N : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * j.1 + 1 + 1 ≤ 2 * N)
      rw [← hp2N]; dsimp [dR, p]; nlinarith
  have hφ_hR : φ hR ∈ mulPow V₀ 16 :=
    prod_supported_in_V0_16 φ hV₀_open h1V₀ hV₀_sym hε_pos hdense
      hαR0 hαRcR hcRdR hdRβR hβR1 hlenR hdisjR hhR_supp
  -- Remainder `hL := hR⁻¹ * u.1` fixes `[0, 1/4]`, `[3/4, 1]`, and every odd grid point `p (2j+1)`.
  let hL : HomeoIccSubgroup := hR⁻¹ * u.1
  have hhL_supp_q : hL ∈ SupportedIn (Set.Icc ((1 : ℝ) / 4) (3 / 4)) :=
    (SupportedIn _).mul_mem ((SupportedIn _).inv_mem hhR_supp_q) u.2
  have hhL_fix_odd : ∀ j : Fin N,
      hL.1 ⟨p (2 * j.1 + 1), hp_odd_mem j⟩ = ⟨p (2 * j.1 + 1), hp_odd_mem j⟩ := by
    intro j
    have hdisj_cR : ∀ i₁ i₂ : Fin N, i₁ ≠ i₂ →
        Disjoint (Set.Icc (cR i₁) (dR i₁)) (Set.Icc (cR i₂) (dR i₂)) := fun i₁ i₂ hne =>
      Disjoint.mono (Set.Icc_subset_Icc (hαRcR i₁).le (hdRβR i₁).le)
        (Set.Icc_subset_Icc (hαRcR i₂).le (hdRβR i₂).le) (hdisjR i₁ i₂ hne)
    have hhR_odd : hR.1 ⟨p (2 * j.1 + 1), hp_odd_mem j⟩ =
        u.1.1 ⟨p (2 * j.1 + 1), hp_odd_mem j⟩ := by
      have h1 := finRange_prod_apply_of_disjoint
        (fun i => lt_trans (hαR0 i) (hαRcR i)) (fun i => (hcRdR i).le)
        (fun i => lt_trans (hdRβR i) (hβR1 i)) hdisj_cR fR hfR_supp j
        (x := ⟨p (2 * j.1 + 1), hp_odd_mem j⟩) ⟨by dsimp [cR]; linarith, by dsimp [dR]; linarith⟩
      apply Subtype.ext
      rw [h1, pwl2_apply, pwl2Fun_mid (by dsimp [cR]; linarith)]
    change hR⁻¹.1 (u.1.1 ⟨p (2 * j.1 + 1), hp_odd_mem j⟩) = _
    rw [← hhR_odd]
    change ((hR⁻¹ * hR).1 _) = _; rw [inv_mul_cancel]; rfl
  -- Partition `[1/4, 3/4]` into `N + 1` intervals `[aL m, bL m]` (`m : Fin (N + 1)`).
  let aL : Fin (N + 1) → ℝ := fun m => if m.1 = 0 then p 0 else p (2 * m.1 - 1)
  let bL : Fin (N + 1) → ℝ := fun m => if m.1 = N then p (2 * N) else p (2 * m.1 + 1)
  have haL_ge_q : ∀ m : Fin (N + 1), (1 : ℝ) / 4 ≤ aL m := fun m => by
    dsimp [aL]; split_ifs with hm
    · rw [hp0]
    · dsimp [p]; have : 0 ≤ ((2 * m.1 - 1 : ℕ) : ℝ) * δ := by positivity
      linarith
  have hbL_le_q : ∀ m : Fin (N + 1), bL m ≤ (3 : ℝ) / 4 := fun m => by
    dsimp [bL]; split_ifs with hm
    · rw [hp2N]
    · rw [← hp2N]; dsimp [p]
      have : ((2 * m.1 + 1 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * m.1 + 1 ≤ 2 * N)
      nlinarith
  have haL_lt_bL : ∀ m : Fin (N + 1), aL m < bL m := fun m => by
    dsimp [aL, bL]
    split_ifs with h1 h2
    · omega
    · dsimp [p]; push_cast; nlinarith
    · have h1' : ((2 * m.1 - 1 : ℕ) : ℝ) < ((2 * N : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * m.1 - 1 < 2 * N)
      dsimp [p]; nlinarith
    · have h1' : ((2 * m.1 - 1 : ℕ) : ℝ) < ((2 * m.1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * m.1 - 1 < 2 * m.1 + 1)
      dsimp [p]; nlinarith
  have hlenL : ∀ m : Fin (N + 1), bL m - aL m ≤ 2 * δ := fun m => by
    dsimp [aL, bL]
    have hN0 : N ≠ 0 := by omega
    by_cases h1 : m.1 = N <;> by_cases h2 : m.1 = 0
    · omega
    · simp only [h1, hN0, ↓reduceIte]; dsimp [p]
      have hsub : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
        have : 1 ≤ 2 * N := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      rw [hsub]; push_cast; linarith
    · simp only [h2, hN0.symm, ↓reduceIte]; dsimp [p]; push_cast; linarith
    · simp only [h1, h2, ↓reduceIte]; dsimp [p]
      have hsub : ((2 * m.1 - 1 : ℕ) : ℝ) = 2 * (m.1 : ℝ) - 1 := by
        have : 1 ≤ 2 * m.1 := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      rw [hsub]; push_cast; linarith
  have hstepL : ∀ m₁ m₂ : Fin (N + 1), m₁.1 < m₂.1 → bL m₁ ≤ aL m₂ := by
    intro m₁ m₂ hlt
    have hm1_ne : m₁.1 ≠ N := by omega
    have hm2_ne : m₂.1 ≠ 0 := by omega
    dsimp [aL, bL]; simp only [hm1_ne, hm2_ne, ↓reduceIte]; dsimp [p]
    have h1 : ((2 * m₁.1 + 1 : ℕ) : ℝ) ≤ ((2 * m₂.1 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * m₁.1 + 1 ≤ 2 * m₂.1 - 1)
    nlinarith
  have hadjL : ∀ m : Fin (N + 1), ∀ hm : m.1 + 1 < N + 1, bL m = aL ⟨m.1 + 1, hm⟩ := by
    intro m hm
    have h1 : m.1 ≠ N := by omega
    dsimp [aL, bL]; simp only [h1, ↓reduceIte]
    exact congrArg p (by omega)
  have hgap : ∀ m₁ m₂ : Fin (N + 1), m₁.1 + 2 ≤ m₂.1 → bL m₁ + δ ≤ aL m₂ := by
    intro m₁ m₂ hlt
    have hm1_ne : m₁.1 ≠ N := by omega
    have hm2_ne : m₂.1 ≠ 0 := by omega
    dsimp [aL, bL]; simp only [hm1_ne, hm2_ne, ↓reduceIte]; dsimp [p]
    have h1 : ((2 * m₁.1 + 1 : ℕ) : ℝ) + 1 ≤ ((2 * m₂.1 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * m₁.1 + 1 + 1 ≤ 2 * m₂.1 - 1)
    nlinarith
  have haL_gt0 : ∀ m : Fin (N + 1), 0 < aL m := fun m => by linarith [haL_ge_q m]
  have hbL_lt1 : ∀ m : Fin (N + 1), bL m < 1 := fun m => by linarith [hbL_le_q m]
  have hhL_fix_aL : ∀ m : Fin (N + 1),
      hL.1 ⟨aL m, (haL_gt0 m).le, (lt_trans (haL_lt_bL m) (hbL_lt1 m)).le⟩ =
      ⟨aL m, (haL_gt0 m).le, (lt_trans (haL_lt_bL m) (hbL_lt1 m)).le⟩ := by
    intro m
    by_cases hm : m.1 = 0
    · have ha_eq : (⟨aL m, (haL_gt0 m).le, (lt_trans (haL_lt_bL m) (hbL_lt1 m)).le⟩ : UnitIcc) =
          ⟨1 / 4, by norm_num⟩ := by apply Subtype.ext; dsimp [aL]; simp [hm, hp0]
      rw [ha_eq]
      exact supportedIn_Icc_fixes_left hhL_supp_q ⟨by norm_num, by norm_num⟩ (by norm_num)
    · have hm1 : m.1 - 1 < N := by omega
      have hEq : aL m = p (2 * (m.1 - 1) + 1) := by
        dsimp [aL]; simp only [hm, ↓reduceIte]; congr 1; omega
      have ha_eq : (⟨aL m, (haL_gt0 m).le, (lt_trans (haL_lt_bL m) (hbL_lt1 m)).le⟩ : UnitIcc) =
          ⟨p (2 * (m.1 - 1) + 1), hp_odd_mem ⟨m.1 - 1, hm1⟩⟩ := Subtype.ext hEq
      rw [ha_eq]; exact hhL_fix_odd ⟨m.1 - 1, hm1⟩
  have hhL_fix_bL : ∀ m : Fin (N + 1),
      hL.1 ⟨bL m, (lt_trans (haL_gt0 m) (haL_lt_bL m)).le, (hbL_lt1 m).le⟩ =
      ⟨bL m, (lt_trans (haL_gt0 m) (haL_lt_bL m)).le, (hbL_lt1 m).le⟩ := by
    intro m
    by_cases hm : m.1 = N
    · have hb_eq : (⟨bL m, (lt_trans (haL_gt0 m) (haL_lt_bL m)).le, (hbL_lt1 m).le⟩ : UnitIcc) =
          ⟨3 / 4, by norm_num⟩ := by apply Subtype.ext; dsimp [bL]; simp [hm, hp2N]
      rw [hb_eq]
      exact supportedIn_Icc_fixes_right hhL_supp_q ⟨by norm_num, by norm_num⟩ (by norm_num)
    · have hmN : m.1 < N := by omega
      have hEq : bL m = p (2 * m.1 + 1) := by dsimp [bL]; simp only [hm, ↓reduceIte]
      have hb_eq : (⟨bL m, (lt_trans (haL_gt0 m) (haL_lt_bL m)).le, (hbL_lt1 m).le⟩ : UnitIcc) =
          ⟨p (2 * m.1 + 1), hp_odd_mem ⟨m.1, hmN⟩⟩ := Subtype.ext hEq
      rw [hb_eq]; exact hhL_fix_odd ⟨m.1, hmN⟩
  have hhL_supp_ab : hL ∈ SupportedIn (Set.Icc (aL ⟨0, Nat.succ_pos N⟩)
      (bL ⟨(N + 1) - 1, Nat.sub_lt (Nat.succ_pos N) zero_lt_one⟩)) := by
    have ha0_eq : aL ⟨0, Nat.succ_pos N⟩ = 1 / 4 := by dsimp [aL]; simp [hp0]
    have hbN_eq : bL ⟨(N + 1) - 1, Nat.sub_lt (Nat.succ_pos N) zero_lt_one⟩ = 3 / 4 := by
      dsimp [bL]; simp [hp2N]
    rw [ha0_eq, hbN_eq]; exact hhL_supp_q
  obtain ⟨hLeven, hLodd, hhLeven_supp, hhLodd_supp, hhL_eq⟩ :=
    split_even_odd_pieces (Nat.succ_pos N) haL_gt0 haL_lt_bL hbL_lt1 hstepL hadjL
      hhL_supp_ab hhL_fix_aL hhL_fix_bL
  -- Apply `prod_supported_in_V0_16` to `hLeven` and `hLodd`.
  have hφ_hLeven : φ hLeven ∈ mulPow V₀ 16 := by
    let ke := (N + 1 + 1) / 2
    let idxE : Fin ke → Fin (N + 1) := fun j => ⟨2 * j.1, by omega⟩
    let cE : Fin ke → ℝ := fun j => aL (idxE j)
    let dE : Fin ke → ℝ := fun j => bL (idxE j)
    let αE : Fin ke → ℝ := fun j => cE j - δ / 3
    let βE : Fin ke → ℝ := fun j => dE j + δ / 3
    exact prod_supported_in_V0_16 φ hV₀_open h1V₀ hV₀_sym hε_pos hdense
      (α := αE) (β := βE) (c := cE) (d := dE)
      (fun j => by dsimp [αE, cE]; linarith [haL_ge_q (idxE j), hδ_lt_16])
      (fun j => by dsimp [αE]; linarith)
      (fun j => haL_lt_bL (idxE j))
      (fun j => by dsimp [βE]; linarith)
      (fun j => by dsimp [βE, dE]; linarith [hbL_le_q (idxE j), hδ_lt_16])
      (fun j => by dsimp [αE, βE, cE, dE]; linarith [hlenL (idxE j), hδ_lt_ε])
      (fun i j hij => by
        rw [Set.disjoint_left]; intro x hxi hxj
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · have hg := hgap (idxE i) (idxE j) (by dsimp [idxE]; omega)
          dsimp [αE, βE, cE, dE] at hxi hxj; linarith [hxi.2, hxj.1]
        · have hg := hgap (idxE j) (idxE i) (by dsimp [idxE]; omega)
          dsimp [αE, βE, cE, dE] at hxi hxj; linarith [hxj.2, hxi.1])
      hhLeven_supp
  have hφ_hLodd : φ hLodd ∈ mulPow V₀ 16 := by
    let ko := (N + 1) / 2
    let idxO : Fin ko → Fin (N + 1) := fun j => ⟨2 * j.1 + 1, by omega⟩
    let cO : Fin ko → ℝ := fun j => aL (idxO j)
    let dO : Fin ko → ℝ := fun j => bL (idxO j)
    let αO : Fin ko → ℝ := fun j => cO j - δ / 3
    let βO : Fin ko → ℝ := fun j => dO j + δ / 3
    exact prod_supported_in_V0_16 φ hV₀_open h1V₀ hV₀_sym hε_pos hdense
      (α := αO) (β := βO) (c := cO) (d := dO)
      (fun j => by dsimp [αO, cO]; linarith [haL_ge_q (idxO j), hδ_lt_16])
      (fun j => by dsimp [αO]; linarith)
      (fun j => haL_lt_bL (idxO j))
      (fun j => by dsimp [βO]; linarith)
      (fun j => by dsimp [βO, dO]; linarith [hbL_le_q (idxO j), hδ_lt_16])
      (fun j => by dsimp [αO, βO, cO, dO]; linarith [hlenL (idxO j), hδ_lt_ε])
      (fun i j hij => by
        rw [Set.disjoint_left]; intro x hxi hxj
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · have hg := hgap (idxO i) (idxO j) (by dsimp [idxO]; omega)
          dsimp [αO, βO, cO, dO] at hxi hxj; linarith [hxi.2, hxj.1]
        · have hg := hgap (idxO j) (idxO i) (by dsimp [idxO]; omega)
          dsimp [αO, βO, cO, dO] at hxi hxj; linarith [hxj.2, hxi.1])
      hhLodd_supp
  have hu_eq : u.1 = hR * (hLeven * hLodd) := by
    rw [← hhL_eq]; dsimp [hL]; group
  rw [hu_eq, map_mul, map_mul]
  have h32 : φ hLeven * φ hLodd ∈ mulPow V₀ 32 := mul_mem_mulPow hφ_hLeven hφ_hLodd
  have h48 : φ hR * (φ hLeven * φ hLodd) ∈ mulPow V₀ 48 := mul_mem_mulPow hφ_hR h32
  exact hV₀_sub (mulPow_mono_le h1V₀ (by norm_num : 48 ≤ 2 ^ 6) h48)

/-- **1D Automatic Continuity on a Subinterval (Rosendal–Solecki 2007)**:
For any abstract group homomorphism `φ : HomeoIccSubgroup →* H` into a separable topological
group `H`, there exists a path `γ : [0, 1] → HomeoIccSubgroup` with `γ 0 = 1`, `γ 1 ≠ 1`,
and `Continuous (fun t => φ (γ t))`. -/
theorem exists_continuous_path_of_hom_homeoIcc
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SeparableSpace H]
    (φ : HomeoIccSubgroup →* H) :
    ∃ (γ : Set.Icc (0 : ℝ) 1 → HomeoIccSubgroup),
      γ ⟨0, by norm_num⟩ = 1 ∧ γ ⟨1, by norm_num⟩ ≠ 1 ∧ Continuous (fun t => φ (γ t)) := by
  let γ : UnitIcc → HomeoIccSubgroup := fun t =>
    pwl2 (1 / 4) (1 / 2) (1 / 2 + t.1 / 8) (3 / 4)
      (by norm_num) (by norm_num) (by norm_num)
      (by linarith [t.2.1]) (by linarith [t.2.2]) (by norm_num)
  have hγ_supp : ∀ t : UnitIcc, γ t ∈ SupportedIn (Set.Icc ((1 : ℝ) / 4) (3 / 4)) := fun t =>
    pwl2_mem_supportedIn _ _ _ _ _ _
  have hγ0 : γ ⟨0, by norm_num⟩ = 1 := by
    apply Subtype.ext; ext x
    change pwl2Fun (1 / 4) (1 / 2) (1 / 2 + 0 / 8) (3 / 4) x.1 = x.1
    unfold pwl2Fun
    split_ifs <;> ring
  have hγ1 : γ ⟨1, by norm_num⟩ ≠ 1 := by
    intro h
    have hx := congrArg (fun u : HomeoIccSubgroup => (u.1 ⟨1 / 2, by norm_num⟩ : ℝ)) h
    change pwl2Fun (1 / 4) (1 / 2) (1 / 2 + 1 / 8) (3 / 4) (1 / 2) = 1 / 2 at hx
    rw [pwl2Fun_mid (by norm_num : (1 : ℝ) / 4 < 1 / 2)] at hx
    norm_num at hx
  have hγ_cont : Continuous γ := by
    rw [HomeoIccSubgroup.isClosedEmbedding_toProdCont.isInducing.continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      refine Continuous.subtype_mk ?_ _
      have h1 : Continuous (fun p : UnitIcc × UnitIcc =>
          if p.2.1 ≤ (3 : ℝ) / 4 then
            (1 / 2 + p.1.1 / 8) + ((3 : ℝ) / 4 - (1 / 2 + p.1.1 / 8)) * (p.2.1 - 1 / 2) / ((3 : ℝ) / 4 - 1 / 2)
          else p.2.1) := by
        refine Continuous.if_le (by fun_prop) (continuous_subtype_val.comp continuous_snd)
          (continuous_subtype_val.comp continuous_snd) continuous_const ?_
        rintro ⟨t, x⟩ hx
        change x.1 = 3 / 4 at hx
        rw [hx]; ring
      have h2 : Continuous (fun p : UnitIcc × UnitIcc =>
          if p.2.1 ≤ (1 : ℝ) / 2 then
            (1 : ℝ) / 4 + ((1 / 2 + p.1.1 / 8) - 1 / 4) * (p.2.1 - 1 / 4) / ((1 : ℝ) / 2 - 1 / 4)
          else if p.2.1 ≤ (3 : ℝ) / 4 then
            (1 / 2 + p.1.1 / 8) + ((3 : ℝ) / 4 - (1 / 2 + p.1.1 / 8)) * (p.2.1 - 1 / 2) / ((3 : ℝ) / 4 - 1 / 2)
          else p.2.1) := by
        refine Continuous.if_le (by fun_prop) h1
          (continuous_subtype_val.comp continuous_snd) continuous_const ?_
        rintro ⟨t, x⟩ hx
        change x.1 = 1 / 2 at hx
        rw [hx]; norm_num
      have h3 : Continuous (fun p : UnitIcc × UnitIcc => pwl2Fun (1 / 4) (1 / 2) (1 / 2 + p.1.1 / 8) (3 / 4) p.2.1) := by
        refine Continuous.if_le (continuous_subtype_val.comp continuous_snd) h2
          (continuous_subtype_val.comp continuous_snd) continuous_const ?_
        rintro ⟨t, x⟩ hx
        change x.1 = 1 / 4 at hx
        rw [hx]; norm_num
      exact h3
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      refine Continuous.subtype_mk ?_ _
      have hinv_eq : ∀ p : UnitIcc × UnitIcc,
          ((HomeoIccSubgroup.toContMap (γ p.1)⁻¹) p.2 : ℝ) =
            pwl2Fun (1 / 4) (1 / 2 + p.1.1 / 8) (1 / 2) (3 / 4) p.2.1 := by
        rintro ⟨t, x⟩
        change (((γ t)⁻¹).1 x : ℝ) = _
        rw [pwl2_inv]
        rfl
      have h1 : Continuous (fun p : UnitIcc × UnitIcc =>
          if p.2.1 ≤ (3 : ℝ) / 4 then
            (1 : ℝ) / 2 + ((3 : ℝ) / 4 - 1 / 2) * (p.2.1 - (1 / 2 + p.1.1 / 8)) /
              ((3 : ℝ) / 4 - (1 / 2 + p.1.1 / 8))
          else p.2.1) := by
        refine Continuous.if_le ?_ (continuous_subtype_val.comp continuous_snd)
          (continuous_subtype_val.comp continuous_snd) continuous_const ?_
        · refine Continuous.add continuous_const (Continuous.div (by fun_prop) (by fun_prop) ?_)
          intro p; linarith [p.1.2.2]
        · rintro ⟨t, x⟩ hx
          change x.1 = 3 / 4 at hx
          rw [hx]
          have hne : (3 : ℝ) / 4 - (1 / 2 + t.1 / 8) ≠ 0 := by linarith [t.2.2]
          rw [mul_div_cancel_right₀ _ hne]; ring
      have h2 : Continuous (fun p : UnitIcc × UnitIcc =>
          if p.2.1 ≤ 1 / 2 + p.1.1 / 8 then
            (1 : ℝ) / 4 + ((1 : ℝ) / 2 - 1 / 4) * (p.2.1 - 1 / 4) /
              ((1 / 2 + p.1.1 / 8) - 1 / 4)
          else if p.2.1 ≤ (3 : ℝ) / 4 then
            (1 : ℝ) / 2 + ((3 : ℝ) / 4 - 1 / 2) * (p.2.1 - (1 / 2 + p.1.1 / 8)) /
              ((3 : ℝ) / 4 - (1 / 2 + p.1.1 / 8))
          else p.2.1) := by
        refine Continuous.if_le ?_ h1
          (continuous_subtype_val.comp continuous_snd)
          (continuous_const.add ((continuous_subtype_val.comp continuous_fst).div_const 8)) ?_
        · refine Continuous.add continuous_const (Continuous.div (by fun_prop) (by fun_prop) ?_)
          intro p; linarith [p.1.2.1]
        · rintro ⟨t, x⟩ hx
          change x.1 = 1 / 2 + t.1 / 8 at hx
          rw [hx]
          have hle : 1 / 2 + t.1 / 8 ≤ (3 : ℝ) / 4 := by linarith [t.2.2]
          simp only [hle, ↓reduceIte]
          have hne : (1 / 2 + t.1 / 8) - (1 : ℝ) / 4 ≠ 0 := by linarith [t.2.1]
          rw [mul_div_cancel_right₀ _ hne]; ring
      have h3 : Continuous (fun p : UnitIcc × UnitIcc =>
          pwl2Fun (1 / 4) (1 / 2 + p.1.1 / 8) (1 / 2) (3 / 4) p.2.1) := by
        refine Continuous.if_le (continuous_subtype_val.comp continuous_snd) h2
          (continuous_subtype_val.comp continuous_snd) continuous_const ?_
        rintro ⟨t, x⟩ hx
        change x.1 = 1 / 4 at hx
        rw [hx]
        have hle : (1 : ℝ) / 4 ≤ 1 / 2 + t.1 / 8 := by linarith [t.2.1]
        simp only [hle, ↓reduceIte]
        ring
      exact h3.congr (fun p => (hinv_eq p).symm)
  let γ_sub : UnitIcc → SupportedIn (Set.Icc ((1 : ℝ) / 4) (3 / 4)) := fun t => ⟨γ t, hγ_supp t⟩
  have hγ_sub_cont : Continuous γ_sub := Continuous.subtype_mk hγ_cont hγ_supp
  exact ⟨γ, hγ0, hγ1, (continuous_on_supported_quarter φ).comp hγ_sub_cont⟩

end FragmentationAndMainTheorem

end ScottishBook166.Auto1D
