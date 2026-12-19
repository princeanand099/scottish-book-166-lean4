import ChallengeDefs
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Subadditive
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Dichotomy for Scottish Book Problem 166 (Theorem 1.2(b))

Complete, zero-`sorry` proof of `ScottishBook166.theorem_1_2_b_proved`:
1. **Proposition 5.1** (`prop_5_1`): `Nonempty (InvarianceGroup circleMaxNegSin ≃* (ℝ ≃ₜ ℝ))`
2. **Proposition 5.2** (`prop_5_2`): `Nonempty (InvarianceGroup realSin ≃* DihedralGroup 0)`
3. **Lemma 5.3** (`lemma_5_3`): `∀ g : C(Circle, ℝ), ¬ Nonempty (InvarianceGroup g ≃* DihedralGroup 0)`
-/

namespace ScottishBook166

/-- The continuous function `g(e^{iθ}) = max(0, -sin θ)` on the unit circle `S¹ = Circle`,
expressed via the imaginary part of `z ∈ Circle ⊆ ℂ`. -/
def circleMaxNegSin : C(Circle, ℝ) :=
  ⟨fun z : Circle => max 0 (-(z : ℂ).im), by fun_prop⟩

/-- The sine function `f₀(x) = sin x` on `ℝ` as a continuous map `C(ℝ, ℝ)`. -/
noncomputable def realSin : C(ℝ, ℝ) :=
  ⟨Real.sin, Real.continuous_sin⟩


open scoped Topology
open Filter Set

/-! ### Shared Circle helpers -/

lemma circle_exp_re (θ : ℝ) : ((Circle.exp θ : Circle) : ℂ).re = Real.cos θ := by
  simp [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma circle_exp_im (θ : ℝ) : ((Circle.exp θ : Circle) : ℂ).im = Real.sin θ := by
  simp [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma circle_exp_pi : Circle.exp Real.pi = -1 := by
  apply Subtype.ext
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

lemma circle_re_sq_add_im_sq (z : Circle) :
    (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq (z : ℂ)
  rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
  linarith

lemma circle_im_eq_zero_iff (z : Circle) :
    (z : ℂ).im = 0 ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro him
    have hsq := circle_re_sq_add_im_sq z
    rw [him] at hsq
    have hre : (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := sq_eq_one_iff.mp (by linarith)
    rcases hre with hre | hre
    · left; apply Subtype.ext; apply Complex.ext <;> simp [hre, him]
    · right; apply Subtype.ext; apply Complex.ext <;> simp [hre, him]
  · rintro (rfl | rfl) <;> simp

/-! ### Part 1: Proposition 5.1 (`InvarianceGroup circleMaxNegSin ≃* (ℝ ≃ₜ ℝ)`) -/

section Prop51

/-- The open upper semicircle `U = {z ∈ S¹ : Im(z) > 0}`. -/
def upperSemi : Set Circle := {z : Circle | 0 < (z : ℂ).im}

/-- The south pole `-i ∈ S¹`. -/
noncomputable def southPole : Circle := Circle.exp (-(Real.pi / 2))

lemma southPole_re : (southPole : ℂ).re = 0 := by
  simp [southPole]

lemma southPole_im : (southPole : ℂ).im = -1 := by
  simp [southPole]

/-- Reflection across the imaginary axis `z ↦ -z⁻¹ = -conj(z)` on `S¹`. -/
noncomputable def reflectIm : Circle ≃ₜ Circle where
  toFun z := (-1 : Circle) * z⁻¹
  invFun z := (-1 : Circle) * z⁻¹
  left_inv z := by
    apply Subtype.ext
    simp
  right_inv z := by
    apply Subtype.ext
    simp
  continuous_toFun := continuous_const.mul continuous_inv
  continuous_invFun := continuous_const.mul continuous_inv

lemma reflectIm_re (z : Circle) : ((reflectIm z : Circle) : ℂ).re = -(z : ℂ).re := by
  change ((-1 : Circle) * z⁻¹ : ℂ).re = -(z : ℂ).re
  simp

lemma reflectIm_im (z : Circle) : ((reflectIm z : Circle) : ℂ).im = (z : ℂ).im := by
  change ((-1 : Circle) * z⁻¹ : ℂ).im = (z : ℂ).im
  simp

lemma reflectIm_mem_inv : reflectIm ∈ InvarianceGroup circleMaxNegSin := by
  intro z
  change max 0 (-((reflectIm z : Circle) : ℂ).im) = max 0 (-(z : ℂ).im)
  rw [reflectIm_im]

lemma circleMaxNegSin_eq_zero_iff (z : Circle) :
    circleMaxNegSin z = 0 ↔ 0 ≤ (z : ℂ).im := by
  change max 0 (-(z : ℂ).im) = 0 ↔ 0 ≤ (z : ℂ).im
  rw [max_eq_left_iff]
  constructor <;> intro h <;> linarith

lemma circleMaxNegSin_eq_one_iff (z : Circle) :
    circleMaxNegSin z = 1 ↔ z = southPole := by
  constructor
  · intro h
    change max 0 (-(z : ℂ).im) = 1 at h
    have him : (z : ℂ).im = -1 := by
      rcases max_choice 0 (-(z : ℂ).im) with h0 | h1 <;> linarith
    have hsq := circle_re_sq_add_im_sq z
    rw [him] at hsq
    have hre : (z : ℂ).re = 0 := by nlinarith
    apply Subtype.ext
    apply Complex.ext
    · rw [hre, southPole_re]
    · rw [him, southPole_im]
  · rintro rfl
    change max 0 (-(southPole : ℂ).im) = 1
    rw [southPole_im]
    norm_num

lemma isOpen_upperSemi : IsOpen upperSemi :=
  isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val)

lemma interior_nonneg_im :
    interior {z : Circle | 0 ≤ (z : ℂ).im} = upperSemi := by
  apply Subset.antisymm
  · intro z hz
    have hge : 0 ≤ (z : ℂ).im := @interior_subset Circle _ {w : Circle | 0 ≤ (w : ℂ).im} z hz
    by_contra hlt
    have him : (z : ℂ).im = 0 := le_antisymm (not_lt.mp hlt) hge
    have hnhds : {w : Circle | 0 ≤ (w : ℂ).im} ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hz
    rcases (circle_im_eq_zero_iff z).mp him with rfl | rfl
    · have htend : Tendsto (fun n : ℕ => Circle.exp (-(1 / ((n : ℝ) + 1)))) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
        have hc := (Circle.exp.continuous.tendsto 0).comp h0
        rw [Circle.exp_zero] at hc
        exact hc
      have hev := htend.eventually hnhds
      rcases hev.exists_forall_of_atTop with ⟨N, hN⟩
      specialize hN (max N 1) (le_max_left _ _)
      have hpos : 0 < 1 / (((max N 1 : ℕ) : ℝ) + 1) := by positivity
      have hltpi : 1 / (((max N 1 : ℕ) : ℝ) + 1) < Real.pi := by
        have h1 : (1 : ℝ) / (((max N 1 : ℕ) : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith [Real.two_le_pi]
      have hsin : Real.sin (-(1 / (((max N 1 : ℕ) : ℝ) + 1))) < 0 := by
        rw [Real.sin_neg]
        exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hpos hltpi)
      have him_exp : ((Circle.exp (-(1 / (((max N 1 : ℕ) : ℝ) + 1))) : Circle) : ℂ).im =
          Real.sin (-(1 / (((max N 1 : ℕ) : ℝ) + 1))) := circle_exp_im _
      change 0 ≤ ((Circle.exp (-(1 / (((max N 1 : ℕ) : ℝ) + 1))) : Circle) : ℂ).im at hN
      linarith
    · have htend : Tendsto (fun n : ℕ => Circle.exp (Real.pi + 1 / ((n : ℝ) + 1)))
          atTop (𝓝 (-1)) := by
        have h0 : Tendsto (fun n : ℕ => Real.pi + 1 / ((n : ℝ) + 1)) atTop (𝓝 Real.pi) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hc := (Circle.exp.continuous.tendsto Real.pi).comp h0
        rw [circle_exp_pi] at hc
        exact hc
      have hev := htend.eventually hnhds
      rcases hev.exists_forall_of_atTop with ⟨N, hN⟩
      specialize hN (max N 1) (le_max_left _ _)
      have hpos : 0 < 1 / (((max N 1 : ℕ) : ℝ) + 1) := by positivity
      have hltpi : 1 / (((max N 1 : ℕ) : ℝ) + 1) < Real.pi := by
        have h1 : (1 : ℝ) / (((max N 1 : ℕ) : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith [Real.two_le_pi]
      have hsin : Real.sin (Real.pi + 1 / (((max N 1 : ℕ) : ℝ) + 1)) < 0 := by
        rw [add_comm, Real.sin_add_pi]
        exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hpos hltpi)
      have him_exp : ((Circle.exp (Real.pi + 1 / (((max N 1 : ℕ) : ℝ) + 1)) : Circle) : ℂ).im =
          Real.sin (Real.pi + 1 / (((max N 1 : ℕ) : ℝ) + 1)) := circle_exp_im _
      change 0 ≤ ((Circle.exp (Real.pi + 1 / (((max N 1 : ℕ) : ℝ) + 1)) : Circle) : ℂ).im at hN
      linarith
  · exact interior_maximal (fun z (hz : 0 < (z : ℂ).im) => le_of_lt hz) isOpen_upperSemi

lemma inv_mem_upperSemi_iff (h : InvarianceGroup circleMaxNegSin) (z : Circle) :
    (h : Circle ≃ₜ Circle) z ∈ upperSemi ↔ z ∈ upperSemi := by
  have hpre : (h : Circle ≃ₜ Circle) ⁻¹' {w : Circle | 0 ≤ (w : ℂ).im} =
      {w : Circle | 0 ≤ (w : ℂ).im} := by
    ext w
    change 0 ≤ ((h : Circle ≃ₜ Circle) w : ℂ).im ↔ 0 ≤ (w : ℂ).im
    rw [← circleMaxNegSin_eq_zero_iff, ← circleMaxNegSin_eq_zero_iff, h.2 w]
  have hint := (h : Circle ≃ₜ Circle).preimage_interior {w : Circle | 0 ≤ (w : ℂ).im}
  rw [hpre, interior_nonneg_im] at hint
  exact Set.ext_iff.mp hint z

lemma inv_fix_southPole (h : InvarianceGroup circleMaxNegSin) :
    (h : Circle ≃ₜ Circle) southPole = southPole := by
  rw [← circleMaxNegSin_eq_one_iff, h.2 southPole, circleMaxNegSin_eq_one_iff]

/-- Restriction homomorphism `InvarianceGroup circleMaxNegSin →* (upperSemi ≃ₜ upperSemi)`. -/
noncomputable def restrictUpper : InvarianceGroup circleMaxNegSin →* (upperSemi ≃ₜ upperSemi) where
  toFun h :=
    { toFun := fun z => ⟨(h : Circle ≃ₜ Circle) z, (inv_mem_upperSemi_iff h z).mpr z.2⟩
      invFun := fun z =>
        ⟨(h : Circle ≃ₜ Circle).symm z, by
          have hiff := inv_mem_upperSemi_iff h ((h : Circle ≃ₜ Circle).symm z)
          have hmem : (h : Circle ≃ₜ Circle) ((h : Circle ≃ₜ Circle).symm z) ∈ upperSemi := by
            simp
          exact hiff.mp hmem⟩
      left_inv := fun z => by apply Subtype.ext; simp
      right_inv := fun z => by apply Subtype.ext; simp
      continuous_toFun :=
        continuous_induced_rng.mpr ((h : Circle ≃ₜ Circle).continuous.comp continuous_subtype_val)
      continuous_invFun :=
        continuous_induced_rng.mpr
          ((h : Circle ≃ₜ Circle).symm.continuous.comp continuous_subtype_val) }
  map_one' := by ext z; rfl
  map_mul' h₁ h₂ := by ext z; rfl

lemma tendsto_one_div_add_two :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine h1.congr (fun n => ?_)
  push_cast
  ring

lemma one_mem_closure_upperSemi : (1 : Circle) ∈ closure upperSemi := by
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n => Circle.exp (1 / ((n : ℝ) + 2)), ?_, ?_⟩
  · intro n
    change 0 < ((Circle.exp (1 / ((n : ℝ) + 2)) : Circle) : ℂ).im
    rw [circle_exp_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith [Real.two_le_pi])
  · have hc := (Circle.exp.continuous.tendsto 0).comp tendsto_one_div_add_two
    rw [Circle.exp_zero] at hc
    exact hc

lemma neg_one_mem_closure_upperSemi : (-1 : Circle) ∈ closure upperSemi := by
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n => Circle.exp (Real.pi - 1 / ((n : ℝ) + 2)), ?_, ?_⟩
  · intro n
    change 0 < ((Circle.exp (Real.pi - 1 / ((n : ℝ) + 2)) : Circle) : ℂ).im
    rw [circle_exp_im, Real.sin_pi_sub]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith [Real.two_le_pi])
  · have h0 : Tendsto (fun n : ℕ => Real.pi - 1 / ((n : ℝ) + 2)) atTop (𝓝 Real.pi) := by
      simpa using tendsto_const_nhds.sub tendsto_one_div_add_two
    have hc := (Circle.exp.continuous.tendsto Real.pi).comp h0
    rw [circle_exp_pi] at hc
    exact hc

lemma restrictUpper_injective : Function.Injective restrictUpper := by
  intro h₁ h₂ heq
  suffices hker : ∀ h : InvarianceGroup circleMaxNegSin, restrictUpper h = 1 → h = 1 by
    have h12 : h₁ * h₂⁻¹ = 1 := hker (h₁ * h₂⁻¹) (by rw [map_mul, map_inv, heq, mul_inv_cancel])
    exact eq_of_mul_inv_eq_one h12
  intro h hU
  have hfixU : ∀ z ∈ upperSemi, (h : Circle ≃ₜ Circle) z = z := fun z hz =>
    congrArg Subtype.val (Homeomorph.ext_iff.mp hU ⟨z, hz⟩)
  have hfix_cl : ∀ z ∈ closure upperSemi, (h : Circle ≃ₜ Circle) z = z := by
    intro z hz
    have hclosed : IsClosed {w : Circle | (h : Circle ≃ₜ Circle) w = w} :=
      isClosed_eq (h : Circle ≃ₜ Circle).continuous continuous_id
    exact (closure_minimal hfixU hclosed) hz
  have hfix1 : (h : Circle ≃ₜ Circle) 1 = 1 := hfix_cl 1 one_mem_closure_upperSemi
  have hfixm1 : (h : Circle ≃ₜ Circle) (-1) = -1 := hfix_cl (-1) neg_one_mem_closure_upperSemi
  have hfixS : (h : Circle ≃ₜ Circle) southPole = southPole := inv_fix_southPole h
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  change (h : Circle ≃ₜ Circle) z = z
  by_cases hzU : z ∈ upperSemi
  · exact hfixU z hzU
  · have hzL : (z : ℂ).im ≤ 0 := not_lt.mp hzU
    by_cases hzS : z = southPole
    · rw [hzS, hfixS]
    · have hhzU : (h : Circle ≃ₜ Circle) z ∉ upperSemi := by
        rwa [inv_mem_upperSemi_iff]
      have hhzL : ((h : Circle ≃ₜ Circle) z : ℂ).im ≤ 0 := not_lt.mp hhzU
      have him_eq : ((h : Circle ≃ₜ Circle) z : ℂ).im = (z : ℂ).im := by
        have hg := h.2 z
        change max 0 (-((h : Circle ≃ₜ Circle) z : ℂ).im) = max 0 (-(z : ℂ).im) at hg
        rw [max_eq_right (by linarith), max_eq_right (by linarith)] at hg
        linarith
      have hre_ne : ∀ w : Circle, (w : ℂ).im ≤ 0 → w ≠ southPole → (w : ℂ).re ≠ 0 := by
        intro w hwL hwS hre0
        have hsq := circle_re_sq_add_im_sq w
        rw [hre0] at hsq
        have him1 : (w : ℂ).im = -1 := by nlinarith
        apply hwS; apply Subtype.ext; apply Complex.ext
        · rw [hre0, southPole_re]
        · rw [him1, southPole_im]
      have hre_sq : ((h : Circle ≃ₜ Circle) z : ℂ).re ^ 2 = (z : ℂ).re ^ 2 := by
        have h1 := circle_re_sq_add_im_sq ((h : Circle ≃ₜ Circle) z)
        have h2 := circle_re_sq_add_im_sq z
        rw [him_eq] at h1
        linarith
      have hre_eq : ((h : Circle ≃ₜ Circle) z : ℂ).re = (z : ℂ).re := by
        have hne : (z : ℂ).re ≠ 0 := hre_ne z hzL hzS
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · let A : Set Circle := Circle.exp '' Set.Ico (-Real.pi) (-(Real.pi / 2))
          have hA_conn : IsPreconnected A :=
            isPreconnected_Ico.image _ Circle.exp.continuous.continuousOn
          have hm1_A : (-1 : Circle) ∈ A := by
            refine ⟨-Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩, ?_⟩
            apply Subtype.ext; apply Complex.ext
            · rw [circle_exp_re]; simp
            · rw [circle_exp_im]; simp
          have hz_A : z ∈ A := by
            refine ⟨-Real.arccos (z : ℂ).re, ?_, ?_⟩
            · have hle1 : -1 ≤ (z : ℂ).re := by nlinarith [circle_re_sq_add_im_sq z]
              have hpi2 : Real.pi / 2 < Real.arccos (z : ℂ).re := by
                rw [← Real.arccos_zero]
                exact Real.arccos_lt_arccos hle1 hneg (by norm_num)
              exact ⟨by linarith [Real.arccos_le_pi (z : ℂ).re], by linarith⟩
            · apply Subtype.ext; apply Complex.ext
              · rw [circle_exp_re, Real.cos_neg,
                  Real.cos_arccos (by nlinarith [circle_re_sq_add_im_sq z])
                    (by nlinarith [circle_re_sq_add_im_sq z])]
              · rw [circle_exp_im, Real.sin_neg, Real.sin_arccos]
                have hsq := circle_re_sq_add_im_sq z
                have h1 : 1 - (z : ℂ).re ^ 2 = (-(z : ℂ).im) ^ 2 := by linarith
                rw [h1, Real.sqrt_sq (by linarith)]
                ring
          have hA_sub : ∀ w ∈ A, ((h : Circle ≃ₜ Circle) w : ℂ).re ≠ 0 := by
            rintro _ ⟨θ, ⟨hθ1, hθ2⟩, rfl⟩
            have hsin : Real.sin θ ≤ 0 := by
              have h1 : θ + Real.pi ∈ Set.Icc 0 Real.pi :=
                ⟨by linarith, by linarith [Real.pi_pos]⟩
              have h2 := Real.sin_nonneg_of_mem_Icc h1
              rw [Real.sin_add_pi] at h2; linarith
            have hwU : Circle.exp θ ∉ upperSemi := by
              change ¬ (0 < ((Circle.exp θ : Circle) : ℂ).im)
              rw [circle_exp_im]; linarith
            have hwS : Circle.exp θ ≠ southPole := by
              intro heq
              have hre0 : Real.cos θ = 0 := by
                rw [← circle_exp_re, heq, southPole_re]
              have hcos : Real.cos θ < 0 := by
                rcases eq_or_lt_of_le hθ1 with rfl | hlt
                · simp
                · have h1 := Real.cos_pos_of_mem_Ioo (x := θ + Real.pi)
                    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                  rw [Real.cos_add_pi] at h1; linarith
              linarith
            have hhwU : (h : Circle ≃ₜ Circle) (Circle.exp θ) ∉ upperSemi := by
              rwa [inv_mem_upperSemi_iff]
            have hhwL : ((h : Circle ≃ₜ Circle) (Circle.exp θ) : ℂ).im ≤ 0 := not_lt.mp hhwU
            have hhwS : (h : Circle ≃ₜ Circle) (Circle.exp θ) ≠ southPole := by
              intro hEq; apply hwS; rw [← hfixS] at hEq; exact (h : Circle ≃ₜ Circle).injective hEq
            exact hre_ne _ hhwL hhwS
          have himg_conn : IsPreconnected
              ((fun w : Circle => ((h : Circle ≃ₜ Circle) w : ℂ).re) '' A) :=
            hA_conn.image _ (Complex.continuous_re.comp
              (continuous_subtype_val.comp (h : Circle ≃ₜ Circle).continuous)).continuousOn
          have hhz_neg : ((h : Circle ≃ₜ Circle) z : ℂ).re < 0 := by
            by_contra hge
            have hgt : 0 < ((h : Circle ≃ₜ Circle) z : ℂ).re :=
              lt_of_le_of_ne (not_lt.mp hge) (Ne.symm (hA_sub z hz_A))
            have hm1_img : (-1 : ℝ) ∈ ((fun w : Circle => ((h : Circle ≃ₜ Circle) w : ℂ).re) '' A) :=
              ⟨-1, hm1_A, by simp [hfixm1]⟩
            have hz_img : ((h : Circle ≃ₜ Circle) z : ℂ).re ∈
                ((fun w : Circle => ((h : Circle ≃ₜ Circle) w : ℂ).re) '' A) := ⟨z, hz_A, rfl⟩
            have h0_mem : (0 : ℝ) ∈ ((fun w : Circle => ((h : Circle ≃ₜ Circle) w : ℂ).re) '' A) :=
              himg_conn.Icc_subset hm1_img hz_img ⟨by norm_num, le_of_lt hgt⟩
            rcases h0_mem with ⟨w, hwA, hw0⟩
            exact hA_sub w hwA hw0
          nlinarith
        · let B : Set Circle := Circle.exp '' Set.Ioc (-(Real.pi / 2)) 0
          have hB_conn : IsPreconnected B :=
            isPreconnected_Ioc.image _ Circle.exp.continuous.continuousOn
          have h1_B : (1 : Circle) ∈ B := by
            refine ⟨0, ⟨by linarith [Real.pi_pos], le_rfl⟩, Circle.exp_zero⟩
          have hz_B : z ∈ B := by
            refine ⟨-Real.arccos (z : ℂ).re, ?_, ?_⟩
            · have hle1 : (z : ℂ).re ≤ 1 := by nlinarith [circle_re_sq_add_im_sq z]
              have hpi2 : Real.arccos (z : ℂ).re < Real.pi / 2 := by
                rw [← Real.arccos_zero]
                exact Real.arccos_lt_arccos (by norm_num) hpos hle1
              exact ⟨by linarith, by linarith [Real.arccos_nonneg (z : ℂ).re]⟩
            · apply Subtype.ext; apply Complex.ext
              · rw [circle_exp_re, Real.cos_neg,
                  Real.cos_arccos (by nlinarith [circle_re_sq_add_im_sq z])
                    (by nlinarith [circle_re_sq_add_im_sq z])]
              · rw [circle_exp_im, Real.sin_neg, Real.sin_arccos]
                have hsq := circle_re_sq_add_im_sq z
                have h1 : 1 - (z : ℂ).re ^ 2 = (-(z : ℂ).im) ^ 2 := by linarith
                rw [h1, Real.sqrt_sq (by linarith)]
                ring
          have hB_sub : ∀ w ∈ B, ((h : Circle ≃ₜ Circle) w : ℂ).re ≠ 0 := by
            rintro _ ⟨θ, ⟨hθ1, hθ2⟩, rfl⟩
            have hsin : Real.sin θ ≤ 0 := by
              have := Real.sin_nonneg_of_mem_Icc (x := -θ) ⟨by linarith, by linarith [Real.pi_pos]⟩
              rw [Real.sin_neg] at this; linarith
            have hwU : Circle.exp θ ∉ upperSemi := by
              change ¬ (0 < ((Circle.exp θ : Circle) : ℂ).im)
              rw [circle_exp_im]; linarith
            have hwS : Circle.exp θ ≠ southPole := by
              intro heq
              have hre0 : Real.cos θ = 0 := by
                rw [← circle_exp_re, heq, southPole_re]
              have hcos := Real.cos_pos_of_mem_Ioo (x := θ) ⟨hθ1, by linarith [Real.pi_pos]⟩
              linarith
            have hhwU : (h : Circle ≃ₜ Circle) (Circle.exp θ) ∉ upperSemi := by
              rwa [inv_mem_upperSemi_iff]
            have hhwL : ((h : Circle ≃ₜ Circle) (Circle.exp θ) : ℂ).im ≤ 0 := not_lt.mp hhwU
            have hhwS : (h : Circle ≃ₜ Circle) (Circle.exp θ) ≠ southPole := by
              intro hEq; apply hwS; rw [← hfixS] at hEq; exact (h : Circle ≃ₜ Circle).injective hEq
            exact hre_ne _ hhwL hhwS
          have himg_conn : IsPreconnected
              ((fun w : Circle => ((h : Circle ≃ₜ Circle) w : ℂ).re) '' B) :=
            hB_conn.image _ (Complex.continuous_re.comp
              (continuous_subtype_val.comp (h : Circle ≃ₜ Circle).continuous)).continuousOn
          have hhz_pos : 0 < ((h : Circle ≃ₜ Circle) z : ℂ).re := by
            by_contra hle
            have hlt : ((h : Circle ≃ₜ Circle) z : ℂ).re < 0 :=
              lt_of_le_of_ne (not_lt.mp hle) (hB_sub z hz_B)
            have h1_img : (1 : ℝ) ∈ ((fun w : Circle => ((h : Circle ≃ₜ Circle) w : ℂ).re) '' B) :=
              ⟨1, h1_B, by simp [hfix1]⟩
            have hz_img : ((h : Circle ≃ₜ Circle) z : ℂ).re ∈
                ((fun w : Circle => ((h : Circle ≃ₜ Circle) w : ℂ).re) '' B) := ⟨z, hz_B, rfl⟩
            have h0_mem : (0 : ℝ) ∈ ((fun w : Circle => ((h : Circle ≃ₜ Circle) w : ℂ).re) '' B) :=
              himg_conn.Icc_subset hz_img h1_img ⟨le_of_lt hlt, by norm_num⟩
            rcases h0_mem with ⟨w, hwB, hw0⟩
            exact hB_sub w hwB hw0
          nlinarith
      apply Subtype.ext; apply Complex.ext
      · exact hre_eq
      · exact him_eq

/-- Homeomorphism between `(0, π)` and the open upper semicircle `U`. -/
noncomputable def iooHomeoUpper : Set.Ioo (0 : ℝ) Real.pi ≃ₜ upperSemi where
  toFun θ := ⟨Circle.exp θ, by
    change 0 < ((Circle.exp θ : Circle) : ℂ).im
    rw [circle_exp_im]
    exact Real.sin_pos_of_pos_of_lt_pi θ.2.1 θ.2.2⟩
  invFun z := ⟨Real.arccos (z.1 : ℂ).re, by
    have hsq := circle_re_sq_add_im_sq z.1
    have him : 0 < (z.1 : ℂ).im := z.2
    have hlt1 : (z.1 : ℂ).re < 1 := by nlinarith
    have hgt1 : -1 < (z.1 : ℂ).re := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [← Real.arccos_one]
      exact Real.arccos_lt_arccos (by linarith) hlt1 (by norm_num)
    · rw [← Real.arccos_neg_one]
      exact Real.arccos_lt_arccos (by norm_num) hgt1 (by linarith)⟩
  left_inv θ := by
    apply Subtype.ext
    change Real.arccos ((Circle.exp θ : Circle) : ℂ).re = (θ : ℝ)
    rw [circle_exp_re]
    exact Real.arccos_cos (le_of_lt θ.2.1) (le_of_lt θ.2.2)
  right_inv z := by
    apply Subtype.ext; apply Subtype.ext; apply Complex.ext
    · change ((Circle.exp (Real.arccos (z.1 : ℂ).re) : Circle) : ℂ).re = (z.1 : ℂ).re
      rw [circle_exp_re]
      have hsq := circle_re_sq_add_im_sq z.1
      exact Real.cos_arccos (by nlinarith) (by nlinarith)
    · change ((Circle.exp (Real.arccos (z.1 : ℂ).re) : Circle) : ℂ).im = (z.1 : ℂ).im
      rw [circle_exp_im, Real.sin_arccos]
      have hsq := circle_re_sq_add_im_sq z.1
      have h1 : 1 - (z.1 : ℂ).re ^ 2 = (z.1 : ℂ).im ^ 2 := by linarith
      rw [h1, Real.sqrt_sq (le_of_lt z.2)]
  continuous_toFun :=
    continuous_induced_rng.mpr (Circle.exp.continuous.comp continuous_subtype_val)
  continuous_invFun :=
    continuous_induced_rng.mpr
      (Real.continuous_arccos.comp (Complex.continuous_re.comp
        (continuous_subtype_val.comp continuous_subtype_val)))

/-- Homeomorphism `ℝ ≃ₜ (0, π)` via `x ↦ π/2 + arctan x`. -/
noncomputable def realHomeoIoo : ℝ ≃ₜ Set.Ioo (0 : ℝ) Real.pi where
  toFun x := ⟨Real.pi / 2 + Real.arctan x, by
    constructor
    · linarith [Real.neg_pi_div_two_lt_arctan x]
    · linarith [Real.arctan_lt_pi_div_two x]⟩
  invFun y := Real.tan (y.1 - Real.pi / 2)
  left_inv x := by
    change Real.tan (Real.pi / 2 + Real.arctan x - Real.pi / 2) = x
    rw [add_sub_cancel_left, Real.tan_arctan]
  right_inv y := by
    apply Subtype.ext
    change Real.pi / 2 + Real.arctan (Real.tan (y.1 - Real.pi / 2)) = y.1
    rw [Real.arctan_tan (by linarith [y.2.1]) (by linarith [y.2.2])]
    ring
  continuous_toFun :=
    continuous_induced_rng.mpr (continuous_const.add Real.continuous_arctan)
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro y
    have hcos : Real.cos (y.1 - Real.pi / 2) ≠ 0 :=
      ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [y.2.1], by linarith [y.2.2]⟩)
    have htan : (fun z : Set.Ioo (0 : ℝ) Real.pi => Real.tan (z.1 - Real.pi / 2)) =
        fun z => Real.sin (z.1 - Real.pi / 2) / Real.cos (z.1 - Real.pi / 2) := by
      ext z; exact Real.tan_eq_sin_div_cos _
    rw [htan]
    exact ((Real.continuous_sin.comp (continuous_subtype_val.sub continuous_const)).continuousAt).div
      ((Real.continuous_cos.comp (continuous_subtype_val.sub continuous_const)).continuousAt) hcos

/-- A strictly increasing homeomorphism of `(0, π)` extends continuously by `0 ↦ 0, π ↦ π`. -/
lemma strictMono_ioo_tendsto_zero (ψ : Set.Ioo (0 : ℝ) Real.pi ≃ₜ Set.Ioo (0 : ℝ) Real.pi)
    (hψ : StrictMono ψ) :
    Tendsto (fun x : Set.Ioo (0 : ℝ) Real.pi => (ψ x : ℝ))
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min (ε / 2) (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith [Real.pi_pos])
  have hδ_lt_pi : δ < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let x₀ : Set.Ioo (0 : ℝ) Real.pi := ψ.symm ⟨δ, hδ_pos, hδ_lt_pi⟩
  have hx₀_pos : 0 < (x₀ : ℝ) := x₀.2.1
  rw [Filter.eventually_comap]
  filter_upwards [Ioo_mem_nhdsGT hx₀_pos] with t ht x hxt
  have hx_lt : x < x₀ := by change (x : ℝ) < (x₀ : ℝ); rw [hxt]; exact ht.2
  have hψx_lt : (ψ x : ℝ) < δ := by
    have h1 : ψ x < ψ x₀ := hψ hx_lt
    rw [Homeomorph.apply_symm_apply] at h1
    exact h1
  rw [Real.dist_eq, sub_zero, abs_of_pos (ψ x).2.1]
  exact lt_trans hψx_lt hδ_lt_ε

lemma strictMono_ioo_tendsto_pi (ψ : Set.Ioo (0 : ℝ) Real.pi ≃ₜ Set.Ioo (0 : ℝ) Real.pi)
    (hψ : StrictMono ψ) :
    Tendsto (fun x : Set.Ioo (0 : ℝ) Real.pi => (ψ x : ℝ))
      (comap Subtype.val (𝓝[<] Real.pi)) (𝓝 Real.pi) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := max (Real.pi - ε / 2) (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by linarith [Real.pi_pos]) (le_max_right _ _)
  have hδ_lt_pi : δ < Real.pi := max_lt (by linarith) (by linarith [Real.pi_pos])
  let x₀ : Set.Ioo (0 : ℝ) Real.pi := ψ.symm ⟨δ, hδ_pos, hδ_lt_pi⟩
  have hx₀_lt : (x₀ : ℝ) < Real.pi := x₀.2.2
  rw [Filter.eventually_comap]
  filter_upwards [Ioo_mem_nhdsLT hx₀_lt] with t ht x hxt
  have hx_gt : x₀ < x := by change (x₀ : ℝ) < (x : ℝ); rw [hxt]; exact ht.1
  have hψx_gt : δ < (ψ x : ℝ) := by
    have h1 : ψ x₀ < ψ x := hψ hx_gt
    rw [Homeomorph.apply_symm_apply] at h1
    exact h1
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (ψ x).2.2)]
  have h1 : Real.pi - ε / 2 ≤ δ := le_max_left _ _
  linarith

/-- Extending a strictly increasing homeomorphism of `upperSemi` by the identity on `lowerSemi`
yields a continuous map `Circle → Circle`. -/
lemma continuous_extendUpper_of_strictMono
    (φ : upperSemi ≃ₜ upperSemi)
    (hφ : StrictMono (iooHomeoUpper.trans (φ.trans iooHomeoUpper.symm))) :
    letI := Classical.decPred (· ∈ upperSemi)
    Continuous (fun z : Circle => if hz : z ∈ upperSemi then (φ ⟨z, hz⟩ : Circle) else z) := by
  classical
  let f : Circle → Circle := fun z => if hz : z ∈ upperSemi then (φ ⟨z, hz⟩ : Circle) else z
  let ψ : Set.Ioo (0 : ℝ) Real.pi ≃ₜ Set.Ioo (0 : ℝ) Real.pi :=
    iooHomeoUpper.trans (φ.trans iooHomeoUpper.symm)
  rw [continuous_iff_continuousAt]
  intro z₀
  change ContinuousAt f z₀
  by_cases hzU : z₀ ∈ upperSemi
  · have hcont : ContinuousWithinAt f upperSemi z₀ := by
      have hsub : ContinuousWithinAt (fun z : upperSemi => (φ z : Circle)) univ ⟨z₀, hzU⟩ :=
        (continuous_subtype_val.comp φ.continuous).continuousWithinAt
      rw [Metric.continuousWithinAt_iff] at hsub ⊢
      intro ε hε
      rcases hsub ε hε with ⟨δ, hδ, hBall⟩
      refine ⟨δ, hδ, fun y hy hdist => ?_⟩
      simpa [f, hy, hzU] using hBall (mem_univ ⟨y, hy⟩) hdist
    exact hcont.continuousAt (isOpen_upperSemi.mem_nhds hzU)
  · by_cases hlt : (z₀ : ℂ).im < 0
    · have hopen : IsOpen {z : Circle | (z : ℂ).im < 0} :=
        isOpen_lt (Complex.continuous_im.comp continuous_subtype_val) continuous_const
      have hev : f =ᶠ[𝓝 z₀] id := by
        filter_upwards [hopen.mem_nhds hlt] with w hw
        have hwU : w ∉ upperSemi := not_lt.mpr (le_of_lt hw)
        simp [f, hwU]
      exact continuousAt_id.congr hev.symm
    · have him : (z₀ : ℂ).im = 0 := le_antisymm (not_lt.mp hzU) (not_lt.mp hlt)
      have hf0 : f z₀ = z₀ := by simp [f, hzU]
      have hnhds_split : 𝓝 z₀ = 𝓝[upperSemi] z₀ ⊔ 𝓝[upperSemiᶜ] z₀ := by
        rw [← nhdsWithin_union, union_compl_self, nhdsWithin_univ]
      rw [ContinuousAt, hf0]
      have hsup : Tendsto f (𝓝[upperSemi] z₀ ⊔ 𝓝[upperSemiᶜ] z₀) (𝓝 z₀) := by
        rw [tendsto_sup]
        constructor
        · have hEq_U : ∀ z : Circle, (hz : z ∈ upperSemi) →
              f z = Circle.exp (ψ (iooHomeoUpper.symm ⟨z, hz⟩) : ℝ) := by
            intro z hz
            simp only [f, hz, dite_eq_left, ψ, Homeomorph.trans_apply,
              Homeomorph.apply_symm_apply]
            have := iooHomeoUpper.apply_symm_apply (φ ⟨z, hz⟩)
            exact congrArg Subtype.val this.symm
          rcases (circle_im_eq_zero_iff z₀).mp him with rfl | rfl
          · have ht0 : Tendsto (fun z : Circle => Real.arccos (z : ℂ).re)
                (𝓝[upperSemi] 1) (𝓝[>] 0) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨?_, ?_⟩
              · have h1 : ContinuousAt (fun z : Circle => Real.arccos (z : ℂ).re) 1 :=
                  (Real.continuous_arccos.comp
                    (Complex.continuous_re.comp continuous_subtype_val)).continuousAt
                have h2 : Tendsto (fun z : Circle => Real.arccos (z : ℂ).re)
                    (𝓝[upperSemi] 1) (𝓝 (Real.arccos ((1 : Circle) : ℂ).re)) :=
                  h1.continuousWithinAt
                simpa using h2
              · filter_upwards [self_mem_nhdsWithin] with z hz
                exact (iooHomeoUpper.symm ⟨z, hz⟩).2.1
            have hlim := (Circle.exp.continuous.tendsto 0).comp (strictMono_ioo_tendsto_zero ψ hφ)
            rw [Circle.exp_zero] at hlim
            rw [Metric.tendsto_nhds] at hlim ⊢
            intro ε hε
            have h1 := hlim ε hε
            rw [Filter.eventually_comap] at h1
            have h2 := ht0.eventually h1
            filter_upwards [h2, self_mem_nhdsWithin] with z hz_ev hzU'
            have := hz_ev (iooHomeoUpper.symm ⟨z, hzU'⟩) rfl
            simpa [hEq_U z hzU'] using this
          · have htpi : Tendsto (fun z : Circle => Real.arccos (z : ℂ).re)
                (𝓝[upperSemi] (-1)) (𝓝[<] Real.pi) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨?_, ?_⟩
              · have h1 : ContinuousAt (fun z : Circle => Real.arccos (z : ℂ).re) (-1) :=
                  (Real.continuous_arccos.comp
                    (Complex.continuous_re.comp continuous_subtype_val)).continuousAt
                have h2 : Tendsto (fun z : Circle => Real.arccos (z : ℂ).re)
                    (𝓝[upperSemi] (-1)) (𝓝 (Real.arccos ((-1 : Circle) : ℂ).re)) :=
                  h1.continuousWithinAt
                simpa using h2
              · filter_upwards [self_mem_nhdsWithin] with z hz
                exact (iooHomeoUpper.symm ⟨z, hz⟩).2.2
            have hlim := (Circle.exp.continuous.tendsto Real.pi).comp (strictMono_ioo_tendsto_pi ψ hφ)
            rw [circle_exp_pi] at hlim
            rw [Metric.tendsto_nhds] at hlim ⊢
            intro ε hε
            have h1 := hlim ε hε
            rw [Filter.eventually_comap] at h1
            have h2 := htpi.eventually h1
            filter_upwards [h2, self_mem_nhdsWithin] with z hz_ev hzU'
            have := hz_ev (iooHomeoUpper.symm ⟨z, hzU'⟩) rfl
            simpa [hEq_U z hzU'] using this
        · have hev : f =ᶠ[𝓝[upperSemiᶜ] z₀] id := by
            filter_upwards [self_mem_nhdsWithin] with z hz
            have hz' : z ∉ upperSemi := hz
            simp [f, hz']
          exact (tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id.tendsto).congr' hev.symm
      rwa [← hnhds_split] at hsup

lemma restrictUpper_surjective : Function.Surjective restrictUpper := by
  classical
  have ext_mono : ∀ φ : upperSemi ≃ₜ upperSemi,
      StrictMono (iooHomeoUpper.trans (φ.trans iooHomeoUpper.symm)) →
      ∃ h : InvarianceGroup circleMaxNegSin, restrictUpper h = φ := by
    intro φ hφ
    have hφ_symm : StrictMono (iooHomeoUpper.trans (φ.symm.trans iooHomeoUpper.symm)) := by
      let ψ := iooHomeoUpper.trans (φ.trans iooHomeoUpper.symm)
      have hψ_symm : iooHomeoUpper.trans (φ.symm.trans iooHomeoUpper.symm) = ψ.symm := by
        ext x; rfl
      rw [hψ_symm]
      intro a b hab
      by_contra hle
      have h1 : ψ (ψ.symm b) ≤ ψ (ψ.symm a) := hφ.monotone (not_lt.mp hle)
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at h1
      exact not_lt_of_ge h1 hab
    let hHomeo : Circle ≃ₜ Circle :=
      { toFun := fun z => if hz : z ∈ upperSemi then (φ ⟨z, hz⟩ : Circle) else z
        invFun := fun z => if hz : z ∈ upperSemi then (φ.symm ⟨z, hz⟩ : Circle) else z
        left_inv := fun z => by
          by_cases hz : z ∈ upperSemi
          · simp [hz, (φ ⟨z, hz⟩).2]
          · simp [hz]
        right_inv := fun z => by
          by_cases hz : z ∈ upperSemi
          · simp [hz, (φ.symm ⟨z, hz⟩).2]
          · simp [hz]
        continuous_toFun := continuous_extendUpper_of_strictMono φ hφ
        continuous_invFun := continuous_extendUpper_of_strictMono φ.symm hφ_symm }
    have hmem : hHomeo ∈ InvarianceGroup circleMaxNegSin := by
      intro z
      by_cases hz : z ∈ upperSemi
      · change circleMaxNegSin (if hz' : z ∈ upperSemi then (φ ⟨z, hz'⟩ : Circle) else z) =
          circleMaxNegSin z
        simp only [hz, dite_eq_left]
        rw [(circleMaxNegSin_eq_zero_iff _).mpr (le_of_lt (φ ⟨z, hz⟩).2),
            (circleMaxNegSin_eq_zero_iff _).mpr (le_of_lt hz)]
      · change circleMaxNegSin (if hz' : z ∈ upperSemi then (φ ⟨z, hz'⟩ : Circle) else z) =
          circleMaxNegSin z
        simp [hz]
    refine ⟨⟨hHomeo, hmem⟩, ?_⟩
    apply Homeomorph.ext
    rintro ⟨z, hz⟩
    apply Subtype.ext
    change (if hz' : z ∈ upperSemi then (φ ⟨z, hz'⟩ : Circle) else z) = (φ ⟨z, hz⟩ : Circle)
    simp [hz]
  intro φ
  let ψ : Set.Ioo (0 : ℝ) Real.pi ≃ₜ Set.Ioo (0 : ℝ) Real.pi :=
    iooHomeoUpper.trans (φ.trans iooHomeoUpper.symm)
  let ψR : ℝ ≃ₜ ℝ := realHomeoIoo.trans (ψ.trans realHomeoIoo.symm)
  have hreal_mono : StrictMono realHomeoIoo := by
    intro a b hab
    exact Subtype.mk_lt_mk.mpr (by linarith [Real.arctan_strictMono hab])
  have hreal_symm_mono : StrictMono realHomeoIoo.symm := by
    intro a b hab
    by_contra hle
    have h1 := hreal_mono.monotone (not_lt.mp hle)
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at h1
    exact not_lt_of_ge h1 hab
  rcases ψR.continuous.strictMono_of_inj ψR.injective with hmono | hanti
  · have hψ : StrictMono ψ := by
      intro a b hab
      have h1 := hmono (hreal_symm_mono hab)
      have h2 := hreal_mono h1
      simpa [ψR] using h2
    exact ext_mono φ hψ
  · let refU : upperSemi ≃ₜ upperSemi := restrictUpper ⟨reflectIm, reflectIm_mem_inv⟩
    have href_anti : StrictAnti (iooHomeoUpper.trans (refU.trans iooHomeoUpper.symm)) := by
      intro a b hab
      apply Subtype.mk_lt_mk.mpr
      change Real.arccos ((reflectIm (Circle.exp b) : Circle) : ℂ).re <
        Real.arccos ((reflectIm (Circle.exp a) : Circle) : ℂ).re
      rw [reflectIm_re, reflectIm_re, circle_exp_re, circle_exp_re,
          ← Real.cos_pi_sub, ← Real.cos_pi_sub,
          Real.arccos_cos (by linarith [b.2.2]) (by linarith [b.2.1]),
          Real.arccos_cos (by linarith [a.2.2]) (by linarith [a.2.1])]
      linarith [show (a : ℝ) < (b : ℝ) from hab]
    have hψ_anti : StrictAnti ψ := by
      intro a b hab
      have h1 := hanti (hreal_symm_mono hab)
      have h2 := hreal_mono h1
      simpa [ψR] using h2
    have hcomp_mono : StrictMono (iooHomeoUpper.trans ((refU * φ).trans iooHomeoUpper.symm)) := by
      intro a b hab
      have h1 : ψ b < ψ a := hψ_anti hab
      have h2 := href_anti h1
      simpa [ψ, Homeomorph.mul_apply] using h2
    rcases ext_mono (refU * φ) hcomp_mono with ⟨h', hh'⟩
    refine ⟨⟨reflectIm, reflectIm_mem_inv⟩ * h', ?_⟩
    rw [map_mul, hh']
    apply Homeomorph.ext
    rintro ⟨z, hz⟩
    apply Subtype.ext
    change (reflectIm (reflectIm (φ ⟨z, hz⟩ : Circle)) : Circle) = (φ ⟨z, hz⟩ : Circle)
    exact reflectIm.left_inv _

/-- **Proposition 5.1**: `InvarianceGroup circleMaxNegSin ≃* (ℝ ≃ₜ ℝ)`. -/
theorem prop_5_1 : Nonempty (InvarianceGroup circleMaxNegSin ≃* (ℝ ≃ₜ ℝ)) := by
  let e1 : InvarianceGroup circleMaxNegSin ≃* (upperSemi ≃ₜ upperSemi) :=
    MulEquiv.ofBijective restrictUpper ⟨restrictUpper_injective, restrictUpper_surjective⟩
  let eU : upperSemi ≃ₜ ℝ := iooHomeoUpper.symm.trans realHomeoIoo.symm
  let e2 : (upperSemi ≃ₜ upperSemi) ≃* (ℝ ≃ₜ ℝ) :=
    { toFun := fun f => eU.symm.trans (f.trans eU)
      invFun := fun g => eU.trans (g.trans eU.symm)
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by ext x; simp
      map_mul' := fun f₁ f₂ => by ext x; simp [Homeomorph.mul_apply] }
  exact ⟨e1.trans e2⟩

end Prop51

/-! ### Part 2: Proposition 5.2 (`InvarianceGroup realSin ≃* DihedralGroup 0`) -/

section Prop52

/-- Translation `x ↦ x + 2*k*π` as a homeomorphism in `InvarianceGroup realSin`. -/
noncomputable def sinTrans (k : ℤ) : InvarianceGroup realSin :=
  ⟨Homeomorph.addRight (2 * (k : ℝ) * Real.pi), by
    intro x
    change Real.sin (x + 2 * (k : ℝ) * Real.pi) = Real.sin x
    rw [show 2 * (k : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) by ring]
    exact Real.sin_add_int_mul_two_pi x k⟩

/-- Reflection `x ↦ (1 - 2*k)*π - x` as a homeomorphism in `InvarianceGroup realSin`. -/
noncomputable def sinRefl (k : ℤ) : InvarianceGroup realSin :=
  ⟨(Homeomorph.neg ℝ).trans (Homeomorph.addLeft ((1 - 2 * (k : ℝ)) * Real.pi)), by
    intro x
    change Real.sin ((1 - 2 * (k : ℝ)) * Real.pi + -x) = Real.sin x
    have h1 : (1 - 2 * (k : ℝ)) * Real.pi + -x = (Real.pi - x) + (-k : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [h1, Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]⟩

/-- Group homomorphism `DihedralGroup 0 →* InvarianceGroup realSin`. -/
noncomputable def dihedralToSin : DihedralGroup 0 →* InvarianceGroup realSin where
  toFun
    | DihedralGroup.r k => sinTrans k
    | DihedralGroup.sr k => sinRefl k
  map_one' := by
    change sinTrans 0 = 1
    apply Subtype.ext; ext x
    simp [sinTrans]
  map_mul' a b := by
    rcases a with i | i <;> rcases b with j | j
    · rw [DihedralGroup.r_mul_r]
      let i' : ℤ := i; let j' : ℤ := j
      change sinTrans (i' + j') = sinTrans i' * sinTrans j'
      apply Subtype.ext; ext x
      change x + 2 * ((i' + j' : ℤ) : ℝ) * Real.pi =
        (x + 2 * (j' : ℝ) * Real.pi) + 2 * (i' : ℝ) * Real.pi
      push_cast; ring
    · rw [DihedralGroup.r_mul_sr]
      let i' : ℤ := i; let j' : ℤ := j
      change sinRefl (j' - i') = sinTrans i' * sinRefl j'
      apply Subtype.ext; ext x
      change (1 - 2 * ((j' - i' : ℤ) : ℝ)) * Real.pi + -x =
        ((1 - 2 * (j' : ℝ)) * Real.pi + -x) + 2 * (i' : ℝ) * Real.pi
      push_cast; ring
    · rw [DihedralGroup.sr_mul_r]
      let i' : ℤ := i; let j' : ℤ := j
      change sinRefl (i' + j') = sinRefl i' * sinTrans j'
      apply Subtype.ext; ext x
      change (1 - 2 * ((i' + j' : ℤ) : ℝ)) * Real.pi + -x =
        (1 - 2 * (i' : ℝ)) * Real.pi + -(x + 2 * (j' : ℝ) * Real.pi)
      push_cast; ring
    · rw [DihedralGroup.sr_mul_sr]
      let i' : ℤ := i; let j' : ℤ := j
      change sinTrans (j' - i') = sinRefl i' * sinRefl j'
      apply Subtype.ext; ext x
      change x + 2 * ((j' - i' : ℤ) : ℝ) * Real.pi =
        (1 - 2 * (i' : ℝ)) * Real.pi + -((1 - 2 * (j' : ℝ)) * Real.pi + -x)
      push_cast; ring

lemma dihedralToSin_injective : Function.Injective dihedralToSin := by
  intro a b hab
  have hval : ∀ x : ℝ, ((dihedralToSin a : InvarianceGroup realSin) : ℝ ≃ₜ ℝ) x =
      ((dihedralToSin b : InvarianceGroup realSin) : ℝ ≃ₜ ℝ) x := fun x =>
    congrArg (fun u : InvarianceGroup realSin => (u : ℝ ≃ₜ ℝ) x) hab
  have h0 := hval 0
  have h1 := hval 1
  rcases a with (i : ℤ) | (i : ℤ) <;> rcases b with (j : ℤ) | (j : ℤ)
  · change 0 + 2 * (i : ℝ) * Real.pi = 0 + 2 * (j : ℝ) * Real.pi at h0
    have hij : (i : ℝ) = (j : ℝ) := by nlinarith [Real.pi_pos]
    exact congrArg DihedralGroup.r (by exact_mod_cast hij)
  · change 0 + 2 * (i : ℝ) * Real.pi = (1 - 2 * (j : ℝ)) * Real.pi + -(0 : ℝ) at h0
    change 1 + 2 * (i : ℝ) * Real.pi = (1 - 2 * (j : ℝ)) * Real.pi + -(1 : ℝ) at h1
    linarith
  · change (1 - 2 * (i : ℝ)) * Real.pi + -(0 : ℝ) = 0 + 2 * (j : ℝ) * Real.pi at h0
    change (1 - 2 * (i : ℝ)) * Real.pi + -(1 : ℝ) = 1 + 2 * (j : ℝ) * Real.pi at h1
    linarith
  · change (1 - 2 * (i : ℝ)) * Real.pi + -(0 : ℝ) =
      (1 - 2 * (j : ℝ)) * Real.pi + -(0 : ℝ) at h0
    have hij : (i : ℝ) = (j : ℝ) := by nlinarith [Real.pi_pos]
    exact congrArg DihedralGroup.sr (by exact_mod_cast hij)

/-- Helper: `|sin x| = 1 ↔ ∃ n : ℤ, x = π / 2 + n * π`. -/
lemma abs_sin_eq_one_iff_grid (x : ℝ) :
    (Real.sin x = 1 ∨ Real.sin x = -1) ↔ ∃ n : ℤ, x = Real.pi / 2 + (n : ℝ) * Real.pi := by
  constructor
  · rintro (h | h)
    · rcases Real.sin_eq_one_iff.mp h with ⟨k, rfl⟩
      exact ⟨2 * k, by push_cast; ring⟩
    · rcases Real.sin_eq_neg_one_iff.mp h with ⟨k, rfl⟩
      exact ⟨2 * k - 1, by push_cast; ring⟩
  · rintro ⟨n, rfl⟩
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      rw [show Real.pi / 2 + ((k + k : ℤ) : ℝ) * Real.pi =
        Real.pi / 2 + (k : ℝ) * (2 * Real.pi) by push_cast; ring]
      rw [Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
    · right
      rw [show Real.pi / 2 + ((2 * k + 1 : ℤ) : ℝ) * Real.pi =
        (Real.pi / 2 + Real.pi) + (k : ℝ) * (2 * Real.pi) by push_cast; ring]
      rw [Real.sin_add_int_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]

/-- A strictly increasing homeomorphism preserving `sin` and fixing `π / 2` is the identity. -/
lemma strictMono_sin_fix_eq_id (g : InvarianceGroup realSin)
    (hg_mono : StrictMono (g : ℝ ≃ₜ ℝ))
    (hg_fix : (g : ℝ ≃ₜ ℝ) (Real.pi / 2) = Real.pi / 2) :
    g = 1 := by
  have hgsin : ∀ x : ℝ, Real.sin ((g : ℝ ≃ₜ ℝ) x) = Real.sin x := g.2
  let pt : ℤ → ℝ := fun n => Real.pi / 2 + (n : ℝ) * Real.pi
  have hgrid : ∀ x : ℝ, (Real.sin x = 1 ∨ Real.sin x = -1) ↔ ∃ n : ℤ, x = pt n :=
    abs_sin_eq_one_iff_grid
  have hpt_strict : StrictMono pt := by
    intro a b hab
    change Real.pi / 2 + (a : ℝ) * Real.pi < Real.pi / 2 + (b : ℝ) * Real.pi
    have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    nlinarith [Real.pi_pos]
  have hstep_up : ∀ n : ℤ, (g : ℝ ≃ₜ ℝ) (pt n) = pt n → (g : ℝ ≃ₜ ℝ) (pt (n + 1)) = pt (n + 1) := by
    intro n hn
    have hmem : Real.sin ((g : ℝ ≃ₜ ℝ) (pt (n + 1))) = 1 ∨
        Real.sin ((g : ℝ ≃ₜ ℝ) (pt (n + 1))) = -1 := by
      rw [hgsin (pt (n + 1))]
      exact (hgrid (pt (n + 1))).mpr ⟨n + 1, rfl⟩
    rcases (hgrid _).mp hmem with ⟨m, hm⟩
    have hgt : pt n < pt m := by
      rw [← hn, ← hm]; exact hg_mono (hpt_strict (by omega))
    have hnm : n < m := hpt_strict.lt_iff_lt.mp hgt
    have hmle : m ≤ n + 1 := by
      by_contra hlt
      have h1 : pt n < pt (n + 1) := hpt_strict (by omega)
      have h2 : pt (n + 1) < pt m := hpt_strict (by omega)
      let u : ℝ := (g : ℝ ≃ₜ ℝ).symm (pt (n + 1))
      have hgu : (g : ℝ ≃ₜ ℝ) u = pt (n + 1) := (g : ℝ ≃ₜ ℝ).apply_symm_apply _
      have hu1 : pt n < u := by
        by_contra hle; have := hg_mono.monotone (not_lt.mp hle); rw [hn, hgu] at this; linarith
      have hu2 : u < pt (n + 1) := by
        by_contra hle; have := hg_mono.monotone (not_lt.mp hle); rw [hgu, hm] at this; linarith
      have hu_grid : Real.sin u = 1 ∨ Real.sin u = -1 := by
        rw [← hgsin u, hgu]
        exact (hgrid _).mpr ⟨n + 1, rfl⟩
      rcases (hgrid u).mp hu_grid with ⟨r, hr⟩
      rw [hr] at hu1 hu2
      have hr1 : n < r := hpt_strict.lt_iff_lt.mp hu1
      have hr2 : r < n + 1 := hpt_strict.lt_iff_lt.mp hu2
      omega
    have heq : m = n + 1 := by omega
    rw [hm, heq]
  have hstep_down : ∀ n : ℤ, (g : ℝ ≃ₜ ℝ) (pt n) = pt n →
      (g : ℝ ≃ₜ ℝ) (pt (n - 1)) = pt (n - 1) := by
    intro n hn
    have hmem : Real.sin ((g : ℝ ≃ₜ ℝ) (pt (n - 1))) = 1 ∨
        Real.sin ((g : ℝ ≃ₜ ℝ) (pt (n - 1))) = -1 := by
      rw [hgsin (pt (n - 1))]
      exact (hgrid (pt (n - 1))).mpr ⟨n - 1, rfl⟩
    rcases (hgrid _).mp hmem with ⟨m, hm⟩
    have hlt : pt m < pt n := by
      rw [← hn, ← hm]; exact hg_mono (hpt_strict (by omega))
    have hmn : m < n := hpt_strict.lt_iff_lt.mp hlt
    have hmge : n - 1 ≤ m := by
      by_contra hgt
      have h1 : pt m < pt (n - 1) := hpt_strict (by omega)
      have h2 : pt (n - 1) < pt n := hpt_strict (by omega)
      let u : ℝ := (g : ℝ ≃ₜ ℝ).symm (pt (n - 1))
      have hgu : (g : ℝ ≃ₜ ℝ) u = pt (n - 1) := (g : ℝ ≃ₜ ℝ).apply_symm_apply _
      have hu1 : pt (n - 1) < u := by
        by_contra hle; have := hg_mono.monotone (not_lt.mp hle); rw [hm, hgu] at this; linarith
      have hu2 : u < pt n := by
        by_contra hle; have := hg_mono.monotone (not_lt.mp hle); rw [hgu, hn] at this; linarith
      have hu_grid : Real.sin u = 1 ∨ Real.sin u = -1 := by
        rw [← hgsin u, hgu]
        exact (hgrid _).mpr ⟨n - 1, rfl⟩
      rcases (hgrid u).mp hu_grid with ⟨r, hr⟩
      rw [hr] at hu1 hu2
      have hr1 : n - 1 < r := hpt_strict.lt_iff_lt.mp hu1
      have hr2 : r < n := hpt_strict.lt_iff_lt.mp hu2
      omega
    have heq : m = n - 1 := by omega
    rw [hm, heq]
  have hfix_all : ∀ n : ℤ, (g : ℝ ≃ₜ ℝ) (pt n) = pt n := by
    intro n
    induction n using Int.induction_on with
    | zero => simpa [pt] using hg_fix
    | succ k ih => exact hstep_up k ih
    | pred k ih => exact hstep_down (-k) ih
  apply Subtype.ext; ext x
  let n : ℤ := ⌊(x - Real.pi / 2) / Real.pi⌋
  have hlo : pt n ≤ x := by
    have h1 := Int.floor_le ((x - Real.pi / 2) / Real.pi)
    have h2 := (le_div_iff₀ Real.pi_pos).mp h1
    change Real.pi / 2 + (n : ℝ) * Real.pi ≤ x
    linarith
  have hhi : x ≤ pt (n + 1) := by
    have h1 := Int.lt_floor_add_one ((x - Real.pi / 2) / Real.pi)
    have h2 := (div_lt_iff₀ Real.pi_pos).mp h1
    change x ≤ Real.pi / 2 + ((n + 1 : ℤ) : ℝ) * Real.pi
    push_cast; linarith
  have hglo : pt n ≤ (g : ℝ ≃ₜ ℝ) x := by
    rw [← hfix_all n]; exact hg_mono.monotone hlo
  have hghi : (g : ℝ ≃ₜ ℝ) x ≤ pt (n + 1) := by
    rw [← hfix_all (n + 1)]; exact hg_mono.monotone hhi
  have hsin_eq : Real.sin ((g : ℝ ≃ₜ ℝ) x) = Real.sin x := hgsin x
  rcases Int.even_or_odd n with ⟨k, hnk⟩ | ⟨k, hnk⟩
  · let y₁ : ℝ := Real.pi - ((g : ℝ ≃ₜ ℝ) x - (k : ℝ) * (2 * Real.pi))
    let y₂ : ℝ := Real.pi - (x - (k : ℝ) * (2 * Real.pi))
    have hy₁ : y₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      simp only [y₁, pt, hnk] at hglo hghi ⊢; push_cast at hglo hghi ⊢; constructor <;> linarith
    have hy₂ : y₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      simp only [y₂, pt, hnk] at hlo hhi ⊢; push_cast at hlo hhi ⊢; constructor <;> linarith
    have hs1 : Real.sin y₁ = Real.sin ((g : ℝ ≃ₜ ℝ) x) := by
      simp only [y₁, Real.sin_pi_sub, Real.sin_sub_int_mul_two_pi]
    have hs2 : Real.sin y₂ = Real.sin x := by
      simp only [y₂, Real.sin_pi_sub, Real.sin_sub_int_mul_two_pi]
    have heq := Real.injOn_sin hy₁ hy₂ (by rw [hs1, hs2, hsin_eq])
    simp only [y₁, y₂] at heq
    change (g : ℝ ≃ₜ ℝ) x = x
    linarith
  · let y₁ : ℝ := (g : ℝ ≃ₜ ℝ) x - ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)
    let y₂ : ℝ := x - ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)
    have hy₁ : y₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      simp only [y₁, pt, hnk] at hglo hghi ⊢; push_cast at hglo hghi ⊢; constructor <;> linarith
    have hy₂ : y₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      simp only [y₂, pt, hnk] at hlo hhi ⊢; push_cast at hlo hhi ⊢; constructor <;> linarith
    have hs1 : Real.sin y₁ = Real.sin ((g : ℝ ≃ₜ ℝ) x) := by
      simp only [y₁, Real.sin_sub_int_mul_two_pi]
    have hs2 : Real.sin y₂ = Real.sin x := by
      simp only [y₂, Real.sin_sub_int_mul_two_pi]
    have heq := Real.injOn_sin hy₁ hy₂ (by rw [hs1, hs2, hsin_eq])
    simp only [y₁, y₂] at heq
    change (g : ℝ ≃ₜ ℝ) x = x
    linarith

lemma dihedralToSin_surjective : Function.Surjective dihedralToSin := by
  have hmono_case : ∀ h : InvarianceGroup realSin, StrictMono (h : ℝ ≃ₜ ℝ) →
      ∃ k : ℤ, h = sinTrans k := by
    intro h hmono
    have hhsin : ∀ x : ℝ, Real.sin ((h : ℝ ≃ₜ ℝ) x) = Real.sin x := h.2
    have hsin : Real.sin ((h : ℝ ≃ₜ ℝ) (Real.pi / 2)) = 1 := by
      rw [hhsin (Real.pi / 2), Real.sin_pi_div_two]
    rcases Real.sin_eq_one_iff.mp hsin with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    let g : InvarianceGroup realSin := (sinTrans (-k)) * h
    have hg_mono : StrictMono (g : ℝ ≃ₜ ℝ) := by
      intro a b hab
      change (h : ℝ ≃ₜ ℝ) a + 2 * ((-k : ℤ) : ℝ) * Real.pi <
        (h : ℝ ≃ₜ ℝ) b + 2 * ((-k : ℤ) : ℝ) * Real.pi
      linarith [hmono hab]
    have hg_fix : (g : ℝ ≃ₜ ℝ) (Real.pi / 2) = Real.pi / 2 := by
      change (h : ℝ ≃ₜ ℝ) (Real.pi / 2) + 2 * ((-k : ℤ) : ℝ) * Real.pi = Real.pi / 2
      rw [← hk]; push_cast; ring
    have hg1 : g = 1 := strictMono_sin_fix_eq_id g hg_mono hg_fix
    have hinv : (sinTrans (-k))⁻¹ = sinTrans k := by
      have hmul : sinTrans (-k) * sinTrans k = 1 := by
        apply Subtype.ext; ext x
        change (x + 2 * (k : ℝ) * Real.pi) + 2 * ((-k : ℤ) : ℝ) * Real.pi = x
        push_cast; ring
      exact inv_eq_of_mul_eq_one_right hmul
    calc h = (sinTrans (-k))⁻¹ * g := by simp [g]
      _ = sinTrans k := by rw [hg1, mul_one, hinv]
  intro h
  rcases (h : ℝ ≃ₜ ℝ).continuous.strictMono_of_inj (h : ℝ ≃ₜ ℝ).injective with hmono | hanti
  · rcases hmono_case h hmono with ⟨k, rfl⟩
    exact ⟨DihedralGroup.r k, rfl⟩
  · let h' : InvarianceGroup realSin := sinRefl 0 * h
    have hh'_mono : StrictMono (h' : ℝ ≃ₜ ℝ) := by
      intro a b hab
      change (1 - 2 * ((0 : ℤ) : ℝ)) * Real.pi + -((h : ℝ ≃ₜ ℝ) a) <
        (1 - 2 * ((0 : ℤ) : ℝ)) * Real.pi + -((h : ℝ ≃ₜ ℝ) b)
      linarith [hanti hab]
    rcases hmono_case h' hh'_mono with ⟨k, hk⟩
    refine ⟨DihedralGroup.sr k, ?_⟩
    have hrefl_sq : sinRefl 0 * sinRefl 0 = 1 := by
      apply Subtype.ext; ext x
      change (1 - 2 * ((0 : ℤ) : ℝ)) * Real.pi +
        -((1 - 2 * ((0 : ℤ) : ℝ)) * Real.pi + -x) = x
      push_cast; ring
    have hsr : dihedralToSin (DihedralGroup.sr k) = sinRefl 0 * sinTrans k := by
      apply Subtype.ext; ext x
      change (1 - 2 * (k : ℝ)) * Real.pi + -x =
        (1 - 2 * ((0 : ℤ) : ℝ)) * Real.pi + -(x + 2 * (k : ℝ) * Real.pi)
      push_cast; ring
    rw [hsr, ← hk]
    change sinRefl 0 * (sinRefl 0 * h) = h
    rw [← mul_assoc, hrefl_sq, one_mul]

/-- **Proposition 5.2**: `InvarianceGroup realSin ≃* DihedralGroup 0`. -/
theorem prop_5_2 : Nonempty (InvarianceGroup realSin ≃* DihedralGroup 0) :=
  ⟨(MulEquiv.ofBijective dihedralToSin ⟨dihedralToSin_injective, dihedralToSin_surjective⟩).symm⟩

end Prop52


end ScottishBook166
