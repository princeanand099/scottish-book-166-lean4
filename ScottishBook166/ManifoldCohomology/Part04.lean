import ScottishBook166.ManifoldCohomology.Part03

open scoped unitInterval

namespace ScottishBook166

/-! ### Section 6: Open Boxes, Top-Degree Compactly Supported Cohomology, and `ZMod 2`-Trace -/

section ManifoldCompactCohomology

/-- Collapse map `D^n → (ball 0 1)⁺` sending `S^{n-1}` to `∞` and interior to `OnePoint.some`. -/
noncomputable def collapseBallToOnePoint (n : ℕ) :
    ↥(ClosedBallEuc n) → OnePoint ↥(Metric.ball (0 : Euc n) 1) := by
  classical
  exact fun x =>
    if hx : ‖x.1‖ < 1 then OnePoint.some ⟨x.1, mem_ball_zero_iff.mpr hx⟩
    else OnePoint.infty

lemma continuous_collapseBallToOnePoint (n : ℕ) :
    Continuous (collapseBallToOnePoint n) := by
  classical
  rw [continuous_def]
  intro O hO
  by_cases hinf : OnePoint.infty ∈ O
  · rw [OnePoint.isOpen_iff_of_mem hinf] at hO
    have hcompl : (collapseBallToOnePoint n ⁻¹' O)ᶜ =
        (fun y : ↥(Metric.ball (0 : Euc n) 1) =>
          (⟨y.1, Metric.ball_subset_closedBall y.2⟩ : ↥(ClosedBallEuc n))) ''
          ((OnePoint.some : ↥(Metric.ball (0 : Euc n) 1) → OnePoint ↥(Metric.ball (0 : Euc n) 1)) ⁻¹' O)ᶜ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_image, collapseBallToOnePoint]
      constructor
      · intro hx
        by_cases hx1 : ‖x.1‖ < 1
        · simp only [hx1, ↓reduceDIte] at hx
          exact ⟨⟨x.1, mem_ball_zero_iff.mpr hx1⟩, hx, rfl⟩
        · simp only [hx1, ↓reduceDIte] at hx
          exact absurd hinf hx
      · rintro ⟨y, hy, rfl⟩
        have hy1 : ‖y.1‖ < 1 := mem_ball_zero_iff.mp y.2
        simp only [hy1, ↓reduceDIte]
        exact hy
    rw [← isClosed_compl_iff, hcompl]
    exact (hO.2.image (Continuous.subtype_mk continuous_subtype_val _)).isClosed
  · rw [OnePoint.isOpen_iff_of_notMem hinf] at hO
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hO
    have hpre : collapseBallToOnePoint n ⁻¹' O =
        (Subtype.val : ↥(ClosedBallEuc n) → Euc n) ⁻¹' (W ∩ Metric.ball (0 : Euc n) 1) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, collapseBallToOnePoint]
      constructor
      · intro hx
        by_cases hx1 : ‖x.1‖ < 1
        · simp only [hx1, ↓reduceDIte] at hx
          have hmem : (⟨x.1, mem_ball_zero_iff.mpr hx1⟩ : ↥(Metric.ball (0 : Euc n) 1)) ∈
              (Subtype.val : ↥(Metric.ball (0 : Euc n) 1) → Euc n) ⁻¹' W := by
            rw [hW_eq]; exact hx
          exact ⟨hmem, mem_ball_zero_iff.mpr hx1⟩
        · simp only [hx1, ↓reduceDIte] at hx
          exact absurd hx hinf
      · rintro ⟨hxW, hxB⟩
        have hx1 : ‖x.1‖ < 1 := mem_ball_zero_iff.mp hxB
        simp only [hx1, ↓reduceDIte]
        change (⟨x.1, hxB⟩ : ↥(Metric.ball (0 : Euc n) 1)) ∈
          (OnePoint.some : ↥(Metric.ball (0 : Euc n) 1) → OnePoint ↥(Metric.ball (0 : Euc n) 1)) ⁻¹' O
        rw [← hW_eq]
        exact hxW
    rw [hpre]
    exact (hW_open.inter Metric.isOpen_ball).preimage continuous_subtype_val

/-- `H_c^k(ball 0 1) ≃ₗ[ZMod 2] H̄^k(D^n, S^{n-1})` via `AS_strong_excision`. -/
noncomputable def AS_compactCohom_openBall_relEquiv (n k : ℕ) :
    AS_CompactCohom ↥(Metric.ball (0 : Euc n) 1) k ≃ₗ[ZMod 2]
      AS_RelCohom ↥(ClosedBallEuc n) (SphereInBall n) k := by
  have hmaps : collapseBallToOnePoint n '' SphereInBall n ⊆ {OnePoint.infty} := by
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hnot : ¬ ‖x.1‖ < 1 := by linarith
    simp [collapseBallToOnePoint, hnot]
  have hbij : Set.BijOn (collapseBallToOnePoint n) (SphereInBall n)ᶜ ({OnePoint.infty})ᶜ := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hxle : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
      have hxne : ‖x.1‖ ≠ 1 := fun h => hx (mem_sphere_zero_iff_norm.mpr h)
      have hxlt : ‖x.1‖ < 1 := lt_of_le_of_ne hxle hxne
      simp [collapseBallToOnePoint, hxlt]
    · intro x₁ hx₁ x₂ hx₂ hEq
      have h1 : ‖x₁.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp x₁.2)
        (fun h => hx₁ (mem_sphere_zero_iff_norm.mpr h))
      have h2 : ‖x₂.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp x₂.2)
        (fun h => hx₂ (mem_sphere_zero_iff_norm.mpr h))
      simp only [collapseBallToOnePoint, h1, h2, ↓reduceDIte] at hEq
      have hEq' := OnePoint.coe_injective hEq
      exact Subtype.ext (congrArg (fun z : ↥(Metric.ball (0 : Euc n) _) => z.1) hEq')
    · intro y hy
      cases y with
      | infty => exact absurd rfl hy
      | coe z =>
        have hzlt : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
        refine ⟨⟨z.1, Metric.ball_subset_closedBall z.2⟩,
          fun h => ne_of_lt hzlt (mem_sphere_zero_iff_norm.mp h), ?_⟩
        simp [collapseBallToOnePoint, hzlt]
  have hball_lc : LocallyCompactSpace ↥(Metric.ball (0 : Euc n) 1) :=
    Metric.isOpen_ball.locallyCompactSpace
  exact LinearEquiv.ofBijective
    (AS_RelMap (collapseBallToOnePoint n) (continuous_collapseBallToOnePoint n) hmaps k)
    (AS_strong_excision (isClosed_sphereInBall n) isClosed_singleton
      (collapseBallToOnePoint n) (continuous_collapseBallToOnePoint n) hmaps hbij k)

/-- `H_c^n(ball 0 1; ZMod 2) ≃ₗ[ZMod 2] ZMod 2`. -/
noncomputable def AS_compactCohom_openBall_equiv (n : ℕ) :
    AS_CompactCohom ↥(Metric.ball (0 : Euc n) 1) n ≃ₗ[ZMod 2] ZMod 2 :=
  (AS_compactCohom_openBall_relEquiv n n).trans (AS_relCohom_closedBall_sphere_equiv n)

/-- `H_c^k(ball 0 1; ZMod 2) = 0` for `k ≠ n`. -/
lemma AS_compactCohom_openBall_subsingleton (n k : ℕ) (hk : k ≠ n) :
    Subsingleton (AS_CompactCohom ↥(Metric.ball (0 : Euc n) 1) k) := by
  have := AS_relCohom_closedBall_sphere_subsingleton n k hk
  exact (AS_compactCohom_openBall_relEquiv n k).toEquiv.subsingleton

/-- Concentric open balls `ball 0 r ⊆ ball 0 1` (`0 < r < 1`) induce a bijection on `H_c^k`. -/
lemma AS_extZero_concentric_ball_bijective (n : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    Function.Bijective
      (AS_extZero Metric.isOpen_ball (Metric.ball_subset_ball (le_of_lt hr1) :
        Metric.ball (0 : Euc n) r ⊆ Metric.ball (0 : Euc n) 1) k) := by
  let A_r : Set ↥(ClosedBallEuc n) := {x : ↥(ClosedBallEuc n) | r ≤ ‖x.1‖}
  have hAr_closed : IsClosed A_r :=
    isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)
  have hS_Ar : SphereInBall n ⊆ A_r := by
    intro x hx
    have hx1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    change r ≤ ‖x.1‖; linarith
  -- Map f_r : D^n → (ball 0 r)⁺ collapsing A_r to ∞
  let f_r : ↥(ClosedBallEuc n) → OnePoint ↥(Metric.ball (0 : Euc n) r) :=
    onePointCollapse (Metric.ball_subset_ball (le_of_lt hr1)) ∘ collapseBallToOnePoint n
  have hf_r_cont : Continuous f_r :=
    (continuous_onePointCollapse Metric.isOpen_ball _).comp (continuous_collapseBallToOnePoint n)
  have hf_r_maps : f_r '' A_r ⊆ {OnePoint.infty} := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [f_r, Function.comp_apply, collapseBallToOnePoint, onePointCollapse]
    by_cases hx1 : ‖x.1‖ < 1
    · have hnotr : x.1 ∉ Metric.ball (0 : Euc n) r := by
        rw [mem_ball_zero_iff, not_lt]; exact hx
      simp [hx1, hnotr]
    · simp [hx1]
  have hf_r_bij : Set.BijOn f_r A_rᶜ ({OnePoint.infty})ᶜ := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hxr : ‖x.1‖ < r := lt_of_not_ge hx
      have hx1 : ‖x.1‖ < 1 := lt_trans hxr hr1
      have hmemr : x.1 ∈ Metric.ball (0 : Euc n) r := mem_ball_zero_iff.mpr hxr
      simp [f_r, collapseBallToOnePoint, onePointCollapse, hx1, hmemr]
    · intro x₁ hx₁ x₂ hx₂ hEq
      have h1r : ‖x₁.1‖ < r := lt_of_not_ge hx₁
      have h2r : ‖x₂.1‖ < r := lt_of_not_ge hx₂
      have h1 : ‖x₁.1‖ < 1 := lt_trans h1r hr1
      have h2 : ‖x₂.1‖ < 1 := lt_trans h2r hr1
      have hm1 : x₁.1 ∈ Metric.ball (0 : Euc n) r := mem_ball_zero_iff.mpr h1r
      have hm2 : x₂.1 ∈ Metric.ball (0 : Euc n) r := mem_ball_zero_iff.mpr h2r
      simp only [f_r, Function.comp_apply, collapseBallToOnePoint, onePointCollapse,
        h1, h2, hm1, hm2, ↓reduceDIte] at hEq
      have hEq' := OnePoint.coe_injective hEq
      exact Subtype.ext (congrArg (fun z : ↥(Metric.ball (0 : Euc n) _) => z.1) hEq')
    · intro y hy
      cases y with
      | infty => exact absurd rfl hy
      | coe z =>
        have hzr : ‖z.1‖ < r := mem_ball_zero_iff.mp z.2
        have hz1 : ‖z.1‖ < 1 := lt_trans hzr hr1
        refine ⟨⟨z.1, mem_closedBall_zero_iff.mpr (le_of_lt hz1)⟩,
          not_le.mpr hzr, ?_⟩
        simp [f_r, collapseBallToOnePoint, onePointCollapse, hz1, z.2]
  have hballr_lc : LocallyCompactSpace ↥(Metric.ball (0 : Euc n) r) :=
    Metric.isOpen_ball.locallyCompactSpace
  have hExc_r := AS_strong_excision hAr_closed isClosed_singleton f_r hf_r_cont hf_r_maps hf_r_bij k
  have hAnn := AS_relCohom_closedBall_annulus_bijective n r hr0 hr1 k
  have hExc_1 := (AS_compactCohom_openBall_relEquiv n k).bijective
  -- Commutative square: hExc_1 ∘ AS_extZero = hAnn ∘ hExc_r
  have hcomm :
      (AS_compactCohom_openBall_relEquiv n k).toLinearMap.comp
        (AS_extZero Metric.isOpen_ball (Metric.ball_subset_ball (le_of_lt hr1)) k) =
      (AS_RelMap (A := SphereInBall n) (B := A_r)
        (id : ↥(ClosedBallEuc n) → ↥(ClosedBallEuc n)) continuous_id (by simpa using hS_Ar) k).comp
        (AS_RelMap f_r hf_r_cont hf_r_maps k) := by
    apply LinearMap.ext; intro c
    induction c using Submodule.Quotient.induction_on with | H c =>
    rcases c with ⟨⟨c, hc'⟩, hc⟩
    induction c using Submodule.Quotient.induction_on with | H φ =>
    rfl
  have hcomp_bij : Function.Bijective
      ((AS_compactCohom_openBall_relEquiv n k).toLinearMap.comp
        (AS_extZero Metric.isOpen_ball (Metric.ball_subset_ball (le_of_lt hr1)) k)) := by
    rw [hcomm]
    exact hAnn.comp hExc_r
  exact (Function.Bijective.of_comp_iff' hExc_1 _).mp hcomp_bij

/-- Any linear map between two `ZMod 2`-modules both isomorphic to `ZMod 2` is bijective iff
injective iff surjective. -/
lemma bijective_of_injective_equiv_zmod2 {M N : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [AddCommGroup N] [Module (ZMod 2) N]
    (eM : M ≃ₗ[ZMod 2] ZMod 2) (eN : N ≃ₗ[ZMod 2] ZMod 2)
    (f : M →ₗ[ZMod 2] N) (hinj : Function.Injective f) : Function.Bijective f := by
  have : Finite M := Finite.of_equiv (ZMod 2) eM.symm.toEquiv
  have : Finite N := Finite.of_equiv (ZMod 2) eN.symm.toEquiv
  have : Fintype M := Fintype.ofFinite M
  have : Fintype N := Fintype.ofFinite N
  have hcard : Fintype.card M = Fintype.card N := by
    rw [Fintype.card_congr eM.toEquiv, Fintype.card_congr eN.toEquiv]
  exact ⟨hinj, (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩ |>.2⟩

lemma bijective_of_surjective_equiv_zmod2 {M N : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [AddCommGroup N] [Module (ZMod 2) N]
    (eM : M ≃ₗ[ZMod 2] ZMod 2) (eN : N ≃ₗ[ZMod 2] ZMod 2)
    (f : M →ₗ[ZMod 2] N) (hsurj : Function.Surjective f) : Function.Bijective f := by
  have : Finite M := Finite.of_equiv (ZMod 2) eM.symm.toEquiv
  have : Finite N := Finite.of_equiv (ZMod 2) eN.symm.toEquiv
  have : Fintype M := Fintype.ofFinite M
  have : Fintype N := Fintype.ofFinite N
  have hcard : Fintype.card M = Fintype.card N := by
    rw [Fintype.card_congr eM.toEquiv, Fintype.card_congr eN.toEquiv]
  exact ⟨(Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩ |>.1, hsurj⟩

/-- Affine homeomorphism `ball 0 1 ≃ₜ ball p r` for any `p : Euc n` and `0 < r`. -/
noncomputable def affineBallHomeo {n : ℕ} (p : Euc n) {r : ℝ} (hr : 0 < r) :
    ↥(Metric.ball (0 : Euc n) 1) ≃ₜ ↥(Metric.ball p r) where
  toFun x := ⟨p + r • x.1, by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (le_of_lt hr)]
    have hx : ‖x.1‖ < 1 := mem_ball_zero_iff.mp x.2
    nlinarith⟩
  invFun y := ⟨r⁻¹ • (y.1 - p), by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr))]
    have hy : ‖y.1 - p‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using y.2
    calc r⁻¹ * ‖y.1 - p‖ < r⁻¹ * r := mul_lt_mul_of_pos_left hy (inv_pos.mpr hr)
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hr)⟩
  left_inv x := by apply Subtype.ext; simp [smul_smul, inv_mul_cancel₀ (ne_of_gt hr)]
  right_inv y := by apply Subtype.ext; simp [smul_smul, mul_inv_cancel₀ (ne_of_gt hr)]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Any open ball `ball p r ⊆ ball 0 1` (`0 < r`) induces a bijection on `H_c^n`. -/
lemma AS_extZero_subball_bijective {n : ℕ} {p : Euc n} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball p r ⊆ Metric.ball (0 : Euc n) 1) :
    Function.Bijective (AS_extZero Metric.isOpen_ball hsub n) := by
  let R : ℝ := max (‖p‖ + 2) (r + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hr_lt_R : r < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have h1_sub_pR : Metric.ball (0 : Euc n) 1 ⊆ Metric.ball p R := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm]
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    calc ‖x - p‖ ≤ ‖x‖ + ‖p‖ := norm_sub_le x p
    _ < 1 + ‖p‖ := by linarith
    _ ≤ ‖p‖ + 2 := by linarith
    _ ≤ R := le_max_left _ _
  have hr_sub_pR : Metric.ball p r ⊆ Metric.ball p R :=
    Metric.ball_subset_ball (le_of_lt hr_lt_R)
  -- Conjugating by affineBallHomeo p R reduces (ball p r ⊆ ball p R) to (ball 0 (r/R) ⊆ ball 0 1)
  have hconc_bij : Function.Bijective (AS_extZero Metric.isOpen_ball hr_sub_pR n) := by
    have hrR0 : 0 < r / R := div_pos hr hR_pos
    have hrR1 : r / R < 1 := (div_lt_one hR_pos).mpr hr_lt_R
    have hbij0 := AS_extZero_concentric_ball_bijective n (r / R) hrR0 hrR1 n
    let eR := affineBallHomeo p hR_pos
    let er : ↥(Metric.ball (0 : Euc n) (r / R)) ≃ₜ ↥(Metric.ball p r) :=
      { toFun := fun x => ⟨p + R • x.1, by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt hR_pos)]
          have hx : ‖x.1‖ < r / R := mem_ball_zero_iff.mp x.2
          have := mul_lt_mul_of_pos_left hx hR_pos
          rwa [mul_div_cancel₀ r (ne_of_gt hR_pos)] at this⟩
        invFun := fun y => ⟨R⁻¹ • (y.1 - p), by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hR_pos))]
          have hy : ‖y.1 - p‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using y.2
          rw [← div_eq_inv_mul]
          exact div_lt_div_of_pos_right hy hR_pos⟩
        left_inv := fun x => by apply Subtype.ext; simp [smul_smul, inv_mul_cancel₀ (ne_of_gt hR_pos)]
        right_inv := fun y => by apply Subtype.ext; simp [smul_smul, mul_inv_cancel₀ (ne_of_gt hR_pos)]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let eOneR := Homeomorph.onePointCongr eR
    let eOner := Homeomorph.onePointCongr er
    have hcomm :
        (AS_RelMap (A := {OnePoint.infty}) (B := {OnePoint.infty}) eOneR eOneR.continuous
          (by rintro _ ⟨_, rfl, rfl⟩; rfl) n).comp
          (AS_extZero Metric.isOpen_ball hr_sub_pR n) =
        (AS_extZero Metric.isOpen_ball (Metric.ball_subset_ball (le_of_lt hrR1)) n).comp
          (AS_RelMap (A := {OnePoint.infty}) (B := {OnePoint.infty}) eOner eOner.continuous
            (by rintro _ ⟨_, rfl, rfl⟩; rfl) n) := by
      apply LinearMap.ext; intro c
      induction c using Submodule.Quotient.induction_on with | H c =>
      rcases c with ⟨⟨c, hc'⟩, hc⟩
      induction c using Submodule.Quotient.induction_on with | H φ =>
      change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩ :
        AS_CompactCohom ↥(Metric.ball (0 : Euc n) 1) n) =
        Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩
      have hfun : ∀ z : OnePoint ↥(Metric.ball (0 : Euc n) 1),
          onePointCollapse hr_sub_pR (eOneR z) =
          eOner (onePointCollapse (Metric.ball_subset_ball (le_of_lt hrR1)) z) := by
        intro z
        cases z with
        | infty => rfl
        | coe x =>
          simp only [eOneR, eOner, eR, er, affineBallHomeo, onePointCollapse, Homeomorph.onePointCongr]
          have hiff : p + R • x.1 ∈ Metric.ball p r ↔ x.1 ∈ Metric.ball (0 : Euc n) (r / R) := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt hR_pos), mem_ball_zero_iff,
              lt_div_iff₀' hR_pos]
          by_cases hx : x.1 ∈ Metric.ball (0 : Euc n) (r / R)
          · have hpx : p + R • x.1 ∈ Metric.ball p r := hiff.mpr hx
            simp [hx, hpx]
          · have hpx : p + R • x.1 ∉ Metric.ball p r := fun h => hx (hiff.mp h)
            simp [hx, hpx]
      have hpf : AS_FuncPullback eOneR n (AS_FuncPullback (onePointCollapse hr_sub_pR) n φ) =
          AS_FuncPullback (onePointCollapse (Metric.ball_subset_ball (le_of_lt hrR1))) n
            (AS_FuncPullback eOner n φ) := by
        ext t; simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk]
        congr 1; ext j; exact hfun (t j)
      simp only [hpf]
    have heOneR_bij := (AS_RelMap_homeomorph (A := {OnePoint.infty}) (B := {OnePoint.infty}) eOneR
      (by ext z; cases z <;> simp [eOneR]) n).bijective
    have heOner_bij := (AS_RelMap_homeomorph (A := {OnePoint.infty}) (B := {OnePoint.infty}) eOner
      (by ext z; cases z <;> simp [eOner]) n).bijective
    have hcomp_bij : Function.Bijective
        ((AS_RelMap (A := {OnePoint.infty}) (B := {OnePoint.infty}) eOneR eOneR.continuous
          (by rintro _ ⟨_, rfl, rfl⟩; rfl) n).comp
          (AS_extZero Metric.isOpen_ball hr_sub_pR n)) := by
      rw [hcomm]; exact hbij0.comp heOner_bij
    exact (Function.Bijective.of_comp_iff' heOneR_bij _).mp hcomp_bij
  -- Factor AS_extZero (ball p r ⊆ ball p R) through ball 0 1 → injectivity → bijectivity!
  have hcomp_eq : (AS_extZero Metric.isOpen_ball h1_sub_pR n).comp
      (AS_extZero Metric.isOpen_ball hsub n) = AS_extZero Metric.isOpen_ball hr_sub_pR n :=
    AS_extZero_comp Metric.isOpen_ball Metric.isOpen_ball hsub h1_sub_pR n
  have hinj : Function.Injective (AS_extZero Metric.isOpen_ball hsub n) := by
    apply Function.Injective.of_comp (f := AS_extZero Metric.isOpen_ball h1_sub_pR n)
    change Function.Injective ((AS_extZero Metric.isOpen_ball h1_sub_pR n).comp
      (AS_extZero Metric.isOpen_ball hsub n))
    rw [hcomp_eq]
    exact hconc_bij.1
  let e_pr : AS_CompactCohom ↥(Metric.ball p r) n ≃ₗ[ZMod 2] ZMod 2 :=
    (AS_RelMap_homeomorph (A := {OnePoint.infty}) (B := {OnePoint.infty})
      (Homeomorph.onePointCongr (affineBallHomeo p hr))
      (by ext z; cases z <;> simp) n).trans (AS_compactCohom_openBall_equiv n)
  exact bijective_of_injective_equiv_zmod2 e_pr (AS_compactCohom_openBall_equiv n) _ hinj

/-- A homeomorphism `e : U ≃ₜ V` induces a linear equivalence `AS_CompactCohom V k ≃ₗ AS_CompactCohom U k`. -/
noncomputable def AS_CompactCohom_homeomorph {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    (e : U ≃ₜ V) (k : ℕ) : AS_CompactCohom V k ≃ₗ[ZMod 2] AS_CompactCohom U k :=
  AS_RelMap_homeomorph (A := {OnePoint.infty}) (B := {OnePoint.infty})
    (Homeomorph.onePointCongr e) (by ext z; cases z <;> simp) k

/-- Any inclusion `U ⊆ V` of open sets in a `T2Space` where both `U` and `V` are homeomorphic to
`Metric.ball (0 : Euc n) 1` induces a bijection on `H_c^n`. -/
lemma AS_extZero_coordBall_bijective
    {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
    (eU : ↥U ≃ₜ ↥(Metric.ball (0 : Euc n) 1))
    (eV : ↥V ≃ₜ ↥(Metric.ball (0 : Euc n) 1)) :
    Function.Bijective (AS_extZero hU hUV n) := by
  -- Pick a point u₀ ∈ U (exists since U ≃ₜ ball 0 1 and 0 ∈ ball 0 1)
  let u₀ : ↥U := eU.symm ⟨0, Metric.mem_ball_self zero_lt_one⟩
  let p : Euc n := (eV ⟨u₀.1, hUV u₀.2⟩).1
  -- Push U into ball 0 1 via eV: open neighborhood of p
  let O : Set (Euc n) := (Subtype.val : ↥(Metric.ball (0 : Euc n) 1) → Euc n) ''
    (eV '' ((Subtype.val : ↥V → X) ⁻¹' U))
  have hO_open : IsOpen O :=
    Metric.isOpen_ball.isOpenMap_subtype_val _
      (eV.isOpenMap _ (hU.preimage continuous_subtype_val))
  have hp_O : p ∈ O := ⟨eV ⟨u₀.1, hUV u₀.2⟩, ⟨⟨u₀.1, hUV u₀.2⟩, u₀.2, rfl⟩, rfl⟩
  obtain ⟨r, hr_pos, hball_O⟩ := Metric.isOpen_iff.mp hO_open p hp_O
  have hball_sub1 : Metric.ball p r ⊆ Metric.ball (0 : Euc n) 1 := by
    intro y hy
    rcases hball_O hy with ⟨z, _, rfl⟩
    exact z.2
  -- Pull Metric.ball p r back to X via eV.symm
  let B₀ : Set X := (Subtype.val : ↥V → X) '' (eV.symm '' ((Subtype.val : ↥(Metric.ball (0 : Euc n) 1) → Euc n) ⁻¹' Metric.ball p r))
  have hB₀_open : IsOpen B₀ :=
    hV.isOpenMap_subtype_val _ (eV.symm.isOpenMap _ (Metric.isOpen_ball.preimage continuous_subtype_val))
  have hB₀_U : B₀ ⊆ U := by
    rintro _ ⟨v, ⟨y, hy, rfl⟩, rfl⟩
    rcases hball_O hy with ⟨z, ⟨v', hv'U, hz_eq⟩, hy_eq⟩
    have hyz : y = z := Subtype.ext hy_eq.symm
    have hvv' : eV.symm y = v' := by rw [hyz, ← hz_eq, eV.symm_apply_apply]
    rw [hvv']
    exact hv'U
  have hB₀_V : B₀ ⊆ V := hB₀_U.trans hUV
  -- Show AS_extZero B₀ V is bijective by conjugating with eV to AS_extZero (ball p r ⊆ ball 0 1)
  let eB₀ : ↥B₀ ≃ₜ ↥(Metric.ball p r) :=
    { toFun := fun b => ⟨(eV ⟨b.1, hB₀_V b.2⟩).1, by
        rcases b.2 with ⟨v, ⟨y, hy, rfl⟩, hEq⟩
        have hv : (⟨b.1, hB₀_V b.2⟩ : ↥V) = eV.symm y := Subtype.ext hEq.symm
        rw [hv, eV.apply_symm_apply]
        exact hy⟩
      invFun := fun y => ⟨(eV.symm ⟨y.1, hball_sub1 y.2⟩).1,
        ⟨eV.symm ⟨y.1, hball_sub1 y.2⟩, ⟨⟨y.1, hball_sub1 y.2⟩, y.2, rfl⟩, rfl⟩⟩
      left_inv := fun b => by
        apply Subtype.ext
        change (eV.symm (eV ⟨b.1, hB₀_V b.2⟩)).1 = b.1
        rw [eV.symm_apply_apply]
      right_inv := fun y => by
        apply Subtype.ext
        change (eV (eV.symm ⟨y.1, hball_sub1 y.2⟩)).1 = y.1
        rw [eV.apply_symm_apply]
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_subtype_val.comp (eV.continuous.comp
          (Continuous.subtype_mk continuous_subtype_val _))) _
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_subtype_val.comp (eV.symm.continuous.comp
          (Continuous.subtype_mk continuous_subtype_val _))) _ }
  have hB₀V_bij : Function.Bijective (AS_extZero hB₀_open hB₀_V n) := by
    let eOneV := Homeomorph.onePointCongr eV
    let eOneB := Homeomorph.onePointCongr eB₀
    have hcomm :
        (AS_RelMap (A := {OnePoint.infty}) (B := {OnePoint.infty}) eOneV.symm eOneV.symm.continuous
          (by rintro _ ⟨_, rfl, rfl⟩; rfl) n).comp
          (AS_extZero hB₀_open hB₀_V n) =
        (AS_extZero Metric.isOpen_ball hball_sub1 n).comp
          (AS_RelMap (A := {OnePoint.infty}) (B := {OnePoint.infty}) eOneB.symm eOneB.symm.continuous
            (by rintro _ ⟨_, rfl, rfl⟩; rfl) n) := by
      apply LinearMap.ext; intro c
      induction c using Submodule.Quotient.induction_on with | H c =>
      rcases c with ⟨⟨c, hc'⟩, hc⟩
      induction c using Submodule.Quotient.induction_on with | H φ =>
      change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩ :
        AS_CompactCohom ↥(Metric.ball (0 : Euc n) 1) n) =
        Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩
      have hfun : ∀ z : OnePoint ↥(Metric.ball (0 : Euc n) 1),
          onePointCollapse hB₀_V (eOneV.symm z) =
          eOneB.symm (onePointCollapse hball_sub1 z) := by
        intro z
        cases z with
        | infty => rfl
        | coe y =>
          have hiff : (eV.symm y).1 ∈ B₀ ↔ y.1 ∈ Metric.ball p r := by
            constructor
            · rintro ⟨v, ⟨y', hy', rfl⟩, hEq⟩
              have : y = y' := eV.symm.injective (Subtype.ext hEq.symm)
              rwa [this]
            · intro hy; exact ⟨eV.symm y, ⟨y, hy, rfl⟩, rfl⟩
          change onePointCollapse hB₀_V (OnePoint.some (eV.symm y)) =
            eOneB.symm (onePointCollapse hball_sub1 (OnePoint.some y))
          by_cases hy : y.1 ∈ Metric.ball p r
          · have hB : (eV.symm y).1 ∈ B₀ := hiff.mpr hy
            simp only [onePointCollapse, hy, hB, ↓reduceDIte]
            change OnePoint.some (⟨(eV.symm y).1, hB⟩ : ↥B₀) =
              OnePoint.some (eB₀.symm ⟨y.1, hy⟩)
            rfl
          · have hB : (eV.symm y).1 ∉ B₀ := fun h => hy (hiff.mp h)
            simp only [onePointCollapse, hy, hB, ↓reduceDIte]
            rfl
      have hpf : AS_FuncPullback eOneV.symm n (AS_FuncPullback (onePointCollapse hB₀_V) n φ) =
          AS_FuncPullback (onePointCollapse hball_sub1) n (AS_FuncPullback eOneB.symm n φ) := by
        ext t; simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk]
        congr 1; ext j; exact hfun (t j)
      simp only [hpf]
    have hbij1 := (AS_RelMap_homeomorph (A := {OnePoint.infty}) (B := {OnePoint.infty}) eOneV.symm
      (by ext z; cases z <;> simp [eOneV]) n).bijective
    have hbij2 := (AS_RelMap_homeomorph (A := {OnePoint.infty}) (B := {OnePoint.infty}) eOneB.symm
      (by ext z; cases z <;> simp [eOneB]) n).bijective
    have hcomp_bij : Function.Bijective
        ((AS_RelMap (A := {OnePoint.infty}) (B := {OnePoint.infty}) eOneV.symm eOneV.symm.continuous
          (by rintro _ ⟨_, rfl, rfl⟩; rfl) n).comp
          (AS_extZero hB₀_open hB₀_V n)) := by
      rw [hcomm]; exact (AS_extZero_subball_bijective hr_pos hball_sub1).comp hbij2
    exact (Function.Bijective.of_comp_iff' hbij1 _).mp hcomp_bij
  -- Since AS_extZero B₀ V = AS_extZero U V ∘ AS_extZero B₀ U is surjective, AS_extZero U V is surjective → bijective!
  have hcomp_eq : (AS_extZero hU hUV n).comp (AS_extZero hB₀_open hB₀_U n) =
      AS_extZero hB₀_open hB₀_V n :=
    AS_extZero_comp hB₀_open hU hB₀_U hUV n
  have hsurj : Function.Surjective (AS_extZero hU hUV n) := by
    intro y
    obtain ⟨z, hz⟩ := hB₀V_bij.2 y
    rw [← hcomp_eq] at hz
    exact ⟨AS_extZero hB₀_open hB₀_U n z, hz⟩
  let e_U : AS_CompactCohom ↥U n ≃ₗ[ZMod 2] ZMod 2 :=
    (AS_CompactCohom_homeomorph eU.symm n).trans (AS_compactCohom_openBall_equiv n)
  let e_V : AS_CompactCohom ↥V n ≃ₗ[ZMod 2] ZMod 2 :=
    (AS_CompactCohom_homeomorph eV.symm n).trans (AS_compactCohom_openBall_equiv n)
  exact bijective_of_surjective_equiv_zmod2 e_U e_V _ hsurj

/-- Open boxes in `Euc n`: `{x | ∀ i, a i < x i ∧ x i < b i}`. -/
def OpenBox {n : ℕ} (a b : Fin n → ℝ) : Set (Euc n) :=
  {x | ∀ i : Fin n, a i < x i ∧ x i < b i}

lemma isOpen_openBox {n : ℕ} (a b : Fin n → ℝ) : IsOpen (OpenBox a b) := by
  have heq : OpenBox a b = ⋂ i : Fin n,
      ((fun x : Euc n => x i) ⁻¹' Set.Ioo (a i) (b i)) := by
    ext x; simp [OpenBox, Set.mem_Ioo]
  rw [heq]
  exact isOpen_iInter_of_finite (fun i =>
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) i))

lemma openBox_inter {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n → ℝ) :
    OpenBox a₁ b₁ ∩ OpenBox a₂ b₂ =
      OpenBox (fun i => max (a₁ i) (a₂ i)) (fun i => min (b₁ i) (b₂ i)) := by
  ext x
  simp only [Set.mem_inter_iff, OpenBox, Set.mem_ofPred_eq, max_lt_iff, lt_min_iff]
  constructor
  · intro ⟨h1, h2⟩ i; exact ⟨⟨(h1 i).1, (h2 i).1⟩, ⟨(h1 i).2, (h2 i).2⟩⟩
  · intro h; exact ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩, fun i => ⟨(h i).1.2, (h i).2.2⟩⟩

/-- Explicit homeomorphism from the unit cube `(-1, 1)^n` to the unit ball `Metric.ball 0 1`
using the `ℓ^∞`/`ℓ^2` radial rescaling `x ↦ (‖x‖_∞ / ‖x‖_2) • x`. -/
noncomputable def unitCubeHomeoBall (n : ℕ) :
    ↥(OpenBox (fun _ : Fin n => (-1 : ℝ)) (fun _ => (1 : ℝ))) ≃ₜ
      ↥(Metric.ball (0 : Euc n) 1) := by
  classical
  cases n with
  | zero =>
    exact
      { toFun := fun _ => ⟨0, Metric.mem_ball_self zero_lt_one⟩
        invFun := fun _ => ⟨0, fun i => Fin.elim0 i⟩
        left_inv := fun x => Subtype.ext (Subsingleton.elim _ _)
        right_inv := fun y => Subtype.ext (Subsingleton.elim _ _)
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
  | succ m =>
    let n := m + 1
    let infNorm : Euc n → ℝ := fun x =>
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n => |x i|)
    have hinf_nonneg : ∀ x : Euc n, 0 ≤ infNorm x := fun x =>
      le_trans (abs_nonneg (x 0)) (Finset.le_sup' (fun i : Fin n => |x i|) (Finset.mem_univ 0))
    have hinf_le_norm : ∀ x : Euc n, infNorm x ≤ ‖x‖ := by
      intro x
      rw [Finset.sup'_le_iff]
      intro i _
      exact PiLp.norm_apply_le x i
    have hnorm_le_inf : ∀ x : Euc n, ‖x‖ ≤ Real.sqrt n * infNorm x := by
      intro x
      rw [EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin n, ‖x i‖ ^ 2 ≤ n * (infNorm x) ^ 2 := by
        calc
          ∑ i : Fin n, ‖x i‖ ^ 2
              ≤ ∑ _i : Fin n, (infNorm x) ^ 2 := by
                refine Finset.sum_le_sum (fun i _ => ?_)
                rw [Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (Finset.le_sup' (fun j : Fin n => |x j|) (Finset.mem_univ i)) 2
          _ = n * (infNorm x) ^ 2 := by simp
      calc
        Real.sqrt (∑ i : Fin n, ‖x i‖ ^ 2)
            ≤ Real.sqrt (n * (infNorm x) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt n * Real.sqrt ((infNorm x) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
        _ = Real.sqrt n * infNorm x := by rw [Real.sqrt_sq (hinf_nonneg x)]
    have hinf_eq_zero : ∀ x : Euc n, infNorm x = 0 ↔ x = 0 := by
      intro x
      constructor
      · intro h
        have hnorm0 : ‖x‖ ≤ 0 := by
          have := hnorm_le_inf x; rw [h, mul_zero] at this; exact this
        exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg x))
      · rintro rfl
        have h0 : infNorm 0 ≤ 0 := by simpa using hinf_le_norm 0
        exact le_antisymm h0 (hinf_nonneg 0)
    have hinf_smul : ∀ (c : ℝ) (hc : 0 ≤ c) (x : Euc n), infNorm (c • x) = c * infNorm x := by
      intro c hc x
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro i _
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j : Fin n => |x j|) (Finset.mem_univ i)) hc
      · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin n => |x j|)
        change c * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n => |x j|) ≤ infNorm (c • x)
        rw [hi]
        have : c * |x i| = |(c • x) i| := by
          simp [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
        rw [this]
        exact Finset.le_sup' (fun j : Fin n => |(c • x) j|) (Finset.mem_univ i)
    have hinf_cont : Continuous infNorm := by
      have h : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
          Continuous (fun x : Euc n => s.sup' hs (fun i => |x i|)) := by
        intro s
        refine Finset.induction_on s (fun h => absurd h Finset.not_nonempty_empty) ?_
        intro a s ha ih _
        by_cases hs : s.Nonempty
        · have heq : (fun x : Euc n => (insert a s).sup' (Finset.insert_nonempty a s) (fun i => |x i|)) =
              fun x => max |x a| (s.sup' hs (fun i => |x i|)) := by
            ext x; exact Finset.sup'_insert hs _
          rw [heq]
          exact ((PiLp.continuous_apply 2 (fun _ => ℝ) a).abs).max (ih hs)
        · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
          subst hs_empty
          exact (PiLp.continuous_apply 2 (fun _ => ℝ) a).abs
      exact h Finset.univ Finset.univ_nonempty
    let fwd : Euc n → Euc n := fun x => if x = 0 then 0 else (infNorm x / ‖x‖) • x
    let bwd : Euc n → Euc n := fun y => if y = 0 then 0 else (‖y‖ / infNorm y) • y
    have hfwd_norm : ∀ x : Euc n, ‖fwd x‖ = infNorm x := by
      intro x
      by_cases hx : x = 0
      · subst hx; simp [fwd, (hinf_eq_zero 0).mpr rfl]
      · simp only [fwd, hx, ↓reduceIte, norm_smul,
          Real.norm_of_nonneg (div_nonneg (hinf_nonneg x) (norm_nonneg x))]
        exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)
    have hbwd_inf : ∀ y : Euc n, infNorm (bwd y) = ‖y‖ := by
      intro y
      by_cases hy : y = 0
      · subst hy; simp [bwd, (hinf_eq_zero 0).mpr rfl]
      · simp only [bwd, hy, ↓reduceIte]
        have hpos : 0 ≤ ‖y‖ / infNorm y := div_nonneg (norm_nonneg y) (hinf_nonneg y)
        rw [hinf_smul _ hpos y]
        exact div_mul_cancel₀ _ (mt (hinf_eq_zero y).mp hy)
    have hfwd_cont : Continuous fwd := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x = 0
      · subst hx
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨ε, hε, fun y hy => ?_⟩
        rw [dist_zero_right] at hy
        rw [show fwd 0 = 0 by simp [fwd], dist_zero_right, hfwd_norm y]
        exact lt_of_le_of_lt (hinf_le_norm y) hy
      · have hopen : IsOpen ({0}ᶜ : Set (Euc n)) := isClosed_singleton.isOpen_compl
        have hcont_on : ContinuousOn (fun y : Euc n => (infNorm y / ‖y‖) • y) {0}ᶜ :=
          (hinf_cont.continuousOn.div continuous_norm.continuousOn
            (fun y hy => norm_ne_zero_iff.mpr hy)).smul continuousOn_id
        have hAt := hcont_on.continuousAt (hopen.mem_nhds hx)
        refine hAt.congr (Filter.eventuallyEq_iff_exists_mem.mpr ⟨{0}ᶜ, hopen.mem_nhds hx, ?_⟩)
        intro y hy
        have hne : y ≠ 0 := hy
        simp [fwd, hne]
    have hbwd_cont : Continuous bwd := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y = 0
      · subst hy
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
        refine ⟨ε / Real.sqrt n, div_pos hε hsqn, fun z hz => ?_⟩
        rw [dist_zero_right] at hz
        rw [show bwd 0 = 0 by simp [bwd], dist_zero_right]
        have h1 : ‖bwd z‖ ≤ Real.sqrt n * ‖z‖ := by
          have := hnorm_le_inf (bwd z); rwa [hbwd_inf z] at this
        have h2 : Real.sqrt n * ‖z‖ < ε := by
          have := mul_lt_mul_of_pos_left hz hsqn
          rwa [mul_div_cancel₀ ε (ne_of_gt hsqn)] at this
        exact lt_of_le_of_lt h1 h2
      · have hopen : IsOpen ({0}ᶜ : Set (Euc n)) := isClosed_singleton.isOpen_compl
        have hcont_on : ContinuousOn (fun z : Euc n => (‖z‖ / infNorm z) • z) {0}ᶜ :=
          (continuous_norm.continuousOn.div hinf_cont.continuousOn
            (fun z hz => mt (hinf_eq_zero z).mp hz)).smul continuousOn_id
        have hAt := hcont_on.continuousAt (hopen.mem_nhds hy)
        refine hAt.congr (Filter.eventuallyEq_iff_exists_mem.mpr ⟨{0}ᶜ, hopen.mem_nhds hy, ?_⟩)
        intro z hz
        have hne : z ≠ 0 := hz
        simp [bwd, hne]
    exact
      { toFun := fun x => ⟨fwd x.1, by
          rw [mem_ball_zero_iff, hfwd_norm x.1, Finset.sup'_lt_iff]
          intro i _
          exact abs_lt.mpr (x.2 i)⟩
        invFun := fun y => ⟨bwd y.1, by
          intro i
          rw [← abs_lt]
          have hlt : infNorm (bwd y.1) < 1 := by rw [hbwd_inf]; exact mem_ball_zero_iff.mp y.2
          exact lt_of_le_of_lt (Finset.le_sup' (fun j : Fin n => |(bwd y.1) j|) (Finset.mem_univ i)) hlt⟩
        left_inv := fun x => by
          apply Subtype.ext
          by_cases hx : x.1 = 0
          · simp [fwd, bwd, hx]
          · have hfx_ne : fwd x.1 ≠ 0 := by
              intro h0
              have := hfwd_norm x.1
              rw [h0, norm_zero] at this
              exact hx ((hinf_eq_zero x.1).mp this.symm)
            have hpos : 0 ≤ infNorm x.1 / ‖x.1‖ := div_nonneg (hinf_nonneg x.1) (norm_nonneg x.1)
            have hinf_fx : infNorm (fwd x.1) = (infNorm x.1 / ‖x.1‖) * infNorm x.1 := by
              simp only [fwd, hx, ↓reduceIte]
              exact hinf_smul _ hpos x.1
            simp only [bwd, hfx_ne, ↓reduceIte, hfwd_norm, hinf_fx]
            simp only [fwd, hx, ↓reduceIte, smul_smul]
            have hinf_ne : infNorm x.1 ≠ 0 := mt (hinf_eq_zero x.1).mp hx
            have hnorm_ne : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr hx
            have hcoeff : infNorm x.1 / (infNorm x.1 / ‖x.1‖ * infNorm x.1) * (infNorm x.1 / ‖x.1‖) = 1 := by
              field_simp
            rw [hcoeff, one_smul]
        right_inv := fun y => by
          apply Subtype.ext
          by_cases hy : y.1 = 0
          · simp [fwd, bwd, hy]
          · have hby_ne : bwd y.1 ≠ 0 := by
              intro h0
              have := hbwd_inf y.1
              rw [h0, (hinf_eq_zero 0).mpr rfl] at this
              exact hy (norm_eq_zero.mp this.symm)
            have hpos : 0 ≤ ‖y.1‖ / infNorm y.1 := div_nonneg (norm_nonneg y.1) (hinf_nonneg y.1)
            have hnorm_by : ‖bwd y.1‖ = (‖y.1‖ / infNorm y.1) * ‖y.1‖ := by
              simp only [bwd, hy, ↓reduceIte, norm_smul, Real.norm_of_nonneg hpos]
            simp only [fwd, hby_ne, ↓reduceIte, hbwd_inf, hnorm_by]
            simp only [bwd, hy, ↓reduceIte, smul_smul]
            have hinf_ne : infNorm y.1 ≠ 0 := mt (hinf_eq_zero y.1).mp hy
            have hnorm_ne : ‖y.1‖ ≠ 0 := norm_ne_zero_iff.mpr hy
            have hcoeff : ‖y.1‖ / (‖y.1‖ / infNorm y.1 * ‖y.1‖) * (‖y.1‖ / infNorm y.1) = 1 := by
              field_simp
            rw [hcoeff, one_smul]
        continuous_toFun := continuous_induced_rng.mpr (hfwd_cont.comp continuous_subtype_val)
        continuous_invFun := continuous_induced_rng.mpr (hbwd_cont.comp continuous_subtype_val) }

/-- Any nonempty open box `OpenBox a b` in `Euc n` is homeomorphic to `Metric.ball (0 : Euc n) 1`. -/
noncomputable def openBoxHomeoBall {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i < b i) :
    ↥(OpenBox a b) ≃ₜ ↥(Metric.ball (0 : Euc n) 1) :=
  let aff : ↥(OpenBox a b) ≃ₜ ↥(OpenBox (fun _ : Fin n => (-1 : ℝ)) (fun _ => (1 : ℝ))) :=
    { toFun := fun x => ⟨WithLp.toLp 2 (fun i : Fin n => (2 * x.1 i - (a i + b i)) / (b i - a i)), by
        intro i
        have hpos : 0 < b i - a i := sub_pos.mpr (hab i)
        have hxi := x.2 i
        change -1 < (2 * x.1 i - (a i + b i)) / (b i - a i) ∧ (2 * x.1 i - (a i + b i)) / (b i - a i) < 1
        constructor
        · rw [lt_div_iff₀ hpos]; linarith
        · rw [div_lt_iff₀ hpos]; linarith⟩
      invFun := fun y => ⟨WithLp.toLp 2 (fun i : Fin n => ((b i - a i) * y.1 i + (a i + b i)) / 2), by
        intro i
        have hpos : 0 < b i - a i := sub_pos.mpr (hab i)
        have hyi := y.2 i
        change a i < ((b i - a i) * y.1 i + (a i + b i)) / 2 ∧ ((b i - a i) * y.1 i + (a i + b i)) / 2 < b i
        constructor <;> nlinarith⟩
      left_inv := fun x => by
        apply Subtype.ext; ext i
        have hne : b i - a i ≠ 0 := ne_of_gt (sub_pos.mpr (hab i))
        change ((b i - a i) * ((2 * x.1 i - (a i + b i)) / (b i - a i)) + (a i + b i)) / 2 = x.1 i
        field_simp; ring
      right_inv := fun y => by
        apply Subtype.ext; ext i
        have hne : b i - a i ≠ 0 := ne_of_gt (sub_pos.mpr (hab i))
        change (2 * (((b i - a i) * y.1 i + (a i + b i)) / 2) - (a i + b i)) / (b i - a i) = y.1 i
        field_simp; ring
      continuous_toFun := by
        refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp ?_) _
        rw [continuous_pi_iff]; intro i
        exact (((continuous_const.mul ((PiLp.continuous_apply 2 (fun _ => ℝ) i).comp
          continuous_subtype_val)).sub continuous_const).div_const _)
      continuous_invFun := by
        refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp ?_) _
        rw [continuous_pi_iff]; intro i
        exact (((continuous_const.mul ((PiLp.continuous_apply 2 (fun _ => ℝ) i).comp
          continuous_subtype_val)).add continuous_const).div_const _) }
  aff.trans (unitCubeHomeoBall n)

/-- Compactly supported cohomology of the empty set vanishes in every degree `k`. -/
lemma AS_compactCohom_empty_subsingleton {X : Type*} [TopologicalSpace X] (k : ℕ) :
    Subsingleton (AS_CompactCohom ↥(∅ : Set X) k) := by
  have huniv : ({OnePoint.infty} : Set (OnePoint ↥(∅ : Set X))) = Set.univ := by
    ext x; cases x with
    | infty => simp
    | coe u => exact u.2.elim
  rw [subsingleton_iff]
  intro a b
  suffices h0 : ∀ u : AS_CompactCohom ↥(∅ : Set X) k, u = 0 by rw [h0 a, h0 b]
  intro u
  induction u using Submodule.Quotient.induction_on with | H u =>
  rcases u with ⟨⟨c, hc_inf⟩, hc⟩
  induction c using Submodule.Quotient.induction_on with | H φ =>
  have hφ0 : (Submodule.Quotient.mk φ : AS_Cochain (OnePoint ↥(∅ : Set X)) k) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero]
    have hloc : IsLocallyZero ↥({OnePoint.infty} : Set (OnePoint ↥(∅ : Set X))) k
        (AS_FuncPullback (Subtype.val : ↥({OnePoint.infty} : Set (OnePoint ↥(∅ : Set X))) → OnePoint ↥(∅ : Set X)) k φ) :=
      (Submodule.Quotient.mk_eq_zero _).mp hc_inf
    rcases hloc with ⟨𝒰, _, hcov, hzero⟩
    have hmem : (⟨OnePoint.infty, rfl⟩ : ↥({OnePoint.infty} : Set (OnePoint ↥(∅ : Set X)))) ∈ ⋃₀ 𝒰 := by
      rw [hcov]; trivial
    rcases hmem with ⟨U, hU, hmemU⟩
    refine ⟨{Set.univ}, by simp, by simp, fun _ _ x _ => ?_⟩
    have hx : x = fun _ => OnePoint.infty := by
      ext j; cases h : x j with
      | infty => rfl
      | coe u => exact u.2.elim
    rw [hx]
    exact hzero U hU (fun _ => ⟨OnePoint.infty, rfl⟩) (fun _ => hmemU)
  have hsub : (⟨⟨Submodule.Quotient.mk φ, hc_inf⟩, hc⟩ :
      (AS_RelComplex (OnePoint ↥(∅ : Set X)) {OnePoint.infty}).cocycles k) = 0 :=
    Subtype.ext (Subtype.ext hφ0)
  rw [hsub, Submodule.Quotient.mk_zero]

/-- For ANY open box `OpenBox a b` (empty or nonempty) in `Euc n` and any `k > n`,
`H_c^k(OpenBox a b) = 0`. -/
lemma AS_compactCohom_openBox_vanish {n : ℕ} (a b : Fin n → ℝ) (k : ℕ) (hk : n < k) :
    Subsingleton (AS_CompactCohom ↥(OpenBox a b) k) := by
  by_cases hab : ∀ i, a i < b i
  · have := AS_compactCohom_openBall_subsingleton n k (ne_of_gt hk)
    exact (AS_CompactCohom_homeomorph (openBoxHomeoBall a b hab).symm k).toEquiv.subsingleton
  · have hemp : OpenBox a b = ∅ := by
      ext x; simp only [OpenBox, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx; exact hab (fun i => lt_trans (hx i).1 (hx i).2)
    rw [hemp]
    exact AS_compactCohom_empty_subsingleton k

/-- By induction on `r`, any finite union of `r` open boxes in `Euc n` has vanishing `H_c^k` for `k > n`. -/
lemma AS_compactCohom_finUnion_openBox_vanish {n : ℕ} :
    ∀ (r : ℕ) (a b : Fin r → Fin n → ℝ) (k : ℕ), n < k →
      Subsingleton (AS_CompactCohom ↥(⋃ i : Fin r, OpenBox (a i) (b i)) k)
  | 0, a, b, k, _ => by
    rw [show (⋃ i : Fin 0, OpenBox (a i) (b i)) = (∅ : Set (Euc n)) by simp]
    exact AS_compactCohom_empty_subsingleton k
  | r + 1, a, b, k, hk => by
    let U : Set (Euc n) := ⋃ i : Fin r, OpenBox (a i.castSucc) (b i.castSucc)
    let V : Set (Euc n) := OpenBox (a (Fin.last r)) (b (Fin.last r))
    have hU_open : IsOpen U := isOpen_iUnion (fun i => isOpen_openBox _ _)
    have hV_open : IsOpen V := isOpen_openBox _ _
    have hunion : (⋃ i : Fin (r + 1), OpenBox (a i) (b i)) = U ∪ V := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, U, V]
      constructor
      · rintro ⟨i, hi⟩
        refine Fin.lastCases (motive := fun i => x ∈ OpenBox (a i) (b i) → _) (fun h => Or.inr h) (fun j h => Or.inl ⟨j, h⟩) i hi
      · rintro (⟨j, hj⟩ | h)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last r, h⟩
    have hinter : U ∩ V = ⋃ i : Fin r, OpenBox
        (fun l => max (a i.castSucc l) (a (Fin.last r) l))
        (fun l => min (b i.castSucc l) (b (Fin.last r) l)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iUnion, U, V]
      constructor
      · rintro ⟨⟨i, hi⟩, hV⟩
        refine ⟨i, ?_⟩
        rw [← openBox_inter]; exact ⟨hi, hV⟩
      · rintro ⟨i, hi⟩
        rw [← openBox_inter] at hi
        exact ⟨⟨i, hi.1⟩, hi.2⟩
    have hUV_vanish : Subsingleton (AS_CompactCohom ↥(U ∩ V) (k + 1)) := by
      rw [hinter]
      exact AS_compactCohom_finUnion_openBox_vanish r _ _ (k + 1) (by omega)
    have hU_vanish : Subsingleton (AS_CompactCohom ↥U k) :=
      AS_compactCohom_finUnion_openBox_vanish r _ _ k hk
    have hV_vanish : Subsingleton (AS_CompactCohom ↥V k) :=
      AS_compactCohom_openBox_vanish _ _ k hk
    rw [hunion, subsingleton_iff]
    intro x y
    suffices h0 : ∀ w : AS_CompactCohom ↥(U ∪ V) k, w = 0 by rw [h0 x, h0 y]
    intro w
    obtain ⟨u, v, huv⟩ := AS_compactCohom_mv_surj hU_open hV_open k hUV_vanish w
    rw [← huv, Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, map_zero, add_zero]

/-- Every open subset `U ⊆ Euc n` has vanishing `H_c^k(U)` for all `k > n`. -/
lemma AS_compactCohom_open_euc_vanish {n : ℕ} {U : Set (Euc n)} (hU : IsOpen U)
    (k : ℕ) (hk : n < k) :
    Subsingleton (AS_CompactCohom ↥U k) := by
  have hU_lc : LocallyCompactSpace ↥U := hU.locallyCompactSpace
  rw [subsingleton_iff]
  intro a b
  suffices h0 : ∀ α : AS_CompactCohom ↥U k, α = 0 by rw [h0 a, h0 b]
  intro α
  obtain ⟨W, hW_open, hinfW, α_W, hαW⟩ := AS_compactCohom_exists_nbhd_lift k α
  -- K := (OnePoint.some ⁻¹' W)ᶜ is compact in U
  rw [OnePoint.isOpen_iff_of_mem hinfW] at hW_open
  let K : Set (Euc n) := Subtype.val '' ((OnePoint.some : ↥U → OnePoint ↥U) ⁻¹' W)ᶜ
  have hK_comp : IsCompact K := hW_open.2.image continuous_subtype_val
  have hK_sub : K ⊆ U := by rintro _ ⟨u, _, rfl⟩; exact u.2
  -- Cover K by finitely many open boxes inside U
  have hbox_ex : ∀ x ∈ K, ∃ (a b : Fin n → ℝ), x ∈ OpenBox a b ∧ OpenBox a b ⊆ U := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x (hK_sub hx)
    let δ : ℝ := ε / (Real.sqrt n + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    refine ⟨fun i => x i - δ, fun i => x i + δ, ?_, ?_⟩
    · intro i; constructor <;> linarith
    · intro y hy
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin n, ‖y i - x i‖ ^ 2 ≤ n * δ ^ 2 := by
        calc
          ∑ i : Fin n, ‖y i - x i‖ ^ 2
              ≤ ∑ _i : Fin n, δ ^ 2 := by
                refine Finset.sum_le_sum (fun i _ => ?_)
                rw [Real.norm_eq_abs]
                have hlt : |y i - x i| < δ := abs_lt.mpr ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
                exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hlt) 2
          _ = n * δ ^ 2 := by simp
      calc
        Real.sqrt (∑ i : Fin n, ‖y i - x i‖ ^ 2)
            ≤ Real.sqrt (n * δ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt n * δ := by
              rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (le_of_lt hδ)]
        _ < (Real.sqrt n + 1) * δ := by nlinarith
        _ = ε := mul_div_cancel₀ ε (by positivity)
  choose a_of b_of hx_box hbox_U using hbox_ex
  obtain ⟨F, hF⟩ := hK_comp.elim_finite_subcover
    (fun x : ↥K => OpenBox (a_of x.1 x.2) (b_of x.1 x.2))
    (fun x => isOpen_openBox _ _)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hx_box x hx⟩)
  let r := F.card
  let eF : Fin r ≃ ↥F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let V : Set (Euc n) := ⋃ i : Fin r, OpenBox (a_of (eF i).1.1 (eF i).1.2) (b_of (eF i).1.1 (eF i).1.2)
  have hV_open : IsOpen V := isOpen_iUnion (fun _ => isOpen_openBox _ _)
  have hV_sub_U : V ⊆ U := by
    rintro x hx; rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    exact hbox_U _ _ hi
  have hK_sub_V : K ⊆ V := by
    intro x hx
    obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hF hx)
    refine Set.mem_iUnion.mpr ⟨eF.symm ⟨y, hyF⟩, ?_⟩
    rw [eF.apply_symm_apply]; exact hxy
  -- Factor α through H_c^k(V), which is Subsingleton!
  let V' : Set ↥U := (Subtype.val : ↥U → Euc n) ⁻¹' V
  have hV'_open : IsOpen V' := hV_open.preimage continuous_subtype_val
  have hcompl_sub : ((OnePoint.some : ↥U → OnePoint ↥U) '' V')ᶜ ⊆ W := by
    intro z hz
    cases z with
    | infty => exact hinfW
    | coe u =>
      by_contra huW
      have huK : u.1 ∈ K := ⟨u, huW, rfl⟩
      have huV : u ∈ V' := hK_sub_V huK
      exact hz ⟨u, huV, rfl⟩
  have hV_vanish : Subsingleton (AS_CompactCohom ↥V k) :=
    AS_compactCohom_finUnion_openBox_vanish r _ _ k hk
  let eV : ↥V ≃ₜ ↥V' :=
    { toFun := fun v => ⟨⟨v.1, hV_sub_U v.2⟩, v.2⟩
      invFun := fun v => ⟨v.1.1, v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
  have hV'_vanish : Subsingleton (AS_CompactCohom ↥V' k) :=
    (AS_CompactCohom_homeomorph eV k).toEquiv.subsingleton
  have hRel_vanish : Subsingleton (AS_RelCohom (OnePoint ↥U) ((OnePoint.some : ↥U → OnePoint ↥U) '' V')ᶜ k) :=
    (LinearEquiv.ofBijective _ (AS_compactCohom_excision_bijective hV'_open k)).symm.toEquiv.subsingleton
  have hfac :
      AS_RelMap (A := {OnePoint.infty}) (B := W) (id : OnePoint ↥U → OnePoint ↥U) continuous_id
        (by simpa using Set.singleton_subset_iff.mpr hinfW) k α_W =
      AS_RelMap (A := {OnePoint.infty}) (B := ((OnePoint.some : ↥U → OnePoint ↥U) '' V')ᶜ)
        (id : OnePoint ↥U → OnePoint ↥U) continuous_id (by simp) k
        (AS_RelMap (A := ((OnePoint.some : ↥U → OnePoint ↥U) '' V')ᶜ) (B := W)
          (id : OnePoint ↥U → OnePoint ↥U) continuous_id (by simpa using hcompl_sub) k α_W) := by
    induction α_W using Submodule.Quotient.induction_on with | H u =>
    rcases u with ⟨⟨c, hc'⟩, hc⟩; induction c using Submodule.Quotient.induction_on with | H φ => rfl
  rw [← hαW, hfac]
  rw [Subsingleton.elim (AS_RelMap (A := ((OnePoint.some : ↥U → OnePoint ↥U) '' V')ᶜ) (B := W) (id : OnePoint ↥U → OnePoint ↥U) continuous_id (by simpa using hcompl_sub) k α_W) 0, map_zero]

/-- On an `n`-manifold `M`, any open subset `U ⊆ M` has vanishing `H_c^k(U)` for `k > n`. -/
lemma AS_compactCohom_open_manifold_vanish
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {n : ℕ} [ChartedSpace (Euc n) M]
    {U : Set M} (hU : IsOpen U) (k : ℕ) (hk : n < k) :
    Subsingleton (AS_CompactCohom ↥U k) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc n) M
  have hU_lc : LocallyCompactSpace ↥U := hU.locallyCompactSpace
  -- Step 1: Any finite union of open coordinate balls in M has vanishing H_c^k for k > n
  have hfin : ∀ (r : ℕ) (B : Fin r → Set M) (_ : ∀ i, IsOpen (B i))
      (_ : ∀ i, Nonempty (↥(B i) ≃ₜ ↥(Metric.ball (0 : Euc n) 1))) (m : ℕ), n < m →
      Subsingleton (AS_CompactCohom ↥(⋃ i : Fin r, B i) m) := by
    intro r
    induction r with
    | zero =>
      intro B _ _ m _
      rw [show (⋃ i : Fin 0, B i) = ∅ by simp]
      exact AS_compactCohom_empty_subsingleton m
    | succ r ih =>
      intro B hB_open hB_homeo m hm
      let V₁ : Set M := ⋃ i : Fin r, B i.castSucc
      let V₂ : Set M := B (Fin.last r)
      have hV₁_open : IsOpen V₁ := isOpen_iUnion (fun i => hB_open i.castSucc)
      have hV₂_open : IsOpen V₂ := hB_open (Fin.last r)
      have hunion : (⋃ i : Fin (r + 1), B i) = V₁ ∪ V₂ := by
        ext x; simp only [Set.mem_iUnion, Set.mem_union, V₁, V₂]
        constructor
        · rintro ⟨i, hi⟩; refine Fin.lastCases (motive := fun i => x ∈ B i → _) (fun h => Or.inr h) (fun j h => Or.inl ⟨j, h⟩) i hi
        · rintro (⟨j, hj⟩ | h); exact ⟨j.castSucc, hj⟩; exact ⟨Fin.last r, h⟩
      -- V₁ ∩ V₂ is an open subset of V₂ ≃ₜ ball 0 1 ⊆ Euc n, so H_c^{m+1}(V₁ ∩ V₂) = 0!
      obtain ⟨e₂⟩ := hB_homeo (Fin.last r)
      let O_euc : Set (Euc n) := (Subtype.val : ↥(Metric.ball (0 : Euc n) 1) → Euc n) ''
        (e₂ '' ((Subtype.val : ↥V₂ → M) ⁻¹' V₁))
      have hO_open : IsOpen O_euc :=
        Metric.isOpen_ball.isOpenMap_subtype_val _
          (e₂.isOpenMap _ (hV₁_open.preimage continuous_subtype_val))
      let eInter : ↥(V₁ ∩ V₂) ≃ₜ ↥O_euc :=
        { toFun := fun x => ⟨(e₂ ⟨x.1, x.2.2⟩).1, ⟨e₂ ⟨x.1, x.2.2⟩, ⟨⟨x.1, x.2.2⟩, x.2.1, rfl⟩, rfl⟩⟩
          invFun := fun y => ⟨(e₂.symm ⟨y.1, by rcases y.2 with ⟨z, _, hEq⟩; rw [← hEq]; exact z.2⟩).1, by
            rcases y.2 with ⟨z, ⟨v, hv₁, rfl⟩, hEq⟩
            have hyb : y.1 ∈ Metric.ball (0 : Euc n) 1 := by rw [← hEq]; exact (e₂ v).2
            have h1 : (⟨y.1, hyb⟩ : ↥(Metric.ball (0 : Euc n) 1)) = e₂ v := Subtype.ext hEq.symm
            have h2 : e₂.symm ⟨y.1, hyb⟩ = v := by rw [h1, e₂.symm_apply_apply]
            exact ⟨h2 ▸ hv₁, (e₂.symm _).2⟩⟩
          left_inv := fun x => by
            apply Subtype.ext
            change (e₂.symm (e₂ ⟨x.1, x.2.2⟩)).1 = x.1
            rw [e₂.symm_apply_apply]
          right_inv := fun y => by
            apply Subtype.ext
            change (e₂ (e₂.symm _)).1 = y.1
            rw [e₂.apply_symm_apply]
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      have hInter_vanish : Subsingleton (AS_CompactCohom ↥(V₁ ∩ V₂) (m + 1)) := by
        have := AS_compactCohom_open_euc_vanish hO_open (m + 1) (by omega)
        exact (AS_CompactCohom_homeomorph eInter (m + 1)).symm.toEquiv.subsingleton
      have hV₁_vanish : Subsingleton (AS_CompactCohom ↥V₁ m) :=
        ih (fun i => B i.castSucc) (fun i => hB_open i.castSucc) (fun i => hB_homeo i.castSucc) m hm
      have hV₂_vanish : Subsingleton (AS_CompactCohom ↥V₂ m) := by
        have := AS_compactCohom_openBall_subsingleton n m (ne_of_gt hm)
        exact (AS_CompactCohom_homeomorph e₂ m).symm.toEquiv.subsingleton
      rw [hunion, subsingleton_iff]
      intro x y
      suffices h0 : ∀ w : AS_CompactCohom ↥(V₁ ∪ V₂) m, w = 0 by rw [h0 x, h0 y]
      intro w
      obtain ⟨u, v, huv⟩ := AS_compactCohom_mv_surj hV₁_open hV₂_open m hInter_vanish w
      rw [← huv, Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, map_zero, add_zero]
  -- Step 2: Arbitrary open U ⊆ M via singleton tautness at ∞ + finite cover by coordinate balls
  rw [subsingleton_iff]
  intro a b
  suffices h0 : ∀ α : AS_CompactCohom ↥U k, α = 0 by rw [h0 a, h0 b]
  intro α
  obtain ⟨W, hW_open, hinfW, α_W, hαW⟩ := AS_compactCohom_exists_nbhd_lift k α
  rw [OnePoint.isOpen_iff_of_mem hinfW] at hW_open
  let K : Set M := Subtype.val '' ((OnePoint.some : ↥U → OnePoint ↥U) ⁻¹' W)ᶜ
  have hK_comp : IsCompact K := hW_open.2.image continuous_subtype_val
  have hK_sub : K ⊆ U := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hball_ex : ∀ x ∈ K, ∃ (O : Set M), IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧
      Nonempty (↥O ≃ₜ ↥(Metric.ball (0 : Euc n) 1)) := by
    intro x hx
    obtain ⟨B, e, _, hBU, he0, hO_open⟩ := exists_closedBall_in_open (m := n) hU (hK_sub hx)
    let O : Set M := (Subtype.val : ↥B → M) '' (e '' (SphereInBall n)ᶜ)
    have hxO : x ∈ O := ⟨e ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
      ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, by simp [SphereInBall], rfl⟩, he0⟩
    have hOU : O ⊆ U := by rintro _ ⟨b, _, rfl⟩; exact hBU b.2
    let eO : ↥O ≃ₜ ↥(Metric.ball (0 : Euc n) 1) :=
      { toFun := fun z => ⟨(e.symm ⟨z.1, by rcases z.2 with ⟨b, _, hEq⟩; rw [← hEq]; exact b.2⟩).1, by
          rcases z.2 with ⟨b, ⟨y, hy, rfl⟩, hEq⟩
          have hzB : z.1 ∈ B := by rw [← hEq]; exact (e y).2
          have hb : (⟨z.1, hzB⟩ : ↥B) = e y := Subtype.ext hEq.symm
          rw [hb, e.symm_apply_apply, mem_ball_zero_iff]
          exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2)
            (fun h => hy (mem_sphere_zero_iff_norm.mpr h))⟩
        invFun := fun y => ⟨(e ⟨y.1, Metric.ball_subset_closedBall y.2⟩).1,
          ⟨e ⟨y.1, Metric.ball_subset_closedBall y.2⟩,
            ⟨⟨y.1, Metric.ball_subset_closedBall y.2⟩,
              fun h => ne_of_lt (mem_ball_zero_iff.mp y.2) (mem_sphere_zero_iff_norm.mp h), rfl⟩,
            rfl⟩⟩
        left_inv := fun z => by
          apply Subtype.ext
          change (e (e.symm _)).1 = z.1
          rw [e.apply_symm_apply]
        right_inv := fun y => by
          apply Subtype.ext
          change (e.symm (e ⟨y.1, Metric.ball_subset_closedBall y.2⟩)).1 = y.1
          rw [e.symm_apply_apply]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ⟨O, hO_open, hxO, hOU, ⟨eO⟩⟩
  choose O_of hO_open hxO hOU hO_homeo using hball_ex
  obtain ⟨F, hF⟩ := hK_comp.elim_finite_subcover
    (fun x : ↥K => O_of x.1 x.2) (fun x => hO_open x.1 x.2)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxO x hx⟩)
  let r := F.card
  let eF : Fin r ≃ ↥F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let V : Set M := ⋃ i : Fin r, O_of (eF i).1.1 (eF i).1.2
  have hV_open : IsOpen V := isOpen_iUnion (fun i => hO_open _ _)
  have hV_sub_U : V ⊆ U := by
    rintro x hx; rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩; exact hOU _ _ hi
  have hK_sub_V : K ⊆ V := by
    intro x hx
    obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hF hx)
    refine Set.mem_iUnion.mpr ⟨eF.symm ⟨y, hyF⟩, ?_⟩
    rw [eF.apply_symm_apply]; exact hxy
  let V' : Set ↥U := (Subtype.val : ↥U → M) ⁻¹' V
  have hV'_open : IsOpen V' := hV_open.preimage continuous_subtype_val
  have hcompl_sub : ((OnePoint.some : ↥U → OnePoint ↥U) '' V')ᶜ ⊆ W := by
    intro z hz
    cases z with
    | infty => exact hinfW
    | coe u =>
      by_contra huW
      exact hz ⟨u, hK_sub_V ⟨u, huW, rfl⟩, rfl⟩
  have hV_vanish : Subsingleton (AS_CompactCohom ↥V k) :=
    hfin r (fun i => O_of (eF i).1.1 (eF i).1.2) (fun i => hO_open _ _) (fun i => hO_homeo _ _) k hk
  let eV : ↥V ≃ₜ ↥V' :=
    { toFun := fun v => ⟨⟨v.1, hV_sub_U v.2⟩, v.2⟩
      invFun := fun v => ⟨v.1.1, v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
  have hV'_vanish : Subsingleton (AS_CompactCohom ↥V' k) :=
    (AS_CompactCohom_homeomorph eV k).toEquiv.subsingleton
  have hRel_vanish : Subsingleton (AS_RelCohom (OnePoint ↥U) ((OnePoint.some : ↥U → OnePoint ↥U) '' V')ᶜ k) :=
    (LinearEquiv.ofBijective _ (AS_compactCohom_excision_bijective hV'_open k)).symm.toEquiv.subsingleton
  have hfac :
      AS_RelMap (A := {OnePoint.infty}) (B := W) (id : OnePoint ↥U → OnePoint ↥U) continuous_id
        (by simpa using Set.singleton_subset_iff.mpr hinfW) k α_W =
      AS_RelMap (A := {OnePoint.infty}) (B := ((OnePoint.some : ↥U → OnePoint ↥U) '' V')ᶜ)
        (id : OnePoint ↥U → OnePoint ↥U) continuous_id (by simp) k
        (AS_RelMap (A := ((OnePoint.some : ↥U → OnePoint ↥U) '' V')ᶜ) (B := W)
          (id : OnePoint ↥U → OnePoint ↥U) continuous_id (by simpa using hcompl_sub) k α_W) := by
    induction α_W using Submodule.Quotient.induction_on with | H u =>
    rcases u with ⟨⟨c, hc'⟩, hc⟩; induction c using Submodule.Quotient.induction_on with | H φ => rfl
  rw [← hαW, hfac]
  rw [Subsingleton.elim (AS_RelMap (A := ((OnePoint.some : ↥U → OnePoint ↥U) '' V')ᶜ) (B := W) (id : OnePoint ↥U → OnePoint ↥U) continuous_id (by simpa using hcompl_sub) k α_W) 0, map_zero]

/-- On an `n`-manifold `M`, any coordinate ball `O ⊆ U` around `x ∈ U` can be constructed inside
any open `U`. -/
lemma exists_openCoordBall_in_open
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {n : ℕ} [ChartedSpace (Euc n) M]
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ (O : Set M), IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧
      Nonempty (↥O ≃ₜ ↥(Metric.ball (0 : Euc n) 1)) := by
  obtain ⟨B, e, _, hBU, he0, hO_open⟩ := exists_closedBall_in_open (m := n) hU hx
  let O : Set M := (Subtype.val : ↥B → M) '' (e '' (SphereInBall n)ᶜ)
  have hxO : x ∈ O := ⟨e ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, by simp [SphereInBall], rfl⟩, he0⟩
  have hOU : O ⊆ U := by rintro _ ⟨b, _, rfl⟩; exact hBU b.2
  let eO : ↥O ≃ₜ ↥(Metric.ball (0 : Euc n) 1) :=
    { toFun := fun z => ⟨(e.symm ⟨z.1, by rcases z.2 with ⟨b, _, hEq⟩; rw [← hEq]; exact b.2⟩).1, by
        rcases z.2 with ⟨b, ⟨y, hy, rfl⟩, hEq⟩
        have hzB : z.1 ∈ B := by rw [← hEq]; exact (e y).2
        have hb : (⟨z.1, hzB⟩ : ↥B) = e y := Subtype.ext hEq.symm
        rw [hb, e.symm_apply_apply, mem_ball_zero_iff]
        exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2)
          (fun h => hy (mem_sphere_zero_iff_norm.mpr h))⟩
      invFun := fun y => ⟨(e ⟨y.1, Metric.ball_subset_closedBall y.2⟩).1,
        ⟨e ⟨y.1, Metric.ball_subset_closedBall y.2⟩,
          ⟨⟨y.1, Metric.ball_subset_closedBall y.2⟩,
            fun h => ne_of_lt (mem_ball_zero_iff.mp y.2) (mem_sphere_zero_iff_norm.mp h), rfl⟩,
          rfl⟩⟩
      left_inv := fun z => by
        apply Subtype.ext
        change (e (e.symm _)).1 = z.1
        rw [e.apply_symm_apply]
      right_inv := fun y => by
        apply Subtype.ext
        change (e.symm (e ⟨y.1, Metric.ball_subset_closedBall y.2⟩)).1 = y.1
        rw [e.symm_apply_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨O, hO_open, hxO, hOU, ⟨eO⟩⟩

/-- On an `n`-manifold `M`, every class in `H_c^n(U)` (for open `U ⊆ M`) is a finite sum of
extensions-by-zero from open coordinate balls `O_i ⊆ U`. -/
lemma AS_compactCohom_top_mem_span_coordBalls
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {n : ℕ} [ChartedSpace (Euc n) M]
    {U : Set M} (hU : IsOpen U) (α : AS_CompactCohom ↥U n) :
    ∃ (r : ℕ) (O : Fin r → Set M) (hO_open : ∀ i, IsOpen (O i))
      (hOU : ∀ i, O i ⊆ U) (_ : ∀ i, Nonempty (↥(O i) ≃ₜ ↥(Metric.ball (0 : Euc n) 1)))
      (α_i : ∀ i, AS_CompactCohom ↥(O i) n),
      α = ∑ i : Fin r, AS_extZero (hO_open i) (hOU i) n (α_i i) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc n) M
  have hU_lc : LocallyCompactSpace ↥U := hU.locallyCompactSpace
  -- Step 1: By induction on r, every class on a union of r coordinate balls decomposes as a sum
  have hfin : ∀ (r : ℕ) (O : Fin r → Set M) (hO_open : ∀ i, IsOpen (O i))
      (_ : ∀ i, Nonempty (↥(O i) ≃ₜ ↥(Metric.ball (0 : Euc n) 1)))
      (β : AS_CompactCohom ↥(⋃ i : Fin r, O i) n),
      ∃ (β_i : ∀ i, AS_CompactCohom ↥(O i) n),
        β = ∑ i : Fin r, AS_extZero (hO_open i) (Set.subset_iUnion O i) n (β_i i) := by
    intro r
    induction r with
    | zero =>
      intro O _ _ β
      refine ⟨fun i => i.elim0, ?_⟩
      have hemp : (⋃ i : Fin 0, O i) = ∅ := by simp
      have : Subsingleton (AS_CompactCohom ↥(⋃ i : Fin 0, O i) n) := by
        rw [hemp]; exact AS_compactCohom_empty_subsingleton n
      exact Subsingleton.elim _ _
    | succ r ih =>
      intro O hO_open hO_homeo β
      let V₁ : Set M := ⋃ i : Fin r, O i.castSucc
      let V₂ : Set M := O (Fin.last r)
      have hV₁_open : IsOpen V₁ := isOpen_iUnion (fun i => hO_open i.castSucc)
      have hV₂_open : IsOpen V₂ := hO_open (Fin.last r)
      have hunion : (⋃ i : Fin (r + 1), O i) = V₁ ∪ V₂ := by
        ext x; simp only [Set.mem_iUnion, Set.mem_union, V₁, V₂]
        constructor
        · rintro ⟨i, hi⟩; refine Fin.lastCases (motive := fun i => x ∈ O i → _) (fun h => Or.inr h) (fun j h => Or.inl ⟨j, h⟩) i hi
        · rintro (⟨j, hj⟩ | h); exact ⟨j.castSucc, hj⟩; exact ⟨Fin.last r, h⟩
      have hInter_vanish : Subsingleton (AS_CompactCohom ↥(V₁ ∩ V₂) (n + 1)) :=
        AS_compactCohom_open_manifold_vanish (hV₁_open.inter hV₂_open) (n + 1) (Nat.lt_succ_self n)
      -- Transport β to V₁ ∪ V₂ via homeomorphism
      let eEq : ↥(⋃ i : Fin (r + 1), O i) ≃ₜ ↥(V₁ ∪ V₂) := Homeomorph.setCongr hunion
      let β' : AS_CompactCohom ↥(V₁ ∪ V₂) n :=
        (AS_CompactCohom_homeomorph eEq n).symm β
      obtain ⟨β₁, β₂, hβ₁₂⟩ := AS_compactCohom_mv_surj hV₁_open hV₂_open n hInter_vanish β'
      obtain ⟨β₁_i, hβ₁⟩ := ih (fun i => O i.castSucc) (fun i => hO_open i.castSucc)
        (fun i => hO_homeo i.castSucc) β₁
      refine ⟨Fin.snoc β₁_i β₂, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      apply (AS_CompactCohom_homeomorph eEq n).symm.injective
      change β' = (AS_CompactCohom_homeomorph eEq n).symm _
      rw [← hβ₁₂, hβ₁, map_sum, map_add, map_sum]
      congr 1
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        have hcomp : AS_extZero hV₁_open (Set.subset_union_left (s := V₁) (t := V₂)) n
            (AS_extZero (hO_open i.castSucc) (Set.subset_iUnion (fun j : Fin r => O j.castSucc) i) n (β₁_i i)) =
            AS_extZero (hO_open i.castSucc) ((Set.subset_iUnion (fun j : Fin r => O j.castSucc) i).trans (Set.subset_union_left (s := V₁) (t := V₂))) n (β₁_i i) := by
          exact LinearMap.congr_fun (AS_extZero_comp (hO_open i.castSucc) hV₁_open _ _ n) (β₁_i i)
        rw [hcomp]
        -- Compare with (AS_CompactCohom_homeomorph eEq n).symm (AS_extZero _ _ n (β₁_i i))
        induction (β₁_i i) using Submodule.Quotient.induction_on with | H u =>
        rcases u with ⟨⟨c, hc'⟩, hc⟩
        induction c using Submodule.Quotient.induction_on with | H φ =>
        change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩ : AS_CompactCohom ↥(V₁ ∪ V₂) n) =
          Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩
        have hfun : ∀ z : OnePoint ↥(V₁ ∪ V₂),
            onePointCollapse ((Set.subset_iUnion (fun j : Fin r => O j.castSucc) i).trans Set.subset_union_left) z =
            onePointCollapse (Set.subset_iUnion O i.castSucc) ((Homeomorph.onePointCongr eEq).symm z) := by
          intro z; cases z with | infty => rfl | coe w => rfl
        have hpf : AS_FuncPullback (onePointCollapse ((Set.subset_iUnion (fun j : Fin r => O j.castSucc) i).trans (Set.subset_union_left (s := V₁) (t := V₂)))) n φ =
            AS_FuncPullback (Homeomorph.onePointCongr eEq).symm n (AS_FuncPullback (onePointCollapse (Set.subset_iUnion O i.castSucc)) n φ) := by
          ext t; simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk]
          congr 1; ext j; exact hfun (t j)
        simp only [hpf]
      · induction β₂ using Submodule.Quotient.induction_on with | H u =>
        rcases u with ⟨⟨c, hc'⟩, hc⟩
        induction c using Submodule.Quotient.induction_on with | H φ =>
        change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩ : AS_CompactCohom ↥(V₁ ∪ V₂) n) =
          Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩
        have hfun : ∀ z : OnePoint ↥(V₁ ∪ V₂),
            onePointCollapse Set.subset_union_right z =
            onePointCollapse (Set.subset_iUnion O (Fin.last r)) ((Homeomorph.onePointCongr eEq).symm z) := by
          intro z; cases z with | infty => rfl | coe w => rfl
        have hpf : AS_FuncPullback (onePointCollapse (Set.subset_union_right (s := V₁) (t := V₂))) n φ =
            AS_FuncPullback (Homeomorph.onePointCongr eEq).symm n (AS_FuncPullback (onePointCollapse (Set.subset_iUnion O (Fin.last r))) n φ) := by
          ext t; simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk]
          congr 1; ext j; exact hfun (t j)
        simp only [hpf]
  -- Step 2: Lift α to a compact subset K ⊆ U, cover K by finitely many coordinate balls
  obtain ⟨W, hW_open, hinfW, α_W, hαW⟩ := AS_compactCohom_exists_nbhd_lift n α
  rw [OnePoint.isOpen_iff_of_mem hinfW] at hW_open
  let K : Set M := Subtype.val '' ((OnePoint.some : ↥U → OnePoint ↥U) ⁻¹' W)ᶜ
  have hK_comp : IsCompact K := hW_open.2.image continuous_subtype_val
  have hK_sub : K ⊆ U := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hball_ex : ∀ x ∈ K, ∃ (O : Set M), IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧
      Nonempty (↥O ≃ₜ ↥(Metric.ball (0 : Euc n) 1)) :=
    fun x hx => exists_openCoordBall_in_open hU (hK_sub hx)
  choose O_of hO_open hxO hOU hO_homeo using hball_ex
  obtain ⟨F, hF⟩ := hK_comp.elim_finite_subcover
    (fun x : ↥K => O_of x.1 x.2) (fun x => hO_open x.1 x.2)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxO x hx⟩)
  let r := F.card
  let eF : Fin r ≃ ↥F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let O_fin : Fin r → Set M := fun i => O_of (eF i).1.1 (eF i).1.2
  let V : Set M := ⋃ i : Fin r, O_fin i
  have hV_open : IsOpen V := isOpen_iUnion (fun i => hO_open _ _)
  have hV_sub_U : V ⊆ U := by
    rintro x hx; rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩; exact hOU _ _ hi
  have hK_sub_V : K ⊆ V := by
    intro x hx
    obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hF hx)
    refine Set.mem_iUnion.mpr ⟨eF.symm ⟨y, hyF⟩, ?_⟩
    dsimp only [O_fin]; rw [eF.apply_symm_apply]; exact hxy
  -- Lift α to β ∈ H_c^n(V) via excision on V' ⊆ U
  let V' : Set ↥U := (Subtype.val : ↥U → M) ⁻¹' V
  have hV'_open : IsOpen V' := hV_open.preimage continuous_subtype_val
  have hcompl_sub : ((OnePoint.some : ↥U → OnePoint ↥U) '' V')ᶜ ⊆ W := by
    intro z hz
    cases z with
    | infty => exact hinfW
    | coe u =>
      by_contra huW
      exact hz ⟨u, hK_sub_V ⟨u, huW, rfl⟩, rfl⟩
  let α_V'rel : AS_RelCohom (OnePoint ↥U) ((OnePoint.some : ↥U → OnePoint ↥U) '' V')ᶜ n :=
    AS_RelMap (A := ((OnePoint.some : ↥U → OnePoint ↥U) '' V')ᶜ) (B := W)
      (id : OnePoint ↥U → OnePoint ↥U) continuous_id (by simpa using hcompl_sub) n α_W
  obtain ⟨β', hβ'⟩ := (AS_compactCohom_excision_bijective hV'_open n).2 α_V'rel
  let eV : ↥V ≃ₜ ↥V' :=
    { toFun := fun v => ⟨⟨v.1, hV_sub_U v.2⟩, v.2⟩
      invFun := fun v => ⟨v.1.1, v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
  let β : AS_CompactCohom ↥V n := AS_CompactCohom_homeomorph eV n β'
  have hβ_eq : AS_extZero hV_open hV_sub_U n β = α := by
    rw [← hαW]
    have hfac :
        AS_RelMap (A := {OnePoint.infty}) (B := W) (id : OnePoint ↥U → OnePoint ↥U) continuous_id
          (by simpa using Set.singleton_subset_iff.mpr hinfW) n α_W =
        AS_RelMap (A := {OnePoint.infty}) (B := ((OnePoint.some : ↥U → OnePoint ↥U) '' V')ᶜ)
          (id : OnePoint ↥U → OnePoint ↥U) continuous_id (by simp) n α_V'rel := by
      induction α_W using Submodule.Quotient.induction_on with | H u =>
      rcases u with ⟨⟨c, hc'⟩, hc⟩; induction c using Submodule.Quotient.induction_on with | H φ => rfl
    rw [hfac, ← hβ']
    induction β' using Submodule.Quotient.induction_on with | H u =>
    rcases u with ⟨⟨c, hc'⟩, hc⟩; induction c using Submodule.Quotient.induction_on with | H φ =>
    change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩ : AS_CompactCohom ↥U n) =
      Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩
    have hfun : ∀ z : OnePoint ↥U,
        Homeomorph.onePointCongr eV (onePointCollapse hV_sub_U z) = onePointCollapseFull V' z := by
      intro z; cases z with
      | infty => rfl
      | coe u =>
        simp only [onePointCollapse, onePointCollapseFull, Homeomorph.onePointCongr, eV, V', Set.mem_preimage]
        by_cases hu : u.1 ∈ V <;> simp [hu]
    have hpf : AS_FuncPullback (onePointCollapse hV_sub_U) n
        (AS_FuncPullback (Homeomorph.onePointCongr eV) n φ) =
        AS_FuncPullback (onePointCollapseFull V') n φ := by
      ext t; simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; ext j; exact hfun (t j)
    simp only [hpf]; rfl
  obtain ⟨β_i, hβ_sum⟩ := hfin r O_fin (fun i => hO_open _ _) (fun i => hO_homeo _ _) β
  refine ⟨r, O_fin, fun i => hO_open _ _, fun i => hOU _ _, fun i => hO_homeo _ _, β_i, ?_⟩
  rw [← hβ_eq, hβ_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact LinearMap.congr_fun (AS_extZero_comp (hO_open _ _) hV_open _ hV_sub_U n) (β_i i)

/-- **Surjectivity of `AS_extZero` from any coordinate ball onto a connected `n`-manifold**:
for any nonempty coordinate ball `B₀ ⊆ M` in a connected `n`-manifold `M`,
`AS_extZero B₀ univ n : H_c^n(B₀) → H_c^n(univ)` is surjective! -/
lemma AS_extZero_connected_manifold_surjective
    {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    {n : ℕ} [ChartedSpace (Euc n) M]
    {B₀ : Set M} (hB₀_open : IsOpen B₀)
    (eB₀ : ↥B₀ ≃ₜ ↥(Metric.ball (0 : Euc n) 1)) :
    Function.Surjective (AS_extZero hB₀_open (Set.subset_univ B₀) n) := by
  let R₀ : Submodule (ZMod 2) (AS_CompactCohom ↥(Set.univ : Set M) n) :=
    LinearMap.range (AS_extZero hB₀_open (Set.subset_univ B₀) n)
  -- Helper: two overlapping coordinate balls have the same image in H_c^n(univ)
  have hoverlap : ∀ {B₁ B₂ : Set M} (hB₁ : IsOpen B₁) (hB₂ : IsOpen B₂)
      (_ : ↥B₁ ≃ₜ ↥(Metric.ball (0 : Euc n) 1)) (_ : ↥B₂ ≃ₜ ↥(Metric.ball (0 : Euc n) 1)),
      (B₁ ∩ B₂).Nonempty →
      LinearMap.range (AS_extZero hB₁ (Set.subset_univ B₁) n) =
      LinearMap.range (AS_extZero hB₂ (Set.subset_univ B₂) n) := by
    intro B₁ B₂ hB₁ hB₂ e₁ e₂ ⟨p, hp₁, hp₂⟩
    obtain ⟨B₃, hB₃, _, hB₃_sub, ⟨e₃⟩⟩ := exists_openCoordBall_in_open (n := n) (hB₁.inter hB₂) ⟨hp₁, hp₂⟩
    have hbij₁ := AS_extZero_coordBall_bijective hB₃ hB₁ (hB₃_sub.trans Set.inter_subset_left) e₃ e₁
    have hbij₂ := AS_extZero_coordBall_bijective hB₃ hB₂ (hB₃_sub.trans Set.inter_subset_right) e₃ e₂
    have h1 : LinearMap.range (AS_extZero hB₁ (Set.subset_univ B₁) n) =
        LinearMap.range (AS_extZero hB₃ (Set.subset_univ B₃) n) := by
      rw [← AS_extZero_comp hB₃ hB₁ (hB₃_sub.trans Set.inter_subset_left) (Set.subset_univ B₁) n]
      exact (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hbij₁.2)).symm
    have h2 : LinearMap.range (AS_extZero hB₂ (Set.subset_univ B₂) n) =
        LinearMap.range (AS_extZero hB₃ (Set.subset_univ B₃) n) := by
      rw [← AS_extZero_comp hB₃ hB₂ (hB₃_sub.trans Set.inter_subset_right) (Set.subset_univ B₂) n]
      exact (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hbij₂.2)).symm
    rw [h1, h2]
  -- Define S = {x ∈ M | ∃ coordinate ball B ∋ x with range(extZero B univ) = R₀}
  let S : Set M := {x | ∃ (B : Set M) (hB : IsOpen B) (_ : ↥B ≃ₜ ↥(Metric.ball (0 : Euc n) 1)),
    x ∈ B ∧ LinearMap.range (AS_extZero hB (Set.subset_univ B) n) = R₀}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨B, hB, eB, hxB, hEq⟩
    exact ⟨B, fun y hy => ⟨B, hB, eB, hy, hEq⟩, hB, hxB⟩
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hxS
    obtain ⟨B, hB, hxB, _, ⟨eB⟩⟩ := exists_openCoordBall_in_open (n := n) isOpen_univ (Set.mem_univ x)
    refine ⟨B, ?_, hB, hxB⟩
    intro y hyB ⟨B', hB', eB', hyB', hEq'⟩
    have hEq := hoverlap hB hB' eB eB' ⟨y, hyB, hyB'⟩
    exact hxS ⟨B, hB, eB, hxB, hEq.trans hEq'⟩
  have hS_ne : S.Nonempty := by
    let x₀ : ↥B₀ := eB₀.symm ⟨0, Metric.mem_ball_self zero_lt_one⟩
    exact ⟨x₀.1, B₀, hB₀_open, eB₀, x₀.2, rfl⟩
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  -- Therefore EVERY coordinate ball B has range(extZero B univ) = R₀
  have hall_balls : ∀ (B : Set M) (hB : IsOpen B) (_ : ↥B ≃ₜ ↥(Metric.ball (0 : Euc n) 1)),
      LinearMap.range (AS_extZero hB (Set.subset_univ B) n) = R₀ := by
    intro B hB eB
    let x : ↥B := eB.symm ⟨0, Metric.mem_ball_self zero_lt_one⟩
    have hxS : x.1 ∈ S := by rw [hS_univ]; trivial
    rcases hxS with ⟨B', hB', eB', hxB', hEq'⟩
    exact (hoverlap hB hB' eB eB' ⟨x.1, x.2, hxB'⟩).trans hEq'
  -- Now take any α ∈ H_c^n(univ): decompose as a finite sum over coordinate balls
  intro α
  obtain ⟨r, O, hO_open, _, hO_homeo, α_i, hα⟩ :=
    AS_compactCohom_top_mem_span_coordBalls isOpen_univ α
  have hmem : α ∈ R₀ := by
    rw [hα]
    refine Submodule.sum_mem R₀ (fun i _ => ?_)
    obtain ⟨eO⟩ := hO_homeo i
    rw [← hall_balls (O i) (hO_open i) eO]
    exact ⟨α_i i, rfl⟩
  exact hmem

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma AS_extZero_setCongr {X : Type*} [TopologicalSpace X] [T2Space X]
    {U V W : Set X} (hU : IsOpen U) (hUV : U ⊆ V) (hUW : U ⊆ W) (hVW : V = W) (k : ℕ)
    (α : AS_CompactCohom ↥U k) :
    (AS_CompactCohom_homeomorph (Homeomorph.setCongr hVW) k).symm (AS_extZero hU hUV k α) =
    AS_extZero hU hUW k α := by
  induction α using Submodule.Quotient.induction_on with | H u =>
  rcases u with ⟨⟨c, hc'⟩, hc⟩; induction c using Submodule.Quotient.induction_on with | H φ =>
  change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩ : AS_CompactCohom ↥W k) =
    Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩
  have hfun : ∀ z : OnePoint ↥W,
      onePointCollapse hUV ((Homeomorph.onePointCongr (Homeomorph.setCongr hVW)).symm z) =
      onePointCollapse hUW z := by
    intro z; cases z with | infty => rfl | coe w => rfl
  have hpf : AS_FuncPullback (Homeomorph.onePointCongr (Homeomorph.setCongr hVW)).symm k
      (AS_FuncPullback (onePointCollapse hUV) k φ) =
      AS_FuncPullback (onePointCollapse hUW) k φ := by
    ext t; simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1; ext j; exact hfun (t j)
  simp only [hpf]

lemma AS_extZero_coordBall_gen {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    {O' O : Set X} (hO' : IsOpen O') (hO : IsOpen O) (hsub : O' ⊆ O)
    (eO' : ↥O' ≃ₜ ↥(Metric.ball (0 : Euc n) 1)) (eO : ↥O ≃ₜ ↥(Metric.ball (0 : Euc n) 1)) :
    AS_extZero hO' hsub n
      ((AS_CompactCohom_homeomorph eO'.symm n).symm ((AS_compactCohom_openBall_equiv n).symm 1)) =
    (AS_CompactCohom_homeomorph eO.symm n).symm ((AS_compactCohom_openBall_equiv n).symm 1) := by
  have hbij := AS_extZero_coordBall_bijective hO' hO hsub eO' eO
  let gO' := (AS_CompactCohom_homeomorph eO'.symm n).symm ((AS_compactCohom_openBall_equiv n).symm 1)
  let eZ2 := (AS_CompactCohom_homeomorph eO.symm n).trans (AS_compactCohom_openBall_equiv n)
  have hne : AS_extZero hO' hsub n gO' ≠ 0 := by
    intro h0
    have hg0 : gO' = 0 := hbij.1 (by rw [h0, map_zero])
    have : (1 : ZMod 2) = 0 := by
      have := congrArg (AS_compactCohom_openBall_equiv n)
        (congrArg (AS_CompactCohom_homeomorph eO'.symm n) hg0)
      simp [gO'] at this
    exact one_ne_zero this
  have hval : eZ2 (AS_extZero hO' hsub n gO') = 1 := by
    rcases zmod2_eq_zero_or_one (eZ2 (AS_extZero hO' hsub n gO')) with h | h
    · exact absurd (eZ2.injective (by rw [h, map_zero])) hne
    · exact h
  have := congrArg eZ2.symm hval
  simpa [eZ2] using this

/-- **The unique `ZMod 2`-trace functional** on any finite union of coordinate balls in an `n`-manifold:
there exists `τ : H_c^n(V) →ₗ[ZMod 2] ZMod 2` sending the unique generator of every nonempty
coordinate ball `B ⊆ V` to `1`. -/
lemma exists_zmod2_trace_finUnion_coordBalls
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {n : ℕ} [ChartedSpace (Euc n) M] :
    ∀ (r : ℕ) (B : Fin r → Set M) (_ : ∀ i, IsOpen (B i))
      (_ : ∀ i, Nonempty (↥(B i) ≃ₜ ↥(Metric.ball (0 : Euc n) 1))),
      ∃ τ : AS_CompactCohom ↥(⋃ i : Fin r, B i) n →ₗ[ZMod 2] ZMod 2,
        ∀ (O : Set M) (hO : IsOpen O) (hOV : O ⊆ ⋃ i : Fin r, B i)
          (eO : ↥O ≃ₜ ↥(Metric.ball (0 : Euc n) 1)),
          τ (AS_extZero hO hOV n ((AS_CompactCohom_homeomorph eO.symm n).symm
            ((AS_compactCohom_openBall_equiv n).symm 1))) = 1
  | 0, B, _, _ => by
    refine ⟨0, fun O _ hOV eO => ?_⟩
    exfalso
    have hmem := hOV (eO.symm ⟨0, Metric.mem_ball_self zero_lt_one⟩).2
    simp at hmem
  | r + 1, B, hB_open, hB_homeo => by
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc n) M
    let V₁ : Set M := ⋃ i : Fin r, B i.castSucc
    let V₂ : Set M := B (Fin.last r)
    have hV₁_open : IsOpen V₁ := isOpen_iUnion (fun i => hB_open i.castSucc)
    have hV₂_open : IsOpen V₂ := hB_open (Fin.last r)
    have hunion : (⋃ i : Fin (r + 1), B i) = V₁ ∪ V₂ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union, V₁, V₂]
      constructor
      · rintro ⟨i, hi⟩; refine Fin.lastCases (motive := fun i => x ∈ B i → _) (fun h => Or.inr h) (fun j h => Or.inl ⟨j, h⟩) i hi
      · rintro (⟨j, hj⟩ | h); exact ⟨j.castSucc, hj⟩; exact ⟨Fin.last r, h⟩
    -- IH on V₁
    obtain ⟨τ₁, hτ₁⟩ := exists_zmod2_trace_finUnion_coordBalls r
      (fun i => B i.castSucc) (fun i => hB_open i.castSucc) (fun i => hB_homeo i.castSucc)
    -- Base trace τ₂ on V₂ ≃ₜ ball 0 1
    obtain ⟨e₂⟩ := hB_homeo (Fin.last r)
    let τ₂ : AS_CompactCohom ↥V₂ n →ₗ[ZMod 2] ZMod 2 :=
      (AS_compactCohom_openBall_equiv n).toLinearMap.comp
        (AS_CompactCohom_homeomorph e₂.symm n).toLinearMap
    have hτ₂ : ∀ (O : Set M) (hO : IsOpen O) (hOV₂ : O ⊆ V₂)
        (eO : ↥O ≃ₜ ↥(Metric.ball (0 : Euc n) 1)),
        τ₂ (AS_extZero hO hOV₂ n ((AS_CompactCohom_homeomorph eO.symm n).symm
          ((AS_compactCohom_openBall_equiv n).symm 1))) = 1 := by
      intro O hO hOV₂ eO
      have hbij := AS_extZero_coordBall_bijective hO hV₂_open hOV₂ eO e₂
      have hne : AS_extZero hO hOV₂ n ((AS_CompactCohom_homeomorph eO.symm n).symm
          ((AS_compactCohom_openBall_equiv n).symm 1)) ≠ 0 := by
        intro h0
        have h1 : (AS_CompactCohom_homeomorph eO.symm n).symm
            ((AS_compactCohom_openBall_equiv n).symm 1) = 0 :=
          hbij.1 (by rw [h0, map_zero])
        have h2 : (1 : ZMod 2) = 0 := by
          have := congrArg (AS_compactCohom_openBall_equiv n)
            (congrArg (AS_CompactCohom_homeomorph eO.symm n) h1)
          simp at this
        exact one_ne_zero h2
      have hτne : τ₂ (AS_extZero hO hOV₂ n ((AS_CompactCohom_homeomorph eO.symm n).symm
          ((AS_compactCohom_openBall_equiv n).symm 1))) ≠ 0 := by
        intro h0
        have heq : (AS_compactCohom_openBall_equiv n) ((AS_CompactCohom_homeomorph e₂.symm n)
            (AS_extZero hO hOV₂ n ((AS_CompactCohom_homeomorph eO.symm n).symm
              ((AS_compactCohom_openBall_equiv n).symm 1)))) = 0 := h0
        exact hne ((AS_CompactCohom_homeomorph e₂.symm n).injective
          ((AS_compactCohom_openBall_equiv n).injective (by rw [heq, map_zero, map_zero])))
      generalize hval : τ₂ (AS_extZero hO hOV₂ n ((AS_CompactCohom_homeomorph eO.symm n).symm
          ((AS_compactCohom_openBall_equiv n).symm 1))) = val at hτne ⊢
      fin_cases val
      · exact absurd rfl hτne
      · rfl
    -- Check that τ₁ and τ₂ agree on every class coming from V₁ ∩ V₂
    have hagree : ∀ z : AS_CompactCohom ↥(V₁ ∩ V₂) n,
        τ₁ (AS_extZero (hV₁_open.inter hV₂_open) Set.inter_subset_left n z) +
        τ₂ (AS_extZero (hV₁_open.inter hV₂_open) Set.inter_subset_right n z) = 0 := by
      intro z
      obtain ⟨m, O, hO_open, hO_inter, hO_homeo, z_i, hz⟩ :=
        AS_compactCohom_top_mem_span_coordBalls (hV₁_open.inter hV₂_open) z
      rw [hz, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      obtain ⟨eO⟩ := hO_homeo i
      have hcomp1 := LinearMap.congr_fun
        (AS_extZero_comp (hO_open i) (hV₁_open.inter hV₂_open) (hO_inter i) Set.inter_subset_left n) (z_i i)
      have hcomp2 := LinearMap.congr_fun
        (AS_extZero_comp (hO_open i) (hV₁_open.inter hV₂_open) (hO_inter i) Set.inter_subset_right n) (z_i i)
      simp only [LinearMap.comp_apply] at hcomp1 hcomp2
      rw [hcomp1, hcomp2]
      let eZ2 := (AS_CompactCohom_homeomorph eO.symm n).trans (AS_compactCohom_openBall_equiv n)
      have hzi_eq : z_i i = (AS_CompactCohom_homeomorph eO.symm n).symm
          ((AS_compactCohom_openBall_equiv n).symm (eZ2 (z_i i))) := by
        simp [eZ2]
      rcases zmod2_eq_zero_or_one (eZ2 (z_i i)) with hval | hval
      · rw [hzi_eq, hval, map_zero, map_zero, map_zero, map_zero, map_zero, map_zero, add_zero]
      · rw [hzi_eq, hval, hτ₁ (O i) (hO_open i) _ eO, hτ₂ (O i) (hO_open i) _ eO]
        exact CharTwo.add_self_eq_zero 1
    -- Glue τ₁ and τ₂ onto H_c^n(V₁ ∪ V₂) via Mayer–Vietoris!
    have hInter_vanish : Subsingleton (AS_CompactCohom ↥(V₁ ∩ V₂) (n + 1)) :=
      AS_compactCohom_open_manifold_vanish (hV₁_open.inter hV₂_open) (n + 1) (Nat.lt_succ_self n)
    have hmv_surj : ∀ w : AS_CompactCohom ↥(V₁ ∪ V₂) n,
        ∃ (u : AS_CompactCohom ↥V₁ n) (v : AS_CompactCohom ↥V₂ n),
          AS_extZero hV₁_open Set.subset_union_left n u +
          AS_extZero hV₂_open Set.subset_union_right n v = w :=
      fun w => AS_compactCohom_mv_surj hV₁_open hV₂_open n hInter_vanish w
    have hwd : ∀ (u : AS_CompactCohom ↥V₁ n) (v : AS_CompactCohom ↥V₂ n),
        AS_extZero hV₁_open Set.subset_union_left n u +
        AS_extZero hV₂_open Set.subset_union_right n v = 0 →
        τ₁ u + τ₂ v = 0 := by
      intro u v h0
      obtain ⟨z, hz₁, hz₂⟩ := AS_compactCohom_mv_exact hV₁_open hV₂_open n u v h0
      rw [← hz₁, ← hz₂]
      exact hagree z
    let τ_union : AS_CompactCohom ↥(V₁ ∪ V₂) n →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun w =>
          let u := Classical.choose (hmv_surj w)
          let v := Classical.choose (Classical.choose_spec (hmv_surj w))
          τ₁ u + τ₂ v
        map_add' := fun w₁ w₂ => by
          let u₁ := Classical.choose (hmv_surj w₁)
          let v₁ := Classical.choose (Classical.choose_spec (hmv_surj w₁))
          let u₂ := Classical.choose (hmv_surj w₂)
          let v₂ := Classical.choose (Classical.choose_spec (hmv_surj w₂))
          let u₁₂ := Classical.choose (hmv_surj (w₁ + w₂))
          let v₁₂ := Classical.choose (Classical.choose_spec (hmv_surj (w₁ + w₂)))
          have h1 := Classical.choose_spec (Classical.choose_spec (hmv_surj w₁))
          have h2 := Classical.choose_spec (Classical.choose_spec (hmv_surj w₂))
          have h12 := Classical.choose_spec (Classical.choose_spec (hmv_surj (w₁ + w₂)))
          have hsum0 : AS_extZero hV₁_open Set.subset_union_left n (u₁₂ - (u₁ + u₂)) +
              AS_extZero hV₂_open Set.subset_union_right n (v₁₂ - (v₁ + v₂)) = 0 := by
            rw [map_sub, map_add, map_sub, map_add]
            calc
              (AS_extZero hV₁_open Set.subset_union_left n u₁₂ -
                (AS_extZero hV₁_open Set.subset_union_left n u₁ + AS_extZero hV₁_open Set.subset_union_left n u₂)) +
              (AS_extZero hV₂_open Set.subset_union_right n v₁₂ -
                (AS_extZero hV₂_open Set.subset_union_right n v₁ + AS_extZero hV₂_open Set.subset_union_right n v₂))
                  = (AS_extZero hV₁_open Set.subset_union_left n u₁₂ + AS_extZero hV₂_open Set.subset_union_right n v₁₂) -
                    ((AS_extZero hV₁_open Set.subset_union_left n u₁ + AS_extZero hV₂_open Set.subset_union_right n v₁) +
                     (AS_extZero hV₁_open Set.subset_union_left n u₂ + AS_extZero hV₂_open Set.subset_union_right n v₂)) := by abel
              _ = (w₁ + w₂) - (w₁ + w₂) := by rw [h12, h1, h2]
              _ = 0 := sub_self _
          have hτ0 := hwd _ _ hsum0
          rw [map_sub, map_add, map_sub, map_add] at hτ0
          have : (τ₁ u₁₂ + τ₂ v₁₂) - ((τ₁ u₁ + τ₂ v₁) + (τ₁ u₂ + τ₂ v₂)) = 0 := by
            calc
              (τ₁ u₁₂ + τ₂ v₁₂) - ((τ₁ u₁ + τ₂ v₁) + (τ₁ u₂ + τ₂ v₂))
                  = (τ₁ u₁₂ - (τ₁ u₁ + τ₁ u₂)) + (τ₂ v₁₂ - (τ₂ v₁ + τ₂ v₂)) := by abel
              _ = 0 := hτ0
          exact sub_eq_zero.mp this
        map_smul' := fun c w => by
          let u := Classical.choose (hmv_surj w)
          let v := Classical.choose (Classical.choose_spec (hmv_surj w))
          let uc := Classical.choose (hmv_surj (c • w))
          let vc := Classical.choose (Classical.choose_spec (hmv_surj (c • w)))
          have h1 := Classical.choose_spec (Classical.choose_spec (hmv_surj w))
          have hc := Classical.choose_spec (Classical.choose_spec (hmv_surj (c • w)))
          have hsum0 : AS_extZero hV₁_open Set.subset_union_left n (uc - c • u) +
              AS_extZero hV₂_open Set.subset_union_right n (vc - c • v) = 0 := by
            rw [map_sub, map_smul, map_sub, map_smul]
            calc
              (AS_extZero hV₁_open Set.subset_union_left n uc - c • AS_extZero hV₁_open Set.subset_union_left n u) +
              (AS_extZero hV₂_open Set.subset_union_right n vc - c • AS_extZero hV₂_open Set.subset_union_right n v)
                  = (AS_extZero hV₁_open Set.subset_union_left n uc + AS_extZero hV₂_open Set.subset_union_right n vc) -
                    c • (AS_extZero hV₁_open Set.subset_union_left n u + AS_extZero hV₂_open Set.subset_union_right n v) := by
                      rw [smul_add]; abel
              _ = c • w - c • w := by rw [hc, h1]
              _ = 0 := sub_self _
          have hτ0 := hwd _ _ hsum0
          rw [map_sub, map_smul, map_sub, map_smul] at hτ0
          have : (τ₁ uc + τ₂ vc) - c • (τ₁ u + τ₂ v) = 0 := by
            calc
              (τ₁ uc + τ₂ vc) - c • (τ₁ u + τ₂ v)
                  = (τ₁ uc - c • τ₁ u) + (τ₂ vc - c • τ₂ v) := by rw [smul_add]; abel
              _ = 0 := hτ0
          exact sub_eq_zero.mp this }
    have hτ_union_spec : ∀ (u : AS_CompactCohom ↥V₁ n) (v : AS_CompactCohom ↥V₂ n),
        τ_union (AS_extZero hV₁_open Set.subset_union_left n u +
          AS_extZero hV₂_open Set.subset_union_right n v) = τ₁ u + τ₂ v := by
      intro u v
      let w := AS_extZero hV₁_open Set.subset_union_left n u +
        AS_extZero hV₂_open Set.subset_union_right n v
      let u' := Classical.choose (hmv_surj w)
      let v' := Classical.choose (Classical.choose_spec (hmv_surj w))
      have hw' := Classical.choose_spec (Classical.choose_spec (hmv_surj w))
      have h0 : AS_extZero hV₁_open Set.subset_union_left n (u' - u) +
          AS_extZero hV₂_open Set.subset_union_right n (v' - v) = 0 := by
        rw [map_sub, map_sub]
        calc
          (AS_extZero hV₁_open Set.subset_union_left n u' - AS_extZero hV₁_open Set.subset_union_left n u) +
          (AS_extZero hV₂_open Set.subset_union_right n v' - AS_extZero hV₂_open Set.subset_union_right n v)
              = (AS_extZero hV₁_open Set.subset_union_left n u' + AS_extZero hV₂_open Set.subset_union_right n v') - w := by
                simp only [w]; abel
          _ = 0 := by rw [hw', sub_self]
      have hτ0 := hwd _ _ h0
      rw [map_sub, map_sub] at hτ0
      have : (τ₁ u' + τ₂ v') - (τ₁ u + τ₂ v) = 0 := by
        calc (τ₁ u' + τ₂ v') - (τ₁ u + τ₂ v) = (τ₁ u' - τ₁ u) + (τ₂ v' - τ₂ v) := by abel
        _ = 0 := hτ0
      exact sub_eq_zero.mp this
    -- Transport τ_union along eEq : (⋃ i, B i) ≃ₜ V₁ ∪ V₂
    let eEq : ↥(⋃ i : Fin (r + 1), B i) ≃ₜ ↥(V₁ ∪ V₂) := Homeomorph.setCongr hunion
    let τ : AS_CompactCohom ↥(⋃ i : Fin (r + 1), B i) n →ₗ[ZMod 2] ZMod 2 :=
      τ_union.comp (AS_CompactCohom_homeomorph eEq n).symm.toLinearMap
    refine ⟨τ, fun O hO hOV eO => ?_⟩
    -- Pick a point x ∈ O; either x ∈ V₁ or x ∈ V₂; shrink to a small ball O' ⊆ O ∩ V_j!
    let x₀ : ↥O := eO.symm ⟨0, Metric.mem_ball_self zero_lt_one⟩
    have hx₀ : x₀.1 ∈ V₁ ∪ V₂ := hunion ▸ hOV x₀.2
    rcases hx₀ with hx₁ | hx₂
    · obtain ⟨O', hO', _, hO'_sub, ⟨eO'⟩⟩ := exists_openCoordBall_in_open (n := n) (hO.inter hV₁_open) ⟨x₀.2, hx₁⟩
      have hgen_eq := AS_extZero_coordBall_gen hO' hO (hO'_sub.trans Set.inter_subset_left) eO' eO
      rw [← hgen_eq]
      have hcomp := LinearMap.congr_fun
        (AS_extZero_comp hO' hO (hO'_sub.trans Set.inter_subset_left) hOV n)
        ((AS_CompactCohom_homeomorph eO'.symm n).symm ((AS_compactCohom_openBall_equiv n).symm 1))
      simp only [LinearMap.comp_apply] at hcomp
      rw [hcomp]
      -- Transport through eEq to V₁ ⊆ V₁ ∪ V₂
      have htr : (AS_CompactCohom_homeomorph eEq n).symm
          (AS_extZero hO' ((hO'_sub.trans Set.inter_subset_left).trans hOV) n
            ((AS_CompactCohom_homeomorph eO'.symm n).symm ((AS_compactCohom_openBall_equiv n).symm 1))) =
          AS_extZero hV₁_open Set.subset_union_left n
            (AS_extZero hO' (hO'_sub.trans Set.inter_subset_right) n
              ((AS_CompactCohom_homeomorph eO'.symm n).symm ((AS_compactCohom_openBall_equiv n).symm 1))) +
          AS_extZero hV₂_open Set.subset_union_right n 0 := by
        rw [map_zero, add_zero]
        have hc := LinearMap.congr_fun
          (AS_extZero_comp hO' hV₁_open (hO'_sub.trans Set.inter_subset_right) (Set.subset_union_left (s := V₁) (t := V₂)) n)
          ((AS_CompactCohom_homeomorph eO'.symm n).symm ((AS_compactCohom_openBall_equiv n).symm 1))
        simp only [LinearMap.comp_apply] at hc
        rw [hc]
        exact AS_extZero_setCongr hO' _ _ hunion n _
      change τ_union ((AS_CompactCohom_homeomorph eEq n).symm _) = 1
      rw [htr, hτ_union_spec, map_zero, add_zero]
      exact hτ₁ O' hO' (hO'_sub.trans Set.inter_subset_right) eO'
    · obtain ⟨O', hO', _, hO'_sub, ⟨eO'⟩⟩ := exists_openCoordBall_in_open (n := n) (hO.inter hV₂_open) ⟨x₀.2, hx₂⟩
      have hgen_eq := AS_extZero_coordBall_gen hO' hO (hO'_sub.trans Set.inter_subset_left) eO' eO
      rw [← hgen_eq]
      have hcomp := LinearMap.congr_fun
        (AS_extZero_comp hO' hO (hO'_sub.trans Set.inter_subset_left) hOV n)
        ((AS_CompactCohom_homeomorph eO'.symm n).symm ((AS_compactCohom_openBall_equiv n).symm 1))
      simp only [LinearMap.comp_apply] at hcomp
      rw [hcomp]
      have htr : (AS_CompactCohom_homeomorph eEq n).symm
          (AS_extZero hO' ((hO'_sub.trans Set.inter_subset_left).trans hOV) n
            ((AS_CompactCohom_homeomorph eO'.symm n).symm ((AS_compactCohom_openBall_equiv n).symm 1))) =
          AS_extZero hV₁_open Set.subset_union_left n 0 +
          AS_extZero hV₂_open Set.subset_union_right n
            (AS_extZero hO' (hO'_sub.trans Set.inter_subset_right) n
              ((AS_CompactCohom_homeomorph eO'.symm n).symm ((AS_compactCohom_openBall_equiv n).symm 1))) := by
        rw [map_zero, zero_add]
        have hc := LinearMap.congr_fun
          (AS_extZero_comp hO' hV₂_open (hO'_sub.trans Set.inter_subset_right) (Set.subset_union_right (s := V₁) (t := V₂)) n)
          ((AS_CompactCohom_homeomorph eO'.symm n).symm ((AS_compactCohom_openBall_equiv n).symm 1))
        simp only [LinearMap.comp_apply] at hc
        rw [hc]
        exact AS_extZero_setCongr hO' _ _ hunion n _
      change τ_union ((AS_CompactCohom_homeomorph eEq n).symm _) = 1
      rw [htr, hτ_union_spec, map_zero, zero_add]
      exact hτ₂ O' hO' (hO'_sub.trans Set.inter_subset_right) eO'

/-- **Nontriviality of top-degree compactly supported cohomology**: for any nonempty open subset `W`
of an `n`-manifold `N`, `Nontrivial (AS_CompactCohom ↥W n)`. -/
theorem AS_compactCohom_nontrivial_open_manifold
    {N : Type*} [TopologicalSpace N] [T2Space N]
    {n : ℕ} [ChartedSpace (Euc n) N]
    {W : Set N} (hW_open : IsOpen W) (hW_ne : W.Nonempty) :
    Nontrivial (AS_CompactCohom ↥W n) := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (Euc n) N
  have hW_lc : LocallyCompactSpace ↥W := hW_open.locallyCompactSpace
  obtain ⟨x₀, hx₀⟩ := hW_ne
  obtain ⟨B₀, hB₀_open, _, hB₀_W, ⟨eB₀⟩⟩ := exists_openCoordBall_in_open (n := n) hW_open hx₀
  let gen : AS_CompactCohom ↥B₀ n :=
    (AS_CompactCohom_homeomorph eB₀.symm n).symm ((AS_compactCohom_openBall_equiv n).symm 1)
  refine ⟨⟨AS_extZero hB₀_open hB₀_W n gen, 0, ?_⟩⟩
  intro h0
  -- Express gen on an open neighborhood of ∞ in W⁺, then apply singleton tautness (injectivity)
  let B₀' : Set ↥W := (Subtype.val : ↥W → N) ⁻¹' B₀
  have hB₀'_open : IsOpen B₀' := hB₀_open.preimage continuous_subtype_val
  let eB₀' : ↥B₀ ≃ₜ ↥B₀' :=
    { toFun := fun b => ⟨⟨b.1, hB₀_W b.2⟩, b.2⟩
      invFun := fun b => ⟨b.1.1, b.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
  -- Pull gen to a class on (W⁺, W_nbhd) where W_nbhd := (some '' B₀')ᶜ is open in W⁺?
  -- Wait: (some '' B₀')ᶜ might not be open! Instead shrink B₀ to a closed ball B_cl ⊆ B₀!
  obtain ⟨B_cl, e_cl, hBcl_closed, hBcl_B₀, _, hO_open⟩ :=
    exists_closedBall_in_open (m := n) hB₀_open (eB₀.symm ⟨0, Metric.mem_ball_self zero_lt_one⟩).2
  let O₀ : Set N := (Subtype.val : ↥B_cl → N) '' (e_cl '' (SphereInBall n)ᶜ)
  have hO₀_sub_Bcl : O₀ ⊆ B_cl := by rintro _ ⟨b, _, rfl⟩; exact b.2
  have hO₀_sub_B₀ : O₀ ⊆ B₀ := hO₀_sub_Bcl.trans hBcl_B₀
  have hO₀_sub_W : O₀ ⊆ W := hO₀_sub_B₀.trans hB₀_W
  let eO₀ : ↥O₀ ≃ₜ ↥(Metric.ball (0 : Euc n) 1) :=
    { toFun := fun z => ⟨(e_cl.symm ⟨z.1, hO₀_sub_Bcl z.2⟩).1, by
        rcases z.2 with ⟨b, ⟨y, hy, rfl⟩, hEq⟩
        have hb : (⟨z.1, hO₀_sub_Bcl z.2⟩ : ↥B_cl) = e_cl y := Subtype.ext hEq.symm
        rw [hb, e_cl.symm_apply_apply, mem_ball_zero_iff]
        exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2)
          (fun h => hy (mem_sphere_zero_iff_norm.mpr h))⟩
      invFun := fun y => ⟨(e_cl ⟨y.1, Metric.ball_subset_closedBall y.2⟩).1,
        ⟨e_cl ⟨y.1, Metric.ball_subset_closedBall y.2⟩,
          ⟨⟨y.1, Metric.ball_subset_closedBall y.2⟩,
            fun h => ne_of_lt (mem_ball_zero_iff.mp y.2) (mem_sphere_zero_iff_norm.mp h), rfl⟩,
          rfl⟩⟩
      left_inv := fun z => by
        apply Subtype.ext; change (e_cl (e_cl.symm _)).1 = z.1; rw [e_cl.apply_symm_apply]
      right_inv := fun y => by
        apply Subtype.ext; change (e_cl.symm (e_cl _)).1 = y.1; rw [e_cl.symm_apply_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let gen₀ : AS_CompactCohom ↥O₀ n :=
    (AS_CompactCohom_homeomorph eO₀.symm n).symm ((AS_compactCohom_openBall_equiv n).symm 1)
  have hgen₀_W0 : AS_extZero hO_open hO₀_sub_W n gen₀ = 0 := by
    have hbij := AS_extZero_coordBall_bijective hO_open hB₀_open hO₀_sub_B₀ eO₀ eB₀
    have hEq : AS_extZero hO_open hO₀_sub_B₀ n gen₀ = gen := by
      let eZ2 := (AS_CompactCohom_homeomorph eB₀.symm n).trans (AS_compactCohom_openBall_equiv n)
      have hne : AS_extZero hO_open hO₀_sub_B₀ n gen₀ ≠ 0 := by
        intro h0'
        have hg0 : gen₀ = 0 := hbij.1 (by rw [h0', map_zero])
        have : (1 : ZMod 2) = 0 := by
          have := congrArg (AS_compactCohom_openBall_equiv n)
            (congrArg (AS_CompactCohom_homeomorph eO₀.symm n) hg0)
          simp [gen₀] at this
        exact one_ne_zero this
      have hval : eZ2 (AS_extZero hO_open hO₀_sub_B₀ n gen₀) = 1 := by
        rcases zmod2_eq_zero_or_one (eZ2 (AS_extZero hO_open hO₀_sub_B₀ n gen₀)) with h | h
        · exact absurd (eZ2.injective (by rw [h, map_zero])) hne
        · exact h
      have := congrArg eZ2.symm hval
      simpa [eZ2, gen] using this
    rw [← AS_extZero_comp hO_open hB₀_open hO₀_sub_B₀ hB₀_W n]
    simp only [LinearMap.comp_apply, hEq, h0]
  -- W_nbhd := (OnePoint.some '' B_cl')ᶜ is an OPEN neighborhood of ∞ in W⁺ (since B_cl is compact!)
  let B_cl' : Set ↥W := (Subtype.val : ↥W → N) ⁻¹' B_cl
  have hBcl'_comp : IsCompact B_cl' := by
    have hEq : B_cl' = (fun b : ↥B_cl => (⟨b.1, hB₀_W (hBcl_B₀ b.2)⟩ : ↥W)) '' Set.univ := by
      ext w; simp only [B_cl', Set.mem_preimage, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · intro hw; exact ⟨⟨w.1, hw⟩, rfl⟩
      · rintro ⟨b, rfl⟩; exact b.2
    rw [hEq]
    have : CompactSpace ↥B_cl := e_cl.surjective.compactSpace e_cl.continuous
    exact isCompact_univ.image (Continuous.subtype_mk continuous_subtype_val _)
  let W_nbhd : Set (OnePoint ↥W) := ((OnePoint.some : ↥W → OnePoint ↥W) '' B_cl')ᶜ
  have hWnbhd_open : IsOpen W_nbhd := by
    rw [OnePoint.isOpen_iff_of_mem (by simp [W_nbhd])]
    have hEq : ((OnePoint.some : ↥W → OnePoint ↥W) ⁻¹' W_nbhd)ᶜ = B_cl' := by
      ext w; simp [W_nbhd]
    rw [hEq]
    exact ⟨hBcl'_comp.isClosed, hBcl'_comp⟩
  have hinf_nbhd : OnePoint.infty ∈ W_nbhd := by simp [W_nbhd]
  let O₀' : Set ↥W := (Subtype.val : ↥W → N) ⁻¹' O₀
  let eO₀' : ↥O₀ ≃ₜ ↥O₀' :=
    { toFun := fun b => ⟨⟨b.1, hO₀_sub_W b.2⟩, b.2⟩
      invFun := fun b => ⟨b.1.1, b.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
  let α_nbhd : AS_RelCohom (OnePoint ↥W) W_nbhd n :=
    AS_RelMap (A := W_nbhd) (B := {OnePoint.infty}) (onePointCollapseFull O₀')
      (continuous_onePointCollapseFull (hO_open.preimage continuous_subtype_val))
      (by
        rintro _ ⟨z, hz, rfl⟩
        cases z with
        | infty => rfl
        | coe w =>
          have hw : w ∉ O₀' := fun h => hz ⟨w, hO₀_sub_Bcl h, rfl⟩
          simp [onePointCollapseFull, hw]) n
      ((AS_CompactCohom_homeomorph eO₀' n).symm gen₀)
  have hα_inf0 : AS_RelMap (A := {OnePoint.infty}) (B := W_nbhd)
      (id : OnePoint ↥W → OnePoint ↥W) continuous_id
      (by simpa using Set.singleton_subset_iff.mpr hinf_nbhd) n α_nbhd = 0 := by
    rw [← hgen₀_W0]
    dsimp only [α_nbhd]
    generalize hgu : ((AS_CompactCohom_homeomorph eO₀' n).symm gen₀) = u
    have hgen_eq : gen₀ = AS_CompactCohom_homeomorph eO₀' n u := by rw [← hgu]; simp
    rw [hgen_eq]
    induction u using Submodule.Quotient.induction_on with | H u =>
    rcases u with ⟨⟨c, hc'⟩, hc⟩; induction c using Submodule.Quotient.induction_on with | H φ =>
    change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩ : AS_CompactCohom ↥W n) =
      Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩
    have hfun : ∀ z : OnePoint ↥W,
        onePointCollapseFull O₀' z = Homeomorph.onePointCongr eO₀' (onePointCollapse hO₀_sub_W z) := by
      intro z; cases z with
      | infty => rfl
      | coe w =>
        simp only [onePointCollapseFull, onePointCollapse, Homeomorph.onePointCongr, eO₀', O₀', Set.mem_preimage]
        by_cases hw : w.1 ∈ O₀ <;> simp [hw]
    have hpf : AS_FuncPullback (onePointCollapseFull O₀') n φ =
        AS_FuncPullback (onePointCollapse hO₀_sub_W) n (AS_FuncPullback (Homeomorph.onePointCongr eO₀') n φ) := by
      ext t; simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; ext j; exact hfun (t j)
    simp only [hpf]; rfl
  -- Apply singleton tautness (injectivity) at ∞!
  obtain ⟨W', hW'_open, hinfW', hW'_sub, hαW'0⟩ :=
    AS_compactCohom_exists_nbhd_vanish hWnbhd_open hinf_nbhd n α_nbhd hα_inf0
  rw [OnePoint.isOpen_iff_of_mem hinfW'] at hW'_open
  let K : Set N := Subtype.val '' ((OnePoint.some : ↥W → OnePoint ↥W) ⁻¹' W')ᶜ
  have hK_comp : IsCompact K := hW'_open.2.image continuous_subtype_val
  have hK_sub_W : K ⊆ W := by rintro _ ⟨u, _, rfl⟩; exact u.2
  -- Cover K by finitely many coordinate balls inside W, and add O₀ as ball 0!
  have hball_ex : ∀ x ∈ K, ∃ (O : Set N), IsOpen O ∧ x ∈ O ∧ O ⊆ W ∧
      Nonempty (↥O ≃ₜ ↥(Metric.ball (0 : Euc n) 1)) :=
    fun x hx => exists_openCoordBall_in_open hW_open (hK_sub_W hx)
  choose O_of hO_open' hxO hOW hO_homeo using hball_ex
  obtain ⟨F, hF⟩ := hK_comp.elim_finite_subcover
    (fun x : ↥K => O_of x.1 x.2) (fun x => hO_open' x.1 x.2)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxO x hx⟩)
  let r := F.card
  let eF : Fin r ≃ ↥F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let B_fin : Fin (r + 1) → Set N := Fin.cons O₀ (fun i => O_of (eF i).1.1 (eF i).1.2)
  have hBfin_open : ∀ i, IsOpen (B_fin i) := fun i => Fin.cases hO_open (fun j => hO_open' _ _) i
  have hBfin_homeo : ∀ i, Nonempty (↥(B_fin i) ≃ₜ ↥(Metric.ball (0 : Euc n) 1)) :=
    fun i => Fin.cases ⟨eO₀⟩ (fun j => hO_homeo _ _) i
  let V : Set N := ⋃ i : Fin (r + 1), B_fin i
  have hV_open : IsOpen V := isOpen_iUnion hBfin_open
  have hO₀_V : O₀ ⊆ V := Set.subset_iUnion B_fin 0
  have hV_W : V ⊆ W := by
    rintro x hx; rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    refine Fin.cases (motive := fun i => x ∈ B_fin i → x ∈ W) (fun h => hO₀_sub_W h) (fun j hj => hOW _ _ hj) i hi
  have hK_V : K ⊆ V := by
    intro x hx
    obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hF hx)
    refine Set.mem_iUnion.mpr ⟨(eF.symm ⟨y, hyF⟩).succ, ?_⟩
    dsimp only [B_fin]; rw [Fin.cons_succ, eF.apply_symm_apply]; exact hxy
  -- Show AS_extZero O₀ V n gen₀ = 0, contradicting exists_zmod2_trace_finUnion_coordBalls!
  let V' : Set ↥W := (Subtype.val : ↥W → N) ⁻¹' V
  have hV'_open : IsOpen V' := hV_open.preimage continuous_subtype_val
  have hcompl_sub : ((OnePoint.some : ↥W → OnePoint ↥W) '' V')ᶜ ⊆ W' := by
    intro z hz
    cases z with
    | infty => exact hinfW'
    | coe u =>
      by_contra huW'
      exact hz ⟨u, hK_V ⟨u, huW', rfl⟩, rfl⟩
  let eV : ↥V ≃ₜ ↥V' :=
    { toFun := fun v => ⟨⟨v.1, hV_W v.2⟩, v.2⟩
      invFun := fun v => ⟨v.1.1, v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
  have hV_zero : AS_extZero hO_open hO₀_V n gen₀ = 0 := by
    apply (AS_CompactCohom_homeomorph eV n).symm.injective
    rw [map_zero]
    apply (AS_compactCohom_excision_bijective hV'_open n).1
    rw [map_zero]
    have hEq_rel :
        AS_RelMap (A := ((OnePoint.some : ↥W → OnePoint ↥W) '' V')ᶜ) (B := {OnePoint.infty})
          (onePointCollapseFull V') (continuous_onePointCollapseFull hV'_open)
          (by rintro _ ⟨z, hz, rfl⟩; cases z with | infty => rfl | coe w => simp [onePointCollapseFull, show w ∉ V' from fun h => hz ⟨w, h, rfl⟩]) n
          ((AS_CompactCohom_homeomorph eV n).symm (AS_extZero hO_open hO₀_V n gen₀)) =
        AS_RelMap (A := ((OnePoint.some : ↥W → OnePoint ↥W) '' V')ᶜ) (B := W')
          (id : OnePoint ↥W → OnePoint ↥W) continuous_id (by simpa using hcompl_sub) n
          (AS_RelMap (A := W') (B := W_nbhd) (id : OnePoint ↥W → OnePoint ↥W) continuous_id
            (by simpa using hW'_sub) n α_nbhd) := by
      dsimp only [α_nbhd]
      generalize hgu : ((AS_CompactCohom_homeomorph eO₀' n).symm gen₀) = u
      have hgen_eq : gen₀ = AS_CompactCohom_homeomorph eO₀' n u := by rw [← hgu]; simp
      rw [hgen_eq]
      induction u using Submodule.Quotient.induction_on with | H u =>
      rcases u with ⟨⟨c, hc'⟩, hc⟩; induction c using Submodule.Quotient.induction_on with | H φ =>
      change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩ :
        AS_RelCohom (OnePoint ↥W) ((OnePoint.some : ↥W → OnePoint ↥W) '' V')ᶜ n) =
        Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩
      have hfun : ∀ z : OnePoint ↥W,
          Homeomorph.onePointCongr eO₀' (onePointCollapse hO₀_V
            ((Homeomorph.onePointCongr eV).symm (onePointCollapseFull V' z))) =
          onePointCollapseFull O₀' z := by
        intro z; cases z with
        | infty => rfl
        | coe w =>
          simp only [onePointCollapseFull, onePointCollapse, Homeomorph.onePointCongr, eV, eO₀',
            V', O₀', Set.mem_preimage]
          by_cases hwV : w.1 ∈ V
          · by_cases hwO : w.1 ∈ O₀ <;> simp [hwV, hwO]
          · have hwO : w.1 ∉ O₀ := fun h => hwV (hO₀_V h)
            simp [hwV, hwO]
      have hpf : AS_FuncPullback (onePointCollapseFull V') n
          (AS_FuncPullback (Homeomorph.onePointCongr eV).symm n
            (AS_FuncPullback (onePointCollapse hO₀_V) n
              (AS_FuncPullback (Homeomorph.onePointCongr eO₀') n φ))) =
          AS_FuncPullback (id : OnePoint ↥W → OnePoint ↥W) n
            (AS_FuncPullback (id : OnePoint ↥W → OnePoint ↥W) n
              (AS_FuncPullback (onePointCollapseFull O₀') n φ)) := by
        ext t; simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk]
        congr 1; ext j; exact hfun (t j)
      simp only [hpf]
    rw [hEq_rel, hαW'0, map_zero]
  obtain ⟨τ, hτ⟩ := exists_zmod2_trace_finUnion_coordBalls (r + 1) B_fin hBfin_open hBfin_homeo
  have h1 : τ (AS_extZero hO_open hO₀_V n gen₀) = 1 := hτ O₀ hO_open hO₀_V eO₀
  rw [hV_zero, map_zero] at h1
  exact zero_ne_one h1

end ManifoldCompactCohomology


/-! ### Section 7: Proposition 4.2 (`exists_nontrivial_end_impression`) -/

section Proposition42

/-- Every topological manifold modeled on `Euc n` is locally connected. -/
lemma locallyConnectedSpace_of_chartedSpace_euc
    (N : Type*) [TopologicalSpace N] [T2Space N]
    (n : ℕ) [ChartedSpace (Euc n) N] :
    LocallyConnectedSpace N := by
  refine ⟨fun x => ?_⟩
  refine ⟨fun U => ?_⟩
  constructor
  · intro hU
    obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU
    obtain ⟨O, hO_open, hxO, hOV, ⟨eO⟩⟩ := exists_openCoordBall_in_open (n := n) hV_open hxV
    have hball_conn : IsConnected (Metric.ball (0 : Euc n) 1) :=
      ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩, (convex_ball (0 : Euc n) 1).isPreconnected⟩
    have hball_cs : ConnectedSpace ↥(Metric.ball (0 : Euc n) 1) :=
      isConnected_iff_connectedSpace.mp hball_conn
    have hO_cs : ConnectedSpace ↥O := eO.symm.surjective.connectedSpace eO.symm.continuous
    have hO_conn : IsConnected O := isConnected_iff_connectedSpace.mpr hO_cs
    exact ⟨O, ⟨hO_open, hxO, hO_conn⟩, hOV.trans hVU⟩
  · rintro ⟨V, ⟨hV_open, hxV, _⟩, hVU⟩
    exact mem_nhds_iff.mpr ⟨V, hVU, hV_open, hxV⟩

/-- The space of ends `Ends K` satisfies `HasFiniteClopenRefinement`. -/
lemma hasFiniteClopenRefinement_ends
    {W : Type*} [TopologicalSpace W] [T2Space W] [ConnectedSpace W] [LocallyConnectedSpace W]
    (K : CompactExhaustion W) :
    HasFiniteClopenRefinement (Ends K) := by
  intro 𝒰 h𝒰_open h𝒰_cov
  have hcov : (⋃ u : ↥𝒰, u.1) = Set.univ := by
    rw [← Set.sUnion_eq_iUnion, h𝒰_cov]
  obtain ⟨S, hS_clopen, hS_disj, hS_cov, hS_ref⟩ :=
    zero_dim_ends K (fun u : ↥𝒰 => u.1) (fun u => h𝒰_open u.1 u.2) hcov
  refine ⟨S, hS_clopen, hS_cov, hS_disj, fun C hC => ?_⟩
  obtain ⟨⟨U, hU⟩, hCU⟩ := hS_ref C hC
  exact ⟨U, hU, hCU⟩

/-- **Proposition 4.2**: Let `N` be a connected second-countable Hausdorff `n`-manifold with
`n ≥ 2`, and let `W ⊆ N` be a connected noncompact open subset whose closure has nonempty
complement `(closure W)ᶜ`. For any compact exhaustion `K` of `↥W`, there exists an end
`e : Ends K` whose impression `endImpression K W e` in `OnePoint N` is nontrivial. -/
theorem exists_nontrivial_end_impression
    {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
    {n : ℕ} (hn : 2 ≤ n) [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {W : Set N} (hW_open : IsOpen W) (hW_conn : IsConnected W)
    (_hW_noncompact : ¬ IsCompact W) (hW_ext : (closure W)ᶜ.Nonempty)
    (K : CompactExhaustion ↥W) :
    ∃ e : Ends K, (endImpression K W e).Nontrivial := by
  have hN_lc : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (Euc n) N
  have hN_lconn : LocallyConnectedSpace N := locallyConnectedSpace_of_chartedSpace_euc N n
  have hW_lc : LocallyCompactSpace ↥W := hW_open.locallyCompactSpace
  have hW_lconn : LocallyConnectedSpace ↥W := hW_open.locallyConnectedSpace
  have hW_cs : ConnectedSpace ↥W := isConnected_iff_connectedSpace.mp hW_conn
  have hF_t2 : T2Space (Freudenthal K) := instT2SpaceFreudenthal K
  have hF_comp : CompactSpace (Freudenthal K) := instCompactSpaceFreudenthal K
  -- Assume for contradiction that every end impression is a singleton
  by_contra htriv
  push Not at htriv
  have hsub : ∀ e : Ends K, (endImpression K W e).Subsingleton := htriv
  -- Define π : Freudenthal K → OnePoint N
  let π_end : Ends K → OnePoint N := fun e => Classical.choose (nonempty_endImpression K e)
  have hπ_end_mem : ∀ e : Ends K, π_end e ∈ endImpression K W e :=
    fun e => Classical.choose_spec (nonempty_endImpression K e)
  have hπ_end_eq : ∀ e : Ends K, endImpression K W e = {π_end e} := by
    intro e
    ext p
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hp => hsub e hp (hπ_end_mem e), fun hp => hp ▸ hπ_end_mem e⟩
  let π : Freudenthal K → OnePoint N := fun x =>
    match x with
    | Sum.inl w => OnePoint.some w.1
    | Sum.inr e => π_end e
  -- Step 1: Continuity of π : Freudenthal K → OnePoint N
  have hπ_cont : Continuous π := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, Filter.tendsto_def]
    intro U hU
    obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU
    cases x with
    | inl w =>
      let V_W : Set ↥W := (OnePoint.some ∘ Subtype.val) ⁻¹' V
      have hVW_open : IsOpen V_W :=
        hV_open.preimage (OnePoint.continuous_coe.comp continuous_subtype_val)
      have hopen : IsOpen (Sum.inl '' V_W : Set (Freudenthal K)) := isOpen_inl_image K hVW_open
      refine mem_nhds_iff.mpr ⟨Sum.inl '' V_W, ?_, hopen, ⟨w, hxV, rfl⟩⟩
      rintro _ ⟨w', hw', rfl⟩
      exact hVU hw'
    | inr e =>
      let Fseq : ℕ → Set (OnePoint N) :=
        fun j => closure ((OnePoint.some ∘ Subtype.val) '' (e.1 j))
      have hFseq_anti : Antitone Fseq := antitone_nat_of_succ_le fun j =>
        closure_mono (Set.image_mono (e.2.2 j))
      have hex_j : ∃ j, Fseq j ⊆ V := by
        by_contra hno
        push Not at hno
        have hne : ∀ j, (Fseq j \ V).Nonempty := fun j => Set.sdiff_nonempty.mpr (hno j)
        have hinter : (⋂ j, Fseq j \ V).Nonempty :=
          IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
            (fun j => Fseq j \ V)
            (fun j => Set.sdiff_subset_sdiff_left (hFseq_anti (Nat.le_succ j)))
            hne
            (isClosed_closure.sdiff hV_open).isCompact
            (fun _ => isClosed_closure.sdiff hV_open)
        obtain ⟨p, hp⟩ := hinter
        have hp_imp : p ∈ endImpression K W e := Set.mem_iInter.mpr fun j => (Set.mem_iInter.mp hp j).1
        have hp_notV : p ∉ V := (Set.mem_iInter.mp hp 0).2
        rw [hπ_end_eq e] at hp_imp
        exact hp_notV (hp_imp ▸ hxV)
      obtain ⟨j, hj⟩ := hex_j
      have hnbhd_open : IsOpen (endNbhd K j (e.1 j)) :=
        isOpen_endNbhd K (e.isComplComponent j)
      have he_mem : Sum.inr e ∈ endNbhd K j (e.1 j) := Or.inr ⟨e, rfl, rfl⟩
      refine mem_nhds_iff.mpr ⟨endNbhd K j (e.1 j), ?_, hnbhd_open, he_mem⟩
      rintro y (⟨w, hw, rfl⟩ | ⟨e', he', rfl⟩)
      · exact hVU (hj (subset_closure ⟨w, hw, rfl⟩))
      · have hp' : π_end e' ∈ Fseq j := by
          have hmem := Set.mem_iInter.mp (hπ_end_mem e') j
          dsimp only [Fseq]
          rw [← he']
          exact hmem
        exact hVU (hj hp')
  -- Step 2: Pick an exterior coordinate ball B_z ⊆ (closure W)ᶜ and let X_set := (some '' B_z)ᶜ
  obtain ⟨z, hz⟩ := hW_ext
  obtain ⟨B_z, hBz_open, _, hBz_ext, ⟨eBz⟩⟩ :=
    exists_openCoordBall_in_open (n := n) isClosed_closure.isOpen_compl hz
  let X_set : Set (OnePoint N) := ((OnePoint.some : N → OnePoint N) '' B_z)ᶜ
  have hX_closed : IsClosed X_set :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap B_z hBz_open).isClosed_compl
  have hX_comp : CompactSpace ↥X_set := isCompact_iff_compactSpace.mp hX_closed.isCompact
  have hX_t2 : T2Space ↥X_set := inferInstance
  -- Step 3: Show AS_Cohom ↥X_set n is Subsingleton via LES of (OnePoint N, X_set)
  have hX_cohom_zero : Subsingleton (AS_Cohom ↥X_set n) := by
    -- 3a: AS_RelCohom (OnePoint N) X_set (n + 1) is Subsingleton
    have hrel_succ_zero : Subsingleton (AS_RelCohom (OnePoint N) X_set (n + 1)) := by
      have hball_zero := AS_compactCohom_openBall_subsingleton n (n + 1) (by omega)
      have hBz_zero : Subsingleton (AS_CompactCohom ↥B_z (n + 1)) :=
        (AS_CompactCohom_homeomorph eBz (n + 1)).symm.toEquiv.subsingleton
      exact (LinearEquiv.ofBijective _ (AS_compactCohom_excision_bijective hBz_open (n + 1))).symm.toEquiv.subsingleton
    -- 3b: AS_AbsToSub (OnePoint N) X_set n is surjective
    have habs_surj : Function.Surjective (AS_AbsToSub (OnePoint N) X_set n) := by
      intro y
      have hconn0 : AS_Connecting (OnePoint N) X_set n y = 0 := Subsingleton.elim _ _
      exact (AS_Pair_exact_sub_conn (OnePoint N) X_set n y).mp hconn0
    -- 3c: AS_RelToAbs (OnePoint N) X_set n is surjective
    have hrel_surj : Function.Surjective (AS_RelToAbs (OnePoint N) X_set n) := by
      -- First, AS_RelToAbs (OnePoint N) {OnePoint.infty} n is surjective (since H^n({∞}) = 0 for n ≥ 1)
      have hinf_zero : Subsingleton (AS_Cohom ↥({OnePoint.infty} : Set (OnePoint N)) n) :=
        AS_cohom_zero_of_contractible ⟨OnePoint.infty, rfl⟩ (fun _ => ⟨OnePoint.infty, rfl⟩)
          continuous_const (fun x => Subtype.ext x.2.symm) (fun _ => rfl) n (by omega)
      have hinf_rel_surj : Function.Surjective (AS_RelToAbs (OnePoint N) {OnePoint.infty} n) := by
        intro y
        have h0 : AS_AbsToSub (OnePoint N) {OnePoint.infty} n y = 0 := Subsingleton.elim _ _
        exact (AS_Pair_exact_abs_sub (OnePoint N) {OnePoint.infty} n y).mp h0
      -- Second, AS_RelMap id : AS_RelCohom (OnePoint N) X_set n → AS_CompactCohom N n is surjective
      -- via AS_extZero_connected_manifold_surjective on B_z ⊆ univ
      have hBz_surj := AS_extZero_connected_manifold_surjective hBz_open eBz
      let eUniv : ↥(Set.univ : Set N) ≃ₜ N := Homeomorph.Set.univ N
      have hid_surj : Function.Surjective
          (AS_RelMap (A := {OnePoint.infty}) (B := X_set)
            (id : OnePoint N → OnePoint N) continuous_id (by simp [X_set]) n) := by
        intro α
        let α_univ : AS_CompactCohom ↥(Set.univ : Set N) n := AS_CompactCohom_homeomorph eUniv n α
        obtain ⟨β, hβ⟩ := hBz_surj α_univ
        refine ⟨AS_RelMap (A := X_set) (B := {OnePoint.infty})
          (onePointCollapseFull B_z) (continuous_onePointCollapseFull hBz_open)
          (by rintro _ ⟨p, hp, rfl⟩; cases p with
              | infty => rfl
              | coe u => simp [onePointCollapseFull, show u ∉ B_z from fun h => hp ⟨u, h, rfl⟩]) n β, ?_⟩
        apply (AS_CompactCohom_homeomorph eUniv n).injective
        change _ = α_univ
        rw [← hβ]
        induction β using Submodule.Quotient.induction_on with | H u =>
        rcases u with ⟨⟨c, hc'⟩, hc⟩; induction c using Submodule.Quotient.induction_on with | H φ =>
        change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩ :
          AS_CompactCohom ↥(Set.univ : Set N) n) =
          Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩
        have hfun : ∀ p : OnePoint ↥(Set.univ : Set N),
            onePointCollapseFull B_z (Homeomorph.onePointCongr eUniv p) =
            onePointCollapse (Set.subset_univ B_z) p := by
          intro p; cases p with
          | infty => rfl
          | coe u =>
            simp only [onePointCollapseFull, onePointCollapse, Homeomorph.onePointCongr, eUniv]
            by_cases hu : u.1 ∈ B_z <;> simp [hu]
        have hpf : AS_FuncPullback (Homeomorph.onePointCongr eUniv) n
            (AS_FuncPullback (id : OnePoint N → OnePoint N) n
              (AS_FuncPullback (onePointCollapseFull B_z) n φ)) =
            AS_FuncPullback (onePointCollapse (Set.subset_univ B_z)) n φ := by
          ext t; simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk]
          congr 1; ext j; exact hfun (t j)
        simp only [hpf]
      -- Naturality: AS_RelToAbs (OnePoint N) {∞} n ∘ AS_RelMap id = AS_RelToAbs (OnePoint N) X_set n
      have hnat := AS_RelToAbs_natural (A := {OnePoint.infty}) (B := X_set)
        (id : OnePoint N → OnePoint N) continuous_id (by simp [X_set]) n
      intro y
      obtain ⟨α, hα⟩ := hinf_rel_surj y
      obtain ⟨γ, hγ⟩ := hid_surj α
      refine ⟨γ, ?_⟩
      have hnat_γ := LinearMap.congr_fun hnat γ
      simp only [LinearMap.comp_apply, AS_Map_id, LinearMap.id_apply] at hnat_γ
      rw [← hnat_γ, hγ, hα]
    -- Combine surjectivity of AS_RelToAbs and AS_AbsToSub with exactness
    rw [subsingleton_iff]
    intro a b
    suffices h0 : ∀ y : AS_Cohom ↥X_set n, y = 0 by rw [h0 a, h0 b]
    intro y
    obtain ⟨x, rfl⟩ := habs_surj y
    obtain ⟨z, rfl⟩ := hrel_surj x
    exact (AS_Pair_exact_abs_sub (OnePoint N) X_set n _).mpr ⟨z, rfl⟩
  -- Step 4: Factor π through ↥X_set and apply Strong Excision on (Freudenthal K, E) → (↥X_set, F)
  have hπ_mem : ∀ x : Freudenthal K, π x ∈ X_set := by
    intro x
    cases x with
    | inl w =>
      rintro ⟨u, huBz, hEq⟩
      have huw : u = w.1 := OnePoint.coe_injective hEq
      exact hBz_ext huBz (huw ▸ subset_closure w.2)
    | inr e =>
      have hp_cl : π_end e ∈ closure ((OnePoint.some : N → OnePoint N) '' W) :=
        (endImpression_subset_frontier hW_open K e (hπ_end_mem e)).1
      intro hp_Bz
      have hBz_open_op : IsOpen ((OnePoint.some : N → OnePoint N) '' B_z) :=
        OnePoint.isOpenEmbedding_coe.isOpenMap B_z hBz_open
      obtain ⟨_, ⟨u, huBz, rfl⟩, ⟨w, hwW, hEq⟩⟩ :=
        mem_closure_iff.mp hp_cl _ hBz_open_op hp_Bz
      have hwu : w = u := OnePoint.coe_injective hEq
      exact hBz_ext huBz (hwu ▸ subset_closure hwW)
  let π_X : Freudenthal K → ↥X_set := fun x => ⟨π x, hπ_mem x⟩
  have hπX_cont : Continuous π_X := hπ_cont.subtype_mk hπ_mem
  let E : Set (Freudenthal K) := Set.range (Sum.inr : Ends K → Freudenthal K)
  have hE_closed : IsClosed E := isClosed_inr K
  let F : Set ↥X_set :=
    (Subtype.val : ↥X_set → OnePoint N) ⁻¹' ((OnePoint.some : N → OnePoint N) '' W)ᶜ
  have hF_closed : IsClosed F :=
    ((OnePoint.isOpenEmbedding_coe.isOpenMap W hW_open).isClosed_compl).preimage continuous_subtype_val
  have hπX_maps : π_X '' E ⊆ F := by
    rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
    exact (endImpression_subset_frontier hW_open K e (hπ_end_mem e)).2
  have hπX_bij : Set.BijOn π_X Eᶜ Fᶜ := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      cases x with
      | inr e => exact absurd ⟨e, rfl⟩ hx
      | inl w =>
        change ¬ (OnePoint.some w.1 ∉ (OnePoint.some : N → OnePoint N) '' W)
        rw [not_not]
        exact ⟨w.1, w.2, rfl⟩
    · intro x₁ hx₁ x₂ hx₂ hEq
      cases x₁ with
      | inr e => exact absurd ⟨e, rfl⟩ hx₁
      | inl w₁ =>
        cases x₂ with
        | inr e => exact absurd ⟨e, rfl⟩ hx₂
        | inl w₂ =>
          have h1 : OnePoint.some w₁.1 = OnePoint.some w₂.1 := congrArg Subtype.val hEq
          exact congrArg Sum.inl (Subtype.ext (OnePoint.coe_injective h1))
    · intro y hy
      change ¬ (y.1 ∉ (OnePoint.some : N → OnePoint N) '' W) at hy
      rw [not_not] at hy
      obtain ⟨w, hwW, hw_eq⟩ := hy
      refine ⟨Sum.inl ⟨w, hwW⟩, ?_, Subtype.ext hw_eq⟩
      rintro ⟨e, h⟩; cases h
  have hπX_rel_bij : Function.Bijective (AS_RelMap π_X hπX_cont hπX_maps n) :=
    AS_strong_excision hE_closed hF_closed π_X hπX_cont hπX_maps hπX_bij n
  -- Step 5: Vanishing of H^{n-1}(E) via zero_dim_ends + AS_cohom_zero_of_zero_dim
  let eE : Ends K ≃ₜ ↥E :=
    { toFun := fun e => ⟨Sum.inr e, ⟨e, rfl⟩⟩
      invFun := fun x => Classical.choose x.2
      left_inv := fun e => by
        have h := Classical.choose_spec (⟨e, rfl⟩ : ∃ e', Sum.inr e' = (Sum.inr e : Freudenthal K))
        exact Sum.inr.inj h
      right_inv := fun x => Subtype.ext (Classical.choose_spec x.2)
      continuous_toFun := by
        rw [continuous_induced_rng]
        exact continuous_induced_dom
      continuous_invFun := by
        rw [continuous_induced_rng]
        have hcomp : (Sum.inr ∘ fun x : ↥E => Classical.choose x.2) = (Subtype.val : ↥E → Freudenthal K) := by
          ext x; exact Classical.choose_spec x.2
        rw [hcomp]
        exact continuous_subtype_val }
  have hE_zero_dim : Subsingleton (AS_Cohom ↥E (n - 1)) := by
    have hEnds_zero : Subsingleton (AS_Cohom (Ends K) (n - 1)) :=
      AS_cohom_zero_of_zero_dim (Ends K) (hasFiniteClopenRefinement_ends K) (n - 1) (by omega)
    exact (AS_Map_homeomorph eE (n - 1)).toEquiv.subsingleton
  -- Hence AS_RelToAbs (Freudenthal K) E n is injective!
  have hRelToAbs_E_inj : Function.Injective (AS_RelToAbs (Freudenthal K) E n) := by
    have hn_eq : n - 1 + 1 = n := by omega
    rw [← hn_eq]
    rw [injective_iff_map_eq_zero]
    intro α hα
    obtain ⟨β, hβ⟩ := (AS_Pair_exact_rel_abs (Freudenthal K) E (n - 1) α).mp hα
    have hβ0 : β = 0 := Subsingleton.elim _ _
    rw [← hβ, hβ0, map_zero]
  -- By naturality of AS_RelToAbs with π_X, AS_RelCohom (Freudenthal K) E n is Subsingleton!
  have hFE_zero : Subsingleton (AS_RelCohom (Freudenthal K) E n) := by
    rw [subsingleton_iff]
    intro a b
    suffices h0 : ∀ α : AS_RelCohom (Freudenthal K) E n, α = 0 by rw [h0 a, h0 b]
    intro α
    obtain ⟨β, rfl⟩ := hπX_rel_bij.2 α
    apply hRelToAbs_E_inj
    rw [map_zero]
    have hnat := LinearMap.congr_fun (AS_RelToAbs_natural π_X hπX_cont hπX_maps n) β
    simp only [LinearMap.comp_apply] at hnat
    rw [hnat, Subsingleton.elim (AS_RelToAbs ↥X_set F n β) 0, map_zero]
  -- Step 6: Collapse (Freudenthal K, E) → (OnePoint ↥W, {OnePoint.infty}) via Strong Excision
  let q : Freudenthal K → OnePoint ↥W := fun x =>
    match x with
    | Sum.inl w => OnePoint.some w
    | Sum.inr _ => OnePoint.infty
  have hq_cont : Continuous q := by
    rw [continuous_def]
    intro U hU
    by_cases hinf : OnePoint.infty ∈ U
    · rw [OnePoint.isOpen_iff_of_mem hinf] at hU
      let C : Set ↥W := ((OnePoint.some : ↥W → OnePoint ↥W) ⁻¹' U)ᶜ
      have hC_comp : IsCompact C := hU.2
      have hq_pre : q ⁻¹' U = (Sum.inl '' C)ᶜ := by
        ext x; cases x with
        | inr e => simp [q, hinf]
        | inl w => simp [q, C]
      rw [hq_pre]
      have hinl_cont : Continuous (Sum.inl : ↥W → Freudenthal K) := (isOpenEmbedding_inl K).continuous
      exact (hC_comp.image hinl_cont).isClosed.isOpen_compl
    · rw [OnePoint.isOpen_iff_of_notMem hinf] at hU
      have hq_pre : q ⁻¹' U = Sum.inl '' ((OnePoint.some : ↥W → OnePoint ↥W) ⁻¹' U) := by
        ext x; cases x with
        | inr e => simp [q, hinf]
        | inl w => simp [q]
      rw [hq_pre]
      exact isOpen_inl_image K hU
  have hq_maps : q '' E ⊆ {OnePoint.infty} := by
    rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩; rfl
  have hq_bij : Set.BijOn q Eᶜ ({OnePoint.infty})ᶜ := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      cases x with
      | inr e => exact absurd ⟨e, rfl⟩ hx
      | inl w => simp [q]
    · intro x₁ hx₁ x₂ hx₂ hEq
      cases x₁ with
      | inr e => exact absurd ⟨e, rfl⟩ hx₁
      | inl w₁ =>
        cases x₂ with
        | inr e => exact absurd ⟨e, rfl⟩ hx₂
        | inl w₂ => exact congrArg Sum.inl (OnePoint.coe_injective hEq)
    · intro y hy
      cases y with
      | infty => exact absurd rfl hy
      | coe w =>
        refine ⟨Sum.inl w, ?_, rfl⟩
        rintro ⟨e, h⟩; cases h
  have hq_rel_bij : Function.Bijective (AS_RelMap q hq_cont hq_maps n) :=
    AS_strong_excision hE_closed isClosed_singleton q hq_cont hq_maps hq_bij n
  have hWc_zero : Subsingleton (AS_CompactCohom ↥W n) :=
    (LinearEquiv.ofBijective _ hq_rel_bij).toEquiv.subsingleton
  -- Contradiction with nontriviality of H_c^n(W)!
  have hWc_nontriv : Nontrivial (AS_CompactCohom ↥W n) :=
    AS_compactCohom_nontrivial_open_manifold hW_open hW_conn.nonempty
  exact not_subsingleton_iff_nontrivial.mpr hWc_nontriv hWc_zero

end Proposition42

end ScottishBook166
