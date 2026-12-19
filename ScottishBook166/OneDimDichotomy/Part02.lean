import ScottishBook166.OneDimDichotomy.Part01

open Set Filter Topology

namespace ScottishBook166

/-! ### Part 3: Lemma 5.3 (`∀ g : C(Circle, ℝ), ¬ Nonempty (InvarianceGroup g ≃* DihedralGroup 0)`) -/

section Lemma53

/-- The 1-periodic covering map `p(x) = e^{2πix}` from `ℝ` onto `Circle`. -/
noncomputable def pCov (x : ℝ) : Circle := Circle.exp (2 * Real.pi * x)

lemma continuous_pCov : Continuous pCov :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)

lemma pCov_add (x y : ℝ) : pCov (x + y) = pCov x * pCov y := by
  simp only [pCov, mul_add, Circle.exp_add]

lemma pCov_zero : pCov 0 = 1 := by
  simp [pCov, Circle.exp_zero]

lemma pCov_int (k : ℤ) : pCov (k : ℝ) = 1 := by
  apply Subtype.ext
  simp only [pCov, Circle.coe_exp, Circle.coe_one]
  rw [show ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I = (k : ℤ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma pCov_add_int (x : ℝ) (k : ℤ) : pCov (x + k) = pCov x := by
  rw [pCov_add, pCov_int, mul_one]

lemma pCov_eq_iff (x y : ℝ) : pCov x = pCov y ↔ ∃ k : ℤ, x - y = k := by
  constructor
  · intro h
    have h1 : Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * y : ℝ) * Complex.I) := congrArg Subtype.val h
    rw [Complex.exp_eq_exp_iff_exists_int] at h1
    rcases h1 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2 : ((2 * Real.pi * (x - y) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast at hk ⊢
      linear_combination hk
    have h3 : ((2 * Real.pi * (x - y) : ℝ) : ℂ) = ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) :=
      mul_right_cancel₀ Complex.I_ne_zero h2
    have h4 : 2 * Real.pi * (x - y) = 2 * Real.pi * (k : ℝ) := Complex.ofReal_injective h3
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    exact mul_left_cancel₀ hpi h4
  · rintro ⟨k, hk⟩
    have hx : x = y + k := by linarith
    rw [hx, pCov_add_int]

lemma pCov_surjective : Function.Surjective pCov := by
  intro z
  refine ⟨Complex.arg (z : ℂ) / (2 * Real.pi), ?_⟩
  apply Subtype.ext
  simp only [pCov, Circle.coe_exp]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hpi]
  have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  exact h

/-- Continuous local logarithm `(z, w) ↦ arg(w / z) / (2π)`. -/
noncomputable def argDiv (z w : Circle) : ℝ :=
  Complex.arg ((w : ℂ) / (z : ℂ)) / (2 * Real.pi)

lemma pCov_argDiv (z w : Circle) : pCov (argDiv z w) = w / z := by
  apply Subtype.ext
  simp only [pCov, argDiv, Circle.coe_exp, Circle.coe_div]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hpi]
  have h := Complex.norm_mul_exp_arg_mul_I ((w : ℂ) / (z : ℂ))
  have hnorm : ‖(w : ℂ) / (z : ℂ)‖ = 1 := by simp [Circle.norm_coe]
  rw [hnorm, Complex.ofReal_one, one_mul] at h
  exact h

lemma argDiv_self (z : Circle) : argDiv z z = 0 := by
  simp [argDiv]

lemma div_mem_slitPlane_of_dist_lt_two {z w : Circle} (hd : dist z w < 2) :
    (w : ℂ) / (z : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : ((w : ℂ) / (z : ℂ)).im = 0
  · left
    have hnorm : ‖(w : ℂ) / (z : ℂ)‖ = 1 := by simp [Circle.norm_coe]
    have hsq := Complex.normSq_eq_norm_sq ((w : ℂ) / (z : ℂ))
    rw [hnorm, one_pow, Complex.normSq_apply, him] at hsq
    have hre : ((w : ℂ) / (z : ℂ)).re = 1 ∨ ((w : ℂ) / (z : ℂ)).re = -1 :=
      sq_eq_one_iff.mp (by linarith)
    rcases hre with h1 | hm1
    · linarith
    · exfalso
      have hdiv : (w : ℂ) / (z : ℂ) = -1 := by apply Complex.ext <;> simp [hm1, him]
      have hz : (z : ℂ) ≠ 0 := by
        intro h0; have := Circle.norm_coe z; rw [h0, norm_zero] at this; norm_num at this
      have hw : (w : ℂ) = -(z : ℂ) := by
        have := (div_eq_iff hz).mp hdiv
        rw [this]; ring
      have hdist : dist z w = 2 := by
        change dist (z : ℂ) (w : ℂ) = 2
        rw [hw, Complex.dist_eq, sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_ofNat,
            Circle.norm_coe, mul_one]
      linarith
  · right; exact him

/-- Every continuous map `h : Circle → Circle` lifts to a continuous map `F : ℝ → ℝ`
with `pCov (F x) = h (pCov x)`. -/
lemma exists_continuous_lift (h : Circle → Circle) (hh : Continuous h) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ x : ℝ, pCov (F x) = h (pCov x) := by
  have huc : UniformContinuousOn (fun x : ℝ => ((h (pCov x) : Circle) : ℂ)) (Set.Icc (0 : ℝ) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (continuous_subtype_val.comp (hh.comp continuous_pCov)).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rcases huc 2 (by norm_num) with ⟨δ, hδ, hδ_prop⟩
  obtain ⟨N, hN_pos, hN_inv⟩ : ∃ N : ℕ, 0 < N ∧ (1 : ℝ) / (N : ℝ) < δ := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨max N 1, by omega, ?_⟩
    have h1 : (1 : ℝ) / δ < (max N 1 : ℕ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
    have hpos : (0 : ℝ) < (max N 1 : ℕ) := by positivity
    rw [div_lt_iff₀ hpos]
    have h2 := (div_lt_iff₀ hδ).mp h1
    linarith
  have hN_real : (0 : ℝ) < (N : ℝ) := by positivity
  -- On any interval of length ≤ 1/N, dist (h (p x)) (h (p y)) < 2
  have hdist_small : ∀ x y : ℝ, |x - y| ≤ 1 / (N : ℝ) → dist (h (pCov x)) (h (pCov y)) < 2 := by
    intro x y hxy
    let m : ℤ := ⌊min x y⌋
    have hx' : x - m ∈ Set.Icc (0 : ℝ) 2 := by
      have h1 : (m : ℝ) ≤ x := le_trans (Int.floor_le _) (min_le_left _ _)
      have h2 : x - m ≤ 1 + 1 / (N : ℝ) := by
        have hlt : min x y < (m : ℝ) + 1 := Int.lt_floor_add_one (min x y)
        rcases le_total x y with hle | hle
        · rw [min_eq_left hle] at hlt; linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
        · rw [min_eq_right hle] at hlt; have := (abs_le.mp hxy).2; linarith
      have h3 : (1 : ℝ) / (N : ℝ) ≤ 1 := by rw [div_le_one hN_real]; exact_mod_cast hN_pos
      exact ⟨by linarith, by linarith⟩
    have hy' : y - m ∈ Set.Icc (0 : ℝ) 2 := by
      have h1 : (m : ℝ) ≤ y := le_trans (Int.floor_le _) (min_le_right _ _)
      have h2 : y - m ≤ 1 + 1 / (N : ℝ) := by
        have hlt : min x y < (m : ℝ) + 1 := Int.lt_floor_add_one (min x y)
        rcases le_total x y with hle | hle
        · rw [min_eq_left hle] at hlt; have := (abs_le.mp hxy).1; linarith
        · rw [min_eq_right hle] at hlt; linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
      have h3 : (1 : ℝ) / (N : ℝ) ≤ 1 := by rw [div_le_one hN_real]; exact_mod_cast hN_pos
      exact ⟨by linarith, by linarith⟩
    have hpx : pCov (x - m) = pCov x := by
      rw [show x - (m : ℝ) = x + (-m : ℤ) by push_cast; ring, pCov_add_int]
    have hpy : pCov (y - m) = pCov y := by
      rw [show y - (m : ℝ) = y + (-m : ℤ) by push_cast; ring, pCov_add_int]
    rw [← hpx, ← hpy]
    refine hδ_prop (x - m) hx' (y - m) hy' ?_
    rw [Real.dist_eq, show (x - (m : ℝ)) - (y - (m : ℝ)) = x - y by ring]
    exact lt_of_le_of_lt hxy hN_inv
  obtain ⟨y₀, hy₀⟩ := pCov_surjective (h (pCov 0))
  let step : ℤ → ℝ := fun k => argDiv (h (pCov ((k : ℝ) / N))) (h (pCov (((k + 1 : ℤ) : ℝ) / N)))
  let anchor : ℤ → ℝ := fun k =>
    match k with
    | Int.ofNat n => y₀ + ∑ i ∈ Finset.range n, step i
    | Int.negSucc n => y₀ - ∑ i ∈ Finset.range (n + 1), step (-(i + 1 : ℤ))
  have hanchor_step : ∀ k : ℤ, anchor (k + 1) = anchor k + step k := by
    intro k
    cases k with
    | ofNat n =>
      change y₀ + ∑ i ∈ Finset.range (n + 1), step i =
        (y₀ + ∑ i ∈ Finset.range n, step i) + step n
      rw [Finset.sum_range_succ]; ring
    | negSucc n =>
      cases n with
      | zero =>
        change y₀ + ∑ i ∈ Finset.range 0, step i =
          (y₀ - ∑ i ∈ Finset.range 1, step (-(i + 1 : ℤ))) + step (-1)
        simp
      | succ m =>
        change y₀ - ∑ i ∈ Finset.range (m + 1), step (-(i + 1 : ℤ)) =
          (y₀ - ∑ i ∈ Finset.range (m + 2), step (-(i + 1 : ℤ))) + step (Int.negSucc (m + 1))
        rw [Finset.sum_range_succ (n := m + 1)]
        have hEq : (-(↑(m + 1) + 1 : ℤ)) = Int.negSucc (m + 1) := by omega
        rw [hEq]; ring
  have hanchor_p : ∀ k : ℤ, pCov (anchor k) = h (pCov ((k : ℝ) / N)) := by
    intro k
    induction k using Int.induction_on with
    | zero =>
      simp [anchor, hy₀]
    | succ n ih =>
      rw [hanchor_step, pCov_add, ih, pCov_argDiv, mul_comm, div_mul_cancel]
    | pred n ih =>
      have h1 := hanchor_step (-(n : ℤ) - 1)
      have h2 : (-(n : ℤ) - 1) + 1 = -(n : ℤ) := by omega
      rw [h2] at h1
      have h3 : anchor (-(n : ℤ) - 1) = anchor (-(n : ℤ)) - step (-(n : ℤ) - 1) := by linarith
      rw [h3, show anchor (-(n : ℤ)) - step (-(n : ℤ) - 1) =
        anchor (-(n : ℤ)) + (-step (-(n : ℤ) - 1)) by ring, pCov_add]
      have hneg : pCov (-step (-(n : ℤ) - 1)) = (pCov (step (-(n : ℤ) - 1)))⁻¹ := by
        simp [pCov, mul_neg]
      rw [hneg, ih, pCov_argDiv]
      have h4 : (((-(n : ℤ) - 1 : ℤ) + 1 : ℤ) : ℝ) = ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [h4, inv_div, mul_comm, div_mul_cancel]
  let F : ℝ → ℝ := fun x =>
    let k : ℤ := ⌊(N : ℝ) * x⌋
    anchor k + argDiv (h (pCov ((k : ℝ) / N))) (h (pCov x))
  refine ⟨F, ?_, ?_⟩
  · -- Continuity of F via local gluing on [k/N, (k+1)/N]
    have hcont_seg : ∀ k : ℤ, ContinuousOn F (Set.Icc ((k : ℝ) / N) (((k + 1 : ℤ) : ℝ) / N)) := by
      intro k
      let fk : ℝ → ℝ := fun x => anchor k + argDiv (h (pCov ((k : ℝ) / N))) (h (pCov x))
      have heq_on : Set.EqOn F fk (Set.Icc ((k : ℝ) / N) (((k + 1 : ℤ) : ℝ) / N)) := by
        intro x ⟨hx1, hx2⟩
        rcases eq_or_lt_of_le hx2 with rfl | hlt
        · have hfl : ⌊(N : ℝ) * (((k + 1 : ℤ) : ℝ) / (N : ℝ))⌋ = k + 1 := by
            rw [mul_div_cancel₀ _ (ne_of_gt hN_real), Int.floor_intCast]
          simp only [F, fk, hfl, argDiv_self, add_zero]
          exact hanchor_step k
        · have hfl : ⌊(N : ℝ) * x⌋ = k := by
            rw [Int.floor_eq_iff]
            constructor
            · exact (div_le_iff₀ hN_real).mp hx1 |>.trans_eq (mul_comm _ _)
            · have := (lt_div_iff₀ hN_real).mp hlt
              push_cast at this; linarith
          simp only [F, fk, hfl]
      refine ContinuousOn.congr ?_ heq_on
      intro x hx
      refine (continuousAt_const.add ?_).continuousWithinAt
      have hxy : |(k : ℝ) / (N : ℝ) - x| ≤ 1 / (N : ℝ) := by
        rw [abs_le]
        have hx1 := hx.1
        have hx2 := hx.2
        have hstep : (((k + 1 : ℤ) : ℝ) / (N : ℝ)) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          push_cast; ring
        constructor <;> linarith
      have hslit : ((h (pCov x) : Circle) : ℂ) / ((h (pCov ((k : ℝ) / N)) : Circle) : ℂ) ∈
          Complex.slitPlane :=
        div_mem_slitPlane_of_dist_lt_two (hdist_small _ _ hxy)
      have hdiv_cont : ContinuousAt
          (fun y : ℝ => ((h (pCov y) : Circle) : ℂ) / ((h (pCov ((k : ℝ) / N)) : Circle) : ℂ)) x :=
        ((continuous_subtype_val.comp (hh.comp continuous_pCov)).continuousAt).div_const _
      exact (ContinuousAt.comp (g := Complex.arg)
        (f := fun y : ℝ => ((h (pCov y) : Circle) : ℂ) / ((h (pCov ((k : ℝ) / N)) : Circle) : ℂ))
        (Complex.continuousAt_arg hslit) hdiv_cont).div_const _
    rw [continuous_iff_continuousAt]
    intro x₀
    let k : ℤ := ⌊(N : ℝ) * x₀⌋
    have hU : ContinuousOn F (Set.Icc (((k - 1 : ℤ) : ℝ) / N) (((k + 1 : ℤ) : ℝ) / N)) := by
      have hunion : Set.Icc (((k - 1 : ℤ) : ℝ) / N) (((k + 1 : ℤ) : ℝ) / N) =
          Set.Icc (((k - 1 : ℤ) : ℝ) / N) ((k : ℝ) / N) ∪
          Set.Icc ((k : ℝ) / N) (((k + 1 : ℤ) : ℝ) / N) := by
        ext y; simp only [mem_Icc, mem_union]
        have h1 : (((k - 1 : ℤ) : ℝ) / (N : ℝ)) ≤ (k : ℝ) / (N : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hN_real); push_cast; linarith
        have h2 : (k : ℝ) / (N : ℝ) ≤ (((k + 1 : ℤ) : ℝ) / (N : ℝ)) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hN_real); push_cast; linarith
        constructor
        · rintro ⟨hl, hr⟩
          rcases le_total y ((k : ℝ) / N) with hle | hge
          · exact Or.inl ⟨hl, hle⟩
          · exact Or.inr ⟨hge, hr⟩
        · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩) <;> exact ⟨by linarith, by linarith⟩
      rw [hunion]
      have hseg1 : ContinuousOn F (Set.Icc (((k - 1 : ℤ) : ℝ) / N) ((k : ℝ) / N)) := by
        simpa [show ((k - 1 : ℤ) + 1 : ℤ) = k by omega] using hcont_seg (k - 1)
      exact hseg1.union_of_isClosed (hcont_seg k) isClosed_Icc isClosed_Icc
    have hmem : Set.Icc (((k - 1 : ℤ) : ℝ) / N) (((k + 1 : ℤ) : ℝ) / N) ∈ 𝓝 x₀ := by
      refine Icc_mem_nhds ?_ ?_
      · rw [div_lt_iff₀ hN_real]
        have h1 := Int.floor_le ((N : ℝ) * x₀)
        push_cast; linarith
      · rw [lt_div_iff₀ hN_real]
        have h1 := Int.lt_floor_add_one ((N : ℝ) * x₀)
        push_cast; linarith
    exact hU.continuousAt hmem
  · intro x
    simp only [F]
    rw [pCov_add, hanchor_p, pCov_argDiv, mul_comm, div_mul_cancel]

/-- A continuous function `ℝ → ℝ` taking only integer values is constant. -/
lemma const_of_continuous_int_valued {f : ℝ → ℝ} (hf : Continuous f)
    (hint : ∀ x : ℝ, ∃ k : ℤ, f x = k) : ∀ x y : ℝ, f x = f y := by
  intro x y
  by_contra hne
  have hconn : IsPreconnected (Set.range f) := by rw [← Set.image_univ]; exact isPreconnected_univ.image f hf.continuousOn
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases hint x with ⟨kx, hkx⟩
    rcases hint y with ⟨ky, hky⟩
    have hkx_lt : kx < ky := by exact_mod_cast (by linarith : (kx : ℝ) < (ky : ℝ))
    have hmid : (kx : ℝ) + 1 / 2 ∈ Set.range f :=
      hconn.Icc_subset ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨by linarith, by
        have : (kx : ℝ) + 1 ≤ (ky : ℝ) := by exact_mod_cast hkx_lt
        linarith⟩
    rcases hmid with ⟨z, hz⟩
    rcases hint z with ⟨kz, hkz⟩
    rw [hkz] at hz
    have h1 : (kx : ℝ) < (kz : ℝ) := by linarith
    have h2 : (kz : ℝ) < (kx : ℝ) + 1 := by linarith
    have hi1 : kx < kz := by exact_mod_cast h1
    have hi2 : kz < kx + 1 := by exact_mod_cast h2
    omega
  · rcases hint x with ⟨kx, hkx⟩
    rcases hint y with ⟨ky, hky⟩
    have hky_lt : ky < kx := by exact_mod_cast (by linarith : (ky : ℝ) < (kx : ℝ))
    have hmid : (ky : ℝ) + 1 / 2 ∈ Set.range f :=
      hconn.Icc_subset ⟨y, rfl⟩ ⟨x, rfl⟩ ⟨by linarith, by
        have : (ky : ℝ) + 1 ≤ (kx : ℝ) := by exact_mod_cast hky_lt
        linarith⟩
    rcases hmid with ⟨z, hz⟩
    rcases hint z with ⟨kz, hkz⟩
    rw [hkz] at hz
    have h1 : (ky : ℝ) < (kz : ℝ) := by linarith
    have h2 : (kz : ℝ) < (ky : ℝ) + 1 := by linarith
    have hi1 : ky < kz := by exact_mod_cast h1
    have hi2 : kz < ky + 1 := by exact_mod_cast h2
    omega

/-- Every circle homeomorphism lifts to a homeomorphism `F : ℝ ≃ₜ ℝ` of degree `±1`. -/
lemma exists_homeo_lift (h : Circle ≃ₜ Circle) :
    ∃ F : ℝ ≃ₜ ℝ, (∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ x : ℝ, F (x + 1) = F x + d) ∧
      ∀ x : ℝ, pCov (F x) = h (pCov x) := by
  obtain ⟨F₀, hF₀_cont, hF₀_p⟩ := exists_continuous_lift h h.continuous
  obtain ⟨G₀, hG₀_cont, hG₀_p⟩ := exists_continuous_lift h.symm h.symm.continuous
  have hF_per_int : ∀ x : ℝ, ∃ k : ℤ, F₀ (x + 1) - F₀ x = k := fun x =>
    (pCov_eq_iff _ _).mp (by rw [hF₀_p, hF₀_p, show x + 1 = x + (1 : ℤ) by simp, pCov_add_int])
  have hG_per_int : ∀ x : ℝ, ∃ k : ℤ, G₀ (x + 1) - G₀ x = k := fun x =>
    (pCov_eq_iff _ _).mp (by rw [hG₀_p, hG₀_p, show x + 1 = x + (1 : ℤ) by simp, pCov_add_int])
  have hGF_int : ∀ x : ℝ, ∃ k : ℤ, G₀ (F₀ x) - x = k := fun x =>
    (pCov_eq_iff _ _).mp (by rw [hG₀_p, hF₀_p, h.symm_apply_apply])
  have hFG_int : ∀ x : ℝ, ∃ k : ℤ, F₀ (G₀ x) - x = k := fun x =>
    (pCov_eq_iff _ _).mp (by rw [hF₀_p, hG₀_p, h.apply_symm_apply])
  rcases hF_per_int 0 with ⟨d, hd0⟩
  have hd : ∀ x : ℝ, F₀ (x + 1) = F₀ x + d := by
    intro x
    have hc := const_of_continuous_int_valued
      ((hF₀_cont.comp (continuous_id.add continuous_const)).sub hF₀_cont) hF_per_int x 0
    change F₀ (x + 1) - F₀ x = F₀ (0 + 1) - F₀ 0 at hc
    linarith
  rcases hG_per_int 0 with ⟨d', hd'0⟩
  have hd' : ∀ x : ℝ, G₀ (x + 1) = G₀ x + d' := by
    intro x
    have hc := const_of_continuous_int_valued
      ((hG₀_cont.comp (continuous_id.add continuous_const)).sub hG₀_cont) hG_per_int x 0
    change G₀ (x + 1) - G₀ x = G₀ (0 + 1) - G₀ 0 at hc
    linarith
  have hG_add_int : ∀ (k : ℤ) (x : ℝ), G₀ (x + k) = G₀ x + (k : ℝ) * d' := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [show x + ((n + 1 : ℤ) : ℝ) = (x + ((n : ℤ) : ℝ)) + 1 by push_cast; ring, hd', ih]
      push_cast; ring
    | pred n ih =>
      intro x
      have h1 := hd' (x + ((-(n : ℤ) - 1 : ℤ) : ℝ))
      rw [show x + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring,
          ih] at h1
      push_cast at h1 ⊢; linarith
  rcases hGF_int 0 with ⟨c, hc0⟩
  have hc : ∀ x : ℝ, G₀ (F₀ x) = x + c := by
    intro x
    have hconst := const_of_continuous_int_valued
      ((hG₀_cont.comp hF₀_cont).sub continuous_id) hGF_int x 0
    change G₀ (F₀ x) - x = G₀ (F₀ 0) - 0 at hconst
    linarith
  have hdd' : d * d' = 1 := by
    have h1 := hc 1
    have h2 := hc 0
    rw [show (1 : ℝ) = 0 + 1 by ring, hd 0, hG_add_int d (F₀ 0)] at h1
    have hreal : (d : ℝ) * (d' : ℝ) = 1 := by linarith
    exact_mod_cast hreal
  have hd_pm : d = 1 ∨ d = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdd' |>.imp And.left And.left
  let G : ℝ → ℝ := fun x => G₀ x - c
  have hGF : ∀ x : ℝ, G (F₀ x) = x := fun x => by simp [G, hc x]
  have hFG : ∀ x : ℝ, F₀ (G x) = x := by
    have hFG_int' : ∀ x : ℝ, ∃ k : ℤ, F₀ (G x) - x = k := fun x =>
      (pCov_eq_iff _ _).mp (by
        rw [hF₀_p, show G x = G₀ x + (-c : ℤ) by simp [G]; ring, pCov_add_int, hG₀_p,
            h.apply_symm_apply])
    have hconst := const_of_continuous_int_valued
      ((hF₀_cont.comp (hG₀_cont.sub continuous_const)).sub continuous_id) hFG_int'
    intro x
    have h0 := hconst x (F₀ 0)
    change F₀ (G x) - x = F₀ (G (F₀ 0)) - F₀ 0 at h0
    rw [hGF 0] at h0
    linarith
  refine ⟨⟨⟨F₀, G, hGF, hFG⟩, hF₀_cont, hG₀_cont.sub continuous_const⟩, ⟨d, hd_pm, hd⟩, hF₀_p⟩

/-- The square of any circle homeomorphism lifts to a strictly increasing 1-periodic-shift
homeomorphism `F : ℝ ≃ₜ ℝ`. -/
lemma exists_strictMono_lift_sq (t : Circle ≃ₜ Circle) :
    ∃ F : ℝ ≃ₜ ℝ, StrictMono F ∧ (∀ x : ℝ, F (x + 1) = F x + 1) ∧
      ∀ x : ℝ, pCov (F x) = (t * t) (pCov x) := by
  obtain ⟨F₀, ⟨d, hd_pm, hd⟩, hF₀_p⟩ := exists_homeo_lift t
  have hF₀_add_int : ∀ (k : ℤ) (x : ℝ), F₀ (x + k) = F₀ x + (k : ℝ) * d := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [show x + ((n + 1 : ℤ) : ℝ) = (x + ((n : ℤ) : ℝ)) + 1 by push_cast; ring, hd, ih]
      push_cast; ring
    | pred n ih =>
      intro x
      have h1 := hd (x + ((-(n : ℤ) - 1 : ℤ) : ℝ))
      rw [show x + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring,
          ih] at h1
      push_cast at h1 ⊢; linarith
  let F : ℝ ≃ₜ ℝ := F₀ * F₀
  have hF_per : ∀ x : ℝ, F (x + 1) = F x + 1 := by
    intro x
    change F₀ (F₀ (x + 1)) = F₀ (F₀ x) + 1
    rw [hd x, hF₀_add_int d (F₀ x)]
    rcases hd_pm with rfl | rfl <;> norm_num
  have hF_mono : StrictMono F := by
    rcases F.continuous.strictMono_of_inj F.injective with hmono | hanti
    · exact hmono
    · exfalso
      have h1 : F 1 < F 0 := hanti (by norm_num)
      have h2 : F (0 + 1) = F 0 + 1 := hF_per 0
      rw [zero_add] at h2
      linarith
  refine ⟨F, hF_mono, hF_per, ?_⟩
  intro x
  change pCov (F₀ (F₀ x)) = t (t (pCov x))
  rw [hF₀_p, hF₀_p]

/-! #### Rotation number and quantitative bounds -/

lemma homeo_zpow_strictMono {F : ℝ ≃ₜ ℝ} (hF : StrictMono F) (k : ℤ) :
    StrictMono (F ^ k : ℝ ≃ₜ ℝ) := by
  have hsymm : StrictMono (F⁻¹ : ℝ ≃ₜ ℝ) := by
    intro a b hab
    by_contra hle
    have h1 : F ((F⁻¹ : ℝ ≃ₜ ℝ) b) ≤ F ((F⁻¹ : ℝ ≃ₜ ℝ) a) := hF.monotone (not_lt.mp hle)
    change (F * F⁻¹) b ≤ (F * F⁻¹) a at h1
    rw [mul_inv_cancel] at h1
    exact not_lt_of_ge h1 hab
  induction k using Int.induction_on with
  | zero =>
    intro a b hab
    exact hab
  | succ n ih =>
    rw [zpow_add_one]
    intro a b hab
    exact ih (hF hab)
  | pred n ih =>
    rw [zpow_sub_one]
    intro a b hab
    exact ih (hsymm hab)

lemma homeo_add_int_of_add_one {F : ℝ ≃ₜ ℝ} (hper : ∀ x : ℝ, F (x + 1) = F x + 1) :
    ∀ (m : ℤ) (x : ℝ), F (x + m) = F x + m := by
  intro m
  induction m using Int.induction_on with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [show x + ((n + 1 : ℤ) : ℝ) = (x + ((n : ℤ) : ℝ)) + 1 by push_cast; ring, hper, ih]
    push_cast; ring
  | pred n ih =>
    intro x
    have h1 := hper (x + ((-(n : ℤ) - 1 : ℤ) : ℝ))
    rw [show x + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring,
        ih] at h1
    push_cast at h1 ⊢; linarith

lemma homeo_zpow_add_int {F : ℝ ≃ₜ ℝ} (hper : ∀ x : ℝ, F (x + 1) = F x + 1) :
    ∀ (k m : ℤ) (x : ℝ), (F ^ k : ℝ ≃ₜ ℝ) (x + m) = (F ^ k : ℝ ≃ₜ ℝ) x + m := by
  have hF_int := homeo_add_int_of_add_one hper
  have hFinv_int : ∀ (m : ℤ) (x : ℝ), (F⁻¹ : ℝ ≃ₜ ℝ) (x + m) = (F⁻¹ : ℝ ≃ₜ ℝ) x + m := by
    intro m x
    apply F.injective
    have h1 : F ((F⁻¹ : ℝ ≃ₜ ℝ) (x + m)) = x + m := by
      change (F * F⁻¹) (x + m) = x + m; rw [mul_inv_cancel]; rfl
    have h2 : F ((F⁻¹ : ℝ ≃ₜ ℝ) x + m) = x + m := by
      rw [hF_int]
      change (F * F⁻¹) x + m = x + m; rw [mul_inv_cancel]; rfl
    rw [h1, h2]
  intro k
  induction k using Int.induction_on with
  | zero => intro m x; simp
  | succ n ih =>
    intro m x
    rw [zpow_add_one]
    change (F ^ (n : ℤ) : ℝ ≃ₜ ℝ) (F (x + m)) = (F ^ (n : ℤ) : ℝ ≃ₜ ℝ) (F x) + m
    rw [hF_int, ih]
  | pred n ih =>
    intro m x
    rw [zpow_sub_one]
    change (F ^ (-(n : ℤ)) : ℝ ≃ₜ ℝ) ((F⁻¹ : ℝ ≃ₜ ℝ) (x + m)) =
      (F ^ (-(n : ℤ)) : ℝ ≃ₜ ℝ) ((F⁻¹ : ℝ ≃ₜ ℝ) x) + m
    rw [hFinv_int, ih]

lemma homeo_disp_osc {F : ℝ ≃ₜ ℝ} (hF : StrictMono F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) (k : ℤ) (x y : ℝ) :
    |((F ^ k : ℝ ≃ₜ ℝ) x - x) - ((F ^ k : ℝ ≃ₜ ℝ) y - y)| ≤ 1 := by
  let m : ℤ := ⌊x - y⌋
  have hm1 : y + m ≤ x := by linarith [Int.floor_le (x - y)]
  have hm2 : x ≤ y + ((m + 1 : ℤ) : ℝ) := by
    have := Int.lt_floor_add_one (x - y); push_cast; linarith
  have hmono := (homeo_zpow_strictMono hF k).monotone
  have h1 : (F ^ k : ℝ ≃ₜ ℝ) y + m ≤ (F ^ k : ℝ ≃ₜ ℝ) x := by
    rw [← homeo_zpow_add_int hper k m y]; exact hmono hm1
  have h2 : (F ^ k : ℝ ≃ₜ ℝ) x ≤ (F ^ k : ℝ ≃ₜ ℝ) y + ((m + 1 : ℤ) : ℝ) := by
    rw [← homeo_zpow_add_int hper k (m + 1) y]; exact hmono hm2
  rw [abs_le]
  push_cast at hm2 h2
  constructor <;> linarith

lemma exists_rot_num {F : ℝ ≃ₜ ℝ} (hF : StrictMono F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) :
    ∃ α : ℝ, Tendsto (fun n : ℕ => ((F ^ (n : ℤ) : ℝ ≃ₜ ℝ) 0) / (n : ℝ)) atTop (𝓝 α) ∧
      ∀ (q : ℕ), 0 < q → ∀ x : ℝ, |((F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x) - (q : ℝ) * α| ≤ 1 := by
  let a : ℕ → ℝ := fun n => (F ^ (n : ℤ) : ℝ ≃ₜ ℝ) 0
  have ha_qadd : ∀ m n : ℕ, |a (m + n) - a m - a n| ≤ 1 := by
    intro m n
    have h1 : a (m + n) = (F ^ (n : ℤ) : ℝ ≃ₜ ℝ) (a m) := by
      simp only [a, Nat.cast_add, add_comm (m : ℤ) (n : ℤ), zpow_add]
      rfl
    rw [h1]
    simpa [a] using homeo_disp_osc hF hper n (a m) 0
  let u : ℕ → ℝ := fun n => a n + 1
  have hu_sub : Subadditive u := by
    intro m n
    have h := (abs_le.mp (ha_qadd m n)).2
    simp only [u]; linarith
  have ha_lower : ∀ n : ℕ, (n : ℝ) * (a 1 - 1) ≤ a n := by
    intro n
    induction n with
    | zero => simp [a]
    | succ k ih =>
      have h := (abs_le.mp (ha_qadd k 1)).1
      push_cast; linarith
  have hu_bdd : BddBelow (Set.range (fun n : ℕ => u n / (n : ℝ))) := by
    refine ⟨min 0 (a 1 - 1), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · simp [hn]
    · have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
      have h1 : (a 1 - 1) ≤ u n / (n : ℝ) := by
        rw [le_div_iff₀ hnpos]
        have := ha_lower n
        simp only [u]; linarith
      exact le_trans (min_le_right _ _) h1
  let α : ℝ := hu_sub.lim
  have hlim_u : Tendsto (fun n : ℕ => u n / (n : ℝ)) atTop (𝓝 α) := hu_sub.tendsto_lim hu_bdd
  have hlim_a : Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 α) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 := hlim_u.sub h1
    rw [sub_zero] at h2
    refine h2.congr (fun n => ?_)
    simp only [u, add_div]
    ring
  refine ⟨α, hlim_a, ?_⟩
  intro q hq x
  -- Telescoping bound: |a (k * q) - k * ((F ^ q) x - x)| ≤ k
  have htel : ∀ k : ℕ, |a (k * q) - (k : ℝ) * ((F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x)| ≤ (k : ℝ) := by
    intro k
    induction k with
    | zero => simp [a]
    | succ m ih =>
      have hstep : a ((m + 1) * q) = (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) (a (m * q)) := by
        simp only [a]
        rw [show (((m + 1) * q : ℕ) : ℤ) = (q : ℤ) + ((m * q : ℕ) : ℤ) by push_cast; ring,
            zpow_add]
        rfl
      have hosc := homeo_disp_osc hF hper q (a (m * q)) x
      rw [hstep]
      have htri : (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) (a (m * q)) - ((m + 1 : ℕ) : ℝ) * ((F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x) =
          (((F ^ (q : ℤ) : ℝ ≃ₜ ℝ) (a (m * q)) - a (m * q)) - ((F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x)) +
          (a (m * q) - (m : ℝ) * ((F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x)) := by
        push_cast; ring
      rw [htri]
      calc |_ + _| ≤ |((F ^ (q : ℤ) : ℝ ≃ₜ ℝ) (a (m * q)) - a (m * q)) -
            ((F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x)| +
            |a (m * q) - (m : ℝ) * ((F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x)| := abs_add_le _ _
        _ ≤ 1 + (m : ℝ) := add_le_add hosc ih
        _ = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  have hsubseq : Tendsto (fun k : ℕ => a (k * q) / (k : ℝ)) atTop (𝓝 ((q : ℝ) * α)) := by
    have hmul : Tendsto (fun k : ℕ => k * q) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun i j hij => Nat.mul_le_mul_right q hij)
        (fun b => ⟨b, le_mul_of_one_le_right (Nat.zero_le b) hq⟩)
    have h1 := (hlim_a.comp hmul).const_mul (q : ℝ)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp only [Function.comp_apply, Nat.cast_mul]
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    field_simp
  have hbound_k : ∀ᶠ k : ℕ in atTop,
      |a (k * q) / (k : ℝ) - ((F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x)| ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have h1 := htel k
    rw [show a (k * q) / (k : ℝ) - ((F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x) =
      (a (k * q) - (k : ℝ) * ((F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x)) / (k : ℝ) by field_simp]
    rw [abs_div, abs_of_pos hkpos, div_le_one hkpos]
    exact h1
  have hlim_abs : Tendsto (fun k : ℕ => |a (k * q) / (k : ℝ) - ((F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x)|)
      atTop (𝓝 |(q : ℝ) * α - ((F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x)|) :=
    (hsubseq.sub tendsto_const_nhds).abs
  have hle := le_of_tendsto hlim_abs hbound_k
  rwa [abs_sub_comm] at hle

lemma rot_gt_of_disp_gt {F : ℝ ≃ₜ ℝ}
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) {α : ℝ}
    (hlim : Tendsto (fun n : ℕ => ((F ^ (n : ℤ) : ℝ ≃ₜ ℝ) 0) / (n : ℝ)) atTop (𝓝 α))
    (q : ℕ) (hq : 0 < q) (c : ℝ) (hgt : ∀ x : ℝ, c < (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x) :
    c < (q : ℝ) * α := by
  let d : ℝ → ℝ := fun x => (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x
  have hd_cont : Continuous d := (F ^ (q : ℤ) : ℝ ≃ₜ ℝ).continuous.sub continuous_id
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    hd_cont.continuousOn
  have hd_ge : ∀ x : ℝ, d x₀ ≤ d x := by
    intro x
    let m : ℤ := ⌊x⌋
    have hmem : x - m ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le x), by
      linarith [Int.lt_floor_add_one x]⟩
    have hper_d : d (x - m) = d x := by
      simp only [d]
      rw [show x - (m : ℝ) = x + (-m : ℤ) by push_cast; ring, homeo_zpow_add_int hper]
      push_cast; ring
    rw [← hper_d]
    exact hx₀ hmem
  have hiter : ∀ k : ℕ, (k : ℝ) * d x₀ ≤ (F ^ ((k * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have h1 : (F ^ (((m + 1) * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0 =
          (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) ((F ^ ((m * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0) := by
        rw [show (((m + 1) * q : ℕ) : ℤ) = (q : ℤ) + ((m * q : ℕ) : ℤ) by push_cast; ring,
            zpow_add]
        rfl
      rw [h1]
      have h2 : d x₀ ≤ (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) ((F ^ ((m * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0) -
          (F ^ ((m * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0 := hd_ge _
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  have hsubseq : Tendsto (fun k : ℕ => ((F ^ ((k * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0) / (k : ℝ))
      atTop (𝓝 ((q : ℝ) * α)) := by
    have hmul : Tendsto (fun k : ℕ => k * q) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun i j hij => Nat.mul_le_mul_right q hij)
        (fun b => ⟨b, le_mul_of_one_le_right (Nat.zero_le b) hq⟩)
    have h1 := (hlim.comp hmul).const_mul (q : ℝ)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp only [Function.comp_apply, Nat.cast_mul]
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    field_simp
  have hge_ev : ∀ᶠ k : ℕ in atTop, d x₀ ≤ ((F ^ ((k * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0) / (k : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [le_div_iff₀ hkpos, mul_comm (d x₀) (k : ℝ)]
    exact hiter k
  have hle : d x₀ ≤ (q : ℝ) * α := ge_of_tendsto hsubseq hge_ev
  exact lt_of_lt_of_le (hgt x₀) hle

lemma rot_lt_of_disp_lt {F : ℝ ≃ₜ ℝ}
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) {α : ℝ}
    (hlim : Tendsto (fun n : ℕ => ((F ^ (n : ℤ) : ℝ ≃ₜ ℝ) 0) / (n : ℝ)) atTop (𝓝 α))
    (q : ℕ) (hq : 0 < q) (c : ℝ) (hlt : ∀ x : ℝ, (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x < c) :
    (q : ℝ) * α < c := by
  let d : ℝ → ℝ := fun x => (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x
  have hd_cont : Continuous d := (F ^ (q : ℤ) : ℝ ≃ₜ ℝ).continuous.sub continuous_id
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    hd_cont.continuousOn
  have hd_le : ∀ x : ℝ, d x ≤ d x₀ := by
    intro x
    let m : ℤ := ⌊x⌋
    have hmem : x - m ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le x), by
      linarith [Int.lt_floor_add_one x]⟩
    have hper_d : d (x - m) = d x := by
      simp only [d]
      rw [show x - (m : ℝ) = x + (-m : ℤ) by push_cast; ring, homeo_zpow_add_int hper]
      push_cast; ring
    rw [← hper_d]
    exact hx₀ hmem
  have hiter : ∀ k : ℕ, (F ^ ((k * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0 ≤ (k : ℝ) * d x₀ := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have h1 : (F ^ (((m + 1) * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0 =
          (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) ((F ^ ((m * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0) := by
        rw [show (((m + 1) * q : ℕ) : ℤ) = (q : ℤ) + ((m * q : ℕ) : ℤ) by push_cast; ring,
            zpow_add]
        rfl
      rw [h1]
      have h2 : (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) ((F ^ ((m * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0) -
          (F ^ ((m * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0 ≤ d x₀ := hd_le _
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  have hsubseq : Tendsto (fun k : ℕ => ((F ^ ((k * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0) / (k : ℝ))
      atTop (𝓝 ((q : ℝ) * α)) := by
    have hmul : Tendsto (fun k : ℕ => k * q) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun i j hij => Nat.mul_le_mul_right q hij)
        (fun b => ⟨b, le_mul_of_one_le_right (Nat.zero_le b) hq⟩)
    have h1 := (hlim.comp hmul).const_mul (q : ℝ)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp only [Function.comp_apply, Nat.cast_mul]
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    field_simp
  have hle_ev : ∀ᶠ k : ℕ in atTop, ((F ^ ((k * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0) / (k : ℝ) ≤ d x₀ := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [div_le_iff₀ hkpos, mul_comm (d x₀) (k : ℝ)]
    exact hiter k
  have hge : (q : ℝ) * α ≤ d x₀ := le_of_tendsto hsubseq hle_ev
  exact lt_of_le_of_lt hge (hlt x₀)

lemma exists_fixed_of_rat_rot {F : ℝ ≃ₜ ℝ}
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) {α : ℝ}
    (hlim : Tendsto (fun n : ℕ => ((F ^ (n : ℤ) : ℝ ≃ₜ ℝ) 0) / (n : ℝ)) atTop (𝓝 α))
    (q : ℕ) (hq : 0 < q) (p_int : ℤ) (hrat : (q : ℝ) * α = p_int) :
    ∃ x₀ : ℝ, (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x₀ = x₀ + p_int := by
  by_contra hno
  push Not at hno
  let d : ℝ → ℝ := fun x => (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x - p_int
  have hd_cont : Continuous d :=
    ((F ^ (q : ℤ) : ℝ ≃ₜ ℝ).continuous.sub continuous_id).sub continuous_const
  have hd_ne : ∀ x : ℝ, d x ≠ 0 := fun x hx => hno x (by simp only [d] at hx; linarith)
  have hconn : IsPreconnected (Set.range d) := by rw [← Set.image_univ]; exact isPreconnected_univ.image d hd_cont.continuousOn
  rcases lt_or_gt_of_ne (hd_ne 0) with hneg | hpos
  · have hall_lt : ∀ x : ℝ, (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x < p_int := by
      intro x
      by_contra hge
      have hgt : 0 < d x := lt_of_le_of_ne (by simp only [d]; linarith) (Ne.symm (hd_ne x))
      have h0 := hconn.Icc_subset ⟨0, rfl⟩ ⟨x, rfl⟩ ⟨le_of_lt hneg, le_of_lt hgt⟩
      rcases h0 with ⟨z, hz⟩
      exact hd_ne z hz
    have := rot_lt_of_disp_lt hper hlim q hq p_int hall_lt
    linarith
  · have hall_gt : ∀ x : ℝ, (p_int : ℝ) < (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x := by
      intro x
      by_contra hle
      have hlt : d x < 0 := lt_of_le_of_ne (by simp only [d]; linarith) (hd_ne x)
      have h0 := hconn.Icc_subset ⟨x, rfl⟩ ⟨0, rfl⟩ ⟨le_of_lt hlt, le_of_lt hpos⟩
      rcases h0 with ⟨z, hz⟩
      exact hd_ne z hz
    have := rot_gt_of_disp_gt hper hlim q hq p_int hall_gt
    linarith

/-! #### Uncountability from constancy on a non-empty open arc -/

lemma pCov_Icc_surjective :
    Function.Surjective (fun t : Set.Icc (0 : ℝ) 1 => pCov t.1) := by
  intro z
  obtain ⟨x, rfl⟩ := pCov_surjective z
  refine ⟨⟨x - (⌊x⌋ : ℝ), sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩, ?_⟩
  change pCov (x - (⌊x⌋ : ℝ)) = pCov x
  rw [show x - (⌊x⌋ : ℝ) = x + (-⌊x⌋ : ℤ) by push_cast; ring, pCov_add_int]

lemma continuous_of_comp_pCov {f : Circle → Circle} {Φ : ℝ → ℝ}
    (hΦ : Continuous Φ) (hcomm : ∀ x : ℝ, f (pCov x) = pCov (Φ x)) :
    Continuous f := by
  let q : Set.Icc (0 : ℝ) 1 → Circle := fun t => pCov t.1
  have hq_cont : Continuous q := continuous_pCov.comp continuous_subtype_val
  have hq_quot : Topology.IsQuotientMap q :=
    (hq_cont.isClosedMap).isQuotientMap hq_cont pCov_Icc_surjective
  rw [hq_quot.continuous_iff]
  have heq : f ∘ q = fun t : Set.Icc (0 : ℝ) 1 => pCov (Φ t.1) := by
    funext t; exact hcomm t.1
  rw [heq]
  exact continuous_pCov.comp (hΦ.comp continuous_subtype_val)

/-- 1-periodic-shift bump homeomorphism lift supported on `(a, b) + ℤ` with parameter `c > 0`. -/
noncomputable def bumpLift (a b c : ℝ) (x : ℝ) : ℝ :=
  let k : ℤ := ⌊x - a⌋
  let t : ℝ := x - a - (k : ℝ)
  if t < b - a then a + (k : ℝ) + (b - a) * (t / (b - a)) ^ c else x

lemma bumpLift_add_int (a b c : ℝ) (x : ℝ) (m : ℤ) :
    bumpLift a b c (x + m) = bumpLift a b c x + m := by
  simp only [bumpLift]
  have hfl : ⌊x + (m : ℝ) - a⌋ = ⌊x - a⌋ + m := by
    rw [show x + (m : ℝ) - a = (x - a) + (m : ℝ) by ring, Int.floor_add_intCast]
  rw [hfl]
  have ht : x + (m : ℝ) - a - ((⌊x - a⌋ + m : ℤ) : ℝ) = x - a - (⌊x - a⌋ : ℝ) := by
    push_cast; ring
  rw [ht]
  split_ifs
  · push_cast; ring
  · ring

lemma continuous_bumpLift {a b c : ℝ} (hab : a < b) (hba : b - a ≤ 1) (hc : 0 < c) :
    Continuous (bumpLift a b c) := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have hseg1 : ∀ k : ℤ, ContinuousOn (bumpLift a b c) (Set.Icc (a + k) (b + k)) := by
    intro k
    let f1 : ℝ → ℝ := fun x => a + (k : ℝ) + (b - a) * ((x - a - (k : ℝ)) / (b - a)) ^ c
    have heq : Set.EqOn (bumpLift a b c) f1 (Set.Icc (a + k) (b + k)) := by
      intro x ⟨hx1, hx2⟩
      rcases eq_or_lt_of_le hx2 with rfl | hlt
      · simp only [bumpLift, f1]
        have hfl : ⌊b + (k : ℝ) - a⌋ = if b - a = 1 then k + 1 else k := by
          split_ifs with heq1
          · rw [show b + (k : ℝ) - a = ((k + 1 : ℤ) : ℝ) by push_cast; linarith, Int.floor_intCast]
          · rw [Int.floor_eq_iff]
            have hlt1 : b - a < 1 := lt_of_le_of_ne hba heq1
            constructor <;> linarith
        by_cases heq1 : b - a = 1
        · simp only [heq1, ite_true] at hfl
          rw [hfl]
          have ht0 : b + (k : ℝ) - a - ((k + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
          simp only [ht0, hL, ite_true]; rw [ zero_div, Real.zero_rpow (ne_of_gt hc)]
          have h1 : (b + (k : ℝ) - a - (k : ℝ)) / (b - a) = 1 := by
            rw [show b + (k : ℝ) - a - (k : ℝ) = b - a by ring, div_self (ne_of_gt hL)]
          rw [h1, Real.one_rpow]
          push_cast; linarith
        · simp only [heq1, ite_false] at hfl
          rw [hfl]
          have htb : b + (k : ℝ) - a - (k : ℝ) = b - a := by ring
          simp only [htb, lt_irrefl, ite_false]; rw [ div_self (ne_of_gt hL), Real.one_rpow]
          ring
      · have hfl : ⌊x - a⌋ = k := by
          rw [Int.floor_eq_iff]; constructor <;> linarith
        simp only [bumpLift, f1, hfl]
        simp only [show x - a - (k : ℝ) < b - a by linarith, ite_true]
    refine ContinuousOn.congr ?_ heq
    refine continuousOn_const.add (continuousOn_const.mul ?_)
    have hcont_inner : Continuous (fun x : ℝ => (x - a - (k : ℝ)) / (b - a)) :=
      ((continuous_id.sub continuous_const).sub continuous_const).div_const _
    exact (hcont_inner.rpow_const (fun _ => Or.inr (le_of_lt hc))).continuousOn
  have hseg2 : ∀ k : ℤ, ContinuousOn (bumpLift a b c) (Set.Icc (b + k) (a + ((k + 1 : ℤ) : ℝ))) := by
    intro k
    have heq : Set.EqOn (bumpLift a b c) id (Set.Icc (b + k) (a + ((k + 1 : ℤ) : ℝ))) := by
      intro x ⟨hx1, hx2⟩
      rcases eq_or_lt_of_le hx2 with rfl | hlt
      · simp only [bumpLift, id_eq]
        have hfl : ⌊a + ((k + 1 : ℤ) : ℝ) - a⌋ = k + 1 := by
          rw [add_sub_cancel_left, Int.floor_intCast]
        rw [hfl]
        have ht0 : a + ((k + 1 : ℤ) : ℝ) - a - ((k + 1 : ℤ) : ℝ) = 0 := by ring
        simp only [ht0, hL, ite_true]; rw [ zero_div, Real.zero_rpow (ne_of_gt hc)]
        ring
      · have hfl : ⌊x - a⌋ = k := by
          rw [Int.floor_eq_iff]; push_cast at hlt; constructor <;> linarith
        simp only [bumpLift, id_eq, hfl]
        simp only [show ¬ (x - a - (k : ℝ) < b - a) by linarith, ite_false]
    exact continuousOn_id.congr heq
  have hunit : ∀ k : ℤ, ContinuousOn (bumpLift a b c) (Set.Icc (a + k) (a + ((k + 1 : ℤ) : ℝ))) := by
    intro k
    have hunion : Set.Icc (a + (k : ℝ)) (a + ((k + 1 : ℤ) : ℝ)) =
        Set.Icc (a + (k : ℝ)) (b + (k : ℝ)) ∪ Set.Icc (b + (k : ℝ)) (a + ((k + 1 : ℤ) : ℝ)) := by
      ext y; simp only [mem_Icc, mem_union]
      push_cast
      constructor
      · rintro ⟨hl, hr⟩
        rcases le_total y (b + k) with hle | hge
        · exact Or.inl ⟨hl, hle⟩
        · exact Or.inr ⟨hge, hr⟩
      · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩) <;> exact ⟨by linarith, by linarith⟩
    rw [hunion]
    exact (hseg1 k).union_of_isClosed (hseg2 k) isClosed_Icc isClosed_Icc
  rw [continuous_iff_continuousAt]
  intro x₀
  let k : ℤ := ⌊x₀ - a⌋
  have htwo : ContinuousOn (bumpLift a b c)
      (Set.Icc (a + ((k - 1 : ℤ) : ℝ)) (a + ((k + 1 : ℤ) : ℝ))) := by
    have hunion : Set.Icc (a + ((k - 1 : ℤ) : ℝ)) (a + ((k + 1 : ℤ) : ℝ)) =
        Set.Icc (a + ((k - 1 : ℤ) : ℝ)) (a + (k : ℝ)) ∪
        Set.Icc (a + (k : ℝ)) (a + ((k + 1 : ℤ) : ℝ)) := by
      ext y; simp only [mem_Icc, mem_union]
      push_cast
      constructor
      · rintro ⟨hl, hr⟩
        rcases le_total y (a + k) with hle | hge
        · exact Or.inl ⟨hl, hle⟩
        · exact Or.inr ⟨hge, hr⟩
      · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩) <;> exact ⟨by linarith, by linarith⟩
    rw [hunion]
    have hprev : ContinuousOn (bumpLift a b c) (Set.Icc (a + ((k - 1 : ℤ) : ℝ)) (a + (k : ℝ))) := by
      simpa [show ((k - 1 : ℤ) + 1 : ℤ) = k by omega] using hunit (k - 1)
    exact hprev.union_of_isClosed (hunit k) isClosed_Icc isClosed_Icc
  have hmem : Set.Icc (a + ((k - 1 : ℤ) : ℝ)) (a + ((k + 1 : ℤ) : ℝ)) ∈ 𝓝 x₀ := by
    refine Icc_mem_nhds ?_ ?_
    · have := Int.floor_le (x₀ - a); push_cast; linarith
    · have := Int.lt_floor_add_one (x₀ - a); push_cast; linarith
  exact htwo.continuousAt hmem

lemma bumpLift_inv {a b c : ℝ} (hab : a < b) (hba : b - a ≤ 1) (hc : 0 < c) (x : ℝ) :
    bumpLift a b c⁻¹ (bumpLift a b c x) = x := by
  have hL : 0 < b - a := sub_pos.mpr hab
  let k : ℤ := ⌊x - a⌋
  let t : ℝ := x - a - (k : ℝ)
  have ht0 : 0 ≤ t := by simp only [t, k]; linarith [Int.floor_le (x - a)]
  have ht1 : t < 1 := by simp only [t, k]; linarith [Int.lt_floor_add_one (x - a)]
  simp only [bumpLift]
  change (let k' := ⌊(if t < b - a then a + (k : ℝ) + (b - a) * (t / (b - a)) ^ c else x) - a⌋;
    let t' := (if t < b - a then a + (k : ℝ) + (b - a) * (t / (b - a)) ^ c else x) - a - (k' : ℝ);
    if t' < b - a then a + (k' : ℝ) + (b - a) * (t' / (b - a)) ^ c⁻¹
    else (if t < b - a then a + (k : ℝ) + (b - a) * (t / (b - a)) ^ c else x)) = x
  by_cases hlt : t < b - a
  · simp only [hlt, ite_true]
    have hq0 : 0 ≤ t / (b - a) := div_nonneg ht0 (le_of_lt hL)
    have hq1 : t / (b - a) < 1 := (div_lt_one hL).mpr hlt
    have hrpow0 : 0 ≤ (t / (b - a)) ^ c := Real.rpow_nonneg hq0 c
    have hrpow1 : (t / (b - a)) ^ c < 1 := Real.rpow_lt_one hq0 hq1 hc
    let u : ℝ := (b - a) * (t / (b - a)) ^ c
    have hu0 : 0 ≤ u := mul_nonneg (le_of_lt hL) hrpow0
    have hu_lt : u < b - a := by nlinarith
    have hfl' : ⌊a + (k : ℝ) + u - a⌋ = k := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    have ht' : a + (k : ℝ) + u - a - (k : ℝ) = u := by ring
    rw [hfl', ht']
    simp only [hu_lt, ite_true]
    have hdiv : u / (b - a) = (t / (b - a)) ^ c := mul_div_cancel_left₀ _ (ne_of_gt hL)
    rw [hdiv, ← Real.rpow_mul hq0, mul_inv_cancel₀ (ne_of_gt hc), Real.rpow_one,
        mul_div_cancel₀ _ (ne_of_gt hL)]
    simp only [t]; ring
  · simp only [hlt, ite_false]
    change (if t < b - a then a + (k : ℝ) + (b - a) * (t / (b - a)) ^ c⁻¹ else x) = x
    simp only [hlt, ite_false]

lemma uncountable_inv_of_const_on_arc (g : C(Circle, ℝ)) {a b : ℝ}
    (hab : a < b) (hba : b - a ≤ 1)
    (hconst : ∀ x ∈ Set.Ioo a b, g (pCov x) = g (pCov ((a + b) / 2))) :
    ¬ Countable (InvarianceGroup g) := by
  have hL : 0 < b - a := sub_pos.mpr hab
  -- Construct a family of homeomorphisms indexed by r : ℝ with parameter c = exp r > 0
  let mkHomeo : ℝ → Circle ≃ₜ Circle := fun r =>
    let c : ℝ := Real.exp r
    have hc : 0 < c := Real.exp_pos r
    have hci : 0 < c⁻¹ := inv_pos.mpr hc
    let toF : Circle → Circle := fun z => pCov (bumpLift a b c (Classical.choose (pCov_surjective z)))
    let invF : Circle → Circle := fun z => pCov (bumpLift a b c⁻¹ (Classical.choose (pCov_surjective z)))
    have htoF_p : ∀ x : ℝ, toF (pCov x) = pCov (bumpLift a b c x) := by
      intro x
      simp only [toF]
      have hspec := Classical.choose_spec (pCov_surjective (pCov x))
      rcases (pCov_eq_iff _ _).mp hspec with ⟨m, hm⟩
      have hx' : Classical.choose (pCov_surjective (pCov x)) = x + (m : ℝ) := by linarith
      rw [hx', bumpLift_add_int, pCov_add_int]
    have hinvF_p : ∀ x : ℝ, invF (pCov x) = pCov (bumpLift a b c⁻¹ x) := by
      intro x
      simp only [invF]
      have hspec := Classical.choose_spec (pCov_surjective (pCov x))
      rcases (pCov_eq_iff _ _).mp hspec with ⟨m, hm⟩
      have hx' : Classical.choose (pCov_surjective (pCov x)) = x + (m : ℝ) := by linarith
      rw [hx', bumpLift_add_int, pCov_add_int]
    { toFun := toF
      invFun := invF
      left_inv := fun z => by
        obtain ⟨x, rfl⟩ := pCov_surjective z
        rw [htoF_p, hinvF_p, bumpLift_inv hab hba hc]
      right_inv := fun z => by
        obtain ⟨x, rfl⟩ := pCov_surjective z
        rw [hinvF_p, htoF_p]
        have h := bumpLift_inv hab hba hci x
        rw [inv_inv] at h
        rw [h]
      continuous_toFun := continuous_of_comp_pCov (continuous_bumpLift hab hba hc) htoF_p
      continuous_invFun := continuous_of_comp_pCov (continuous_bumpLift hab hba hci) hinvF_p }
  have hmk_p : ∀ (r x : ℝ), mkHomeo r (pCov x) = pCov (bumpLift a b (Real.exp r) x) := by
    intro r x
    change pCov (bumpLift a b (Real.exp r) (Classical.choose (pCov_surjective (pCov x)))) = _
    have hspec := Classical.choose_spec (pCov_surjective (pCov x))
    rcases (pCov_eq_iff _ _).mp hspec with ⟨m, hm⟩
    have hx' : Classical.choose (pCov_surjective (pCov x)) = x + (m : ℝ) := by linarith
    rw [hx', bumpLift_add_int, pCov_add_int]
  have hmk_mem : ∀ r : ℝ, mkHomeo r ∈ InvarianceGroup g := by
    intro r z
    obtain ⟨x, rfl⟩ := pCov_surjective z
    rw [hmk_p]
    let k : ℤ := ⌊x - a⌋
    let t : ℝ := x - a - (k : ℝ)
    have ht0 : 0 ≤ t := by simp only [t, k]; linarith [Int.floor_le (x - a)]
    by_cases hlt : t < b - a
    · rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
      · have hbx : bumpLift a b (Real.exp r) x = x := by
          simp only [bumpLift]
          change (if t < b - a then a + (k : ℝ) + (b - a) * (t / (b - a)) ^ Real.exp r else x) = x
          simp only [hlt, ite_true]; rw [← ht_zero, zero_div, Real.zero_rpow (ne_of_gt (Real.exp_pos r))]
          simp only [t] at ht_zero; linarith
        rw [hbx]
      · have hbx : bumpLift a b (Real.exp r) x =
            (a + (b - a) * (t / (b - a)) ^ Real.exp r) + (k : ℝ) := by
          simp only [bumpLift]
          change (if t < b - a then a + (k : ℝ) + (b - a) * (t / (b - a)) ^ Real.exp r else x) = _
          simp only [hlt, ite_true]; ring
        have hx_eq : x = (a + t) + (k : ℝ) := by simp only [t]; ring
        rw [hbx, pCov_add_int, hx_eq, pCov_add_int]
        have hq0 : 0 < t / (b - a) := div_pos ht_pos hL
        have hq1 : t / (b - a) < 1 := (div_lt_one hL).mpr hlt
        have hr0 : 0 < (t / (b - a)) ^ Real.exp r := Real.rpow_pos_of_pos hq0 _
        have hr1 : (t / (b - a)) ^ Real.exp r < 1 := Real.rpow_lt_one (le_of_lt hq0) hq1 (Real.exp_pos r)
        have hm1 : a + (b - a) * (t / (b - a)) ^ Real.exp r ∈ Set.Ioo a b :=
          ⟨by nlinarith, by nlinarith⟩
        have hm2 : a + t ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
        rw [hconst _ hm1, hconst _ hm2]
    · have hbx : bumpLift a b (Real.exp r) x = x := by
        simp only [bumpLift]
        change (if t < b - a then a + (k : ℝ) + (b - a) * (t / (b - a)) ^ Real.exp r else x) = x
        simp only [hlt, ite_false]
      rw [hbx]
  let emb : ℝ → InvarianceGroup g := fun r => ⟨mkHomeo r, hmk_mem r⟩
  have hemb_inj : Function.Injective emb := by
    intro r₁ r₂ hr
    have hmid := congrArg (fun u : InvarianceGroup g => (u : Circle ≃ₜ Circle) (pCov ((a + b) / 2))) hr
    simp only [emb] at hmid
    rw [hmk_p, hmk_p] at hmid
    have heval : ∀ r : ℝ, bumpLift a b (Real.exp r) ((a + b) / 2) =
        a + (b - a) * ((1 : ℝ) / 2) ^ Real.exp r := by
      intro r
      simp only [bumpLift]
      have hfl : ⌊(a + b) / 2 - a⌋ = 0 := by
        rw [Int.floor_eq_zero_iff]; constructor <;> linarith
      rw [hfl]
      have ht : (a + b) / 2 - a - ((0 : ℤ) : ℝ) = (b - a) / 2 := by push_cast; ring
      rw [ht]; simp only [show (b - a) / 2 < b - a by linarith, ite_true]
      have hdiv : (b - a) / 2 / (b - a) = 1 / 2 := by field_simp
      rw [hdiv]; push_cast; ring
    rw [heval r₁, heval r₂] at hmid
    rcases (pCov_eq_iff _ _).mp hmid with ⟨k, hk⟩
    have hr1_0 : 0 < ((1 : ℝ) / 2) ^ Real.exp r₁ := Real.rpow_pos_of_pos (by norm_num) _
    have hr1_1 : ((1 : ℝ) / 2) ^ Real.exp r₁ < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (Real.exp_pos r₁)
    have hr2_0 : 0 < ((1 : ℝ) / 2) ^ Real.exp r₂ := Real.rpow_pos_of_pos (by norm_num) _
    have hr2_1 : ((1 : ℝ) / 2) ^ Real.exp r₂ < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (Real.exp_pos r₂)
    have hk_lt1 : (k : ℝ) < 1 := by nlinarith
    have hk_gtm1 : -1 < (k : ℝ) := by nlinarith
    have hk0 : k = 0 := by
      have hi1 : k < 1 := by exact_mod_cast hk_lt1
      have hi2 : -1 < k := by exact_mod_cast hk_gtm1
      omega
    rw [hk0, Int.cast_zero] at hk
    have hrpow_eq : ((1 : ℝ) / 2) ^ Real.exp r₁ = ((1 : ℝ) / 2) ^ Real.exp r₂ := by nlinarith
    have hlog := congrArg Real.log hrpow_eq
    rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
    have hlog_ne : Real.log ((1 : ℝ) / 2) ≠ 0 := by
      have h1 : Real.log ((1 : ℝ) / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
      linarith
    have hexp_eq : Real.exp r₁ = Real.exp r₂ := mul_right_cancel₀ hlog_ne hlog
    exact Real.exp_injective hexp_eq
  intro hcount
  have hreal_count : Countable ℝ := Function.Injective.countable hemb_inj
  exact not_countable hreal_count


end Lemma53

end ScottishBook166
