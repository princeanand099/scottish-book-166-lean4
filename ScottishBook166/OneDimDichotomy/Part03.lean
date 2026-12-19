import ScottishBook166.OneDimDichotomy.Part02

open Set Filter Topology

namespace ScottishBook166

section Lemma53

/-! #### Case 1 (Rational rotation number) and Case 2 (Irrational rotation number) -/

lemma case_rational_rot (g : C(Circle, ℝ)) (s₀ : InvarianceGroup g)
    (hs₀_inf : ∀ n : ℕ, 0 < n → s₀ ^ n ≠ 1)
    {F : ℝ ≃ₜ ℝ} (hF : StrictMono F) (hper : ∀ x : ℝ, F (x + 1) = F x + 1)
    (hFp : ∀ x : ℝ, pCov (F x) = (s₀ : Circle ≃ₜ Circle) (pCov x))
    {α : ℝ} (hlim : Tendsto (fun n : ℕ => ((F ^ (n : ℤ) : ℝ ≃ₜ ℝ) 0) / (n : ℝ)) atTop (𝓝 α))
    (q : ℕ) (hq : 0 < q) (p_int : ℤ) (hrat : (q : ℝ) * α = p_int) :
    ¬ Countable (InvarianceGroup g) := by
  have hF_pow_p : ∀ (n : ℕ) (x : ℝ), pCov ((F ^ (n : ℤ) : ℝ ≃ₜ ℝ) x) =
      ((s₀ ^ n : InvarianceGroup g) : Circle ≃ₜ Circle) (pCov x) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Nat.cast_add, Nat.cast_one, zpow_add_one, pow_succ]
      change pCov ((F ^ (m : ℤ) : ℝ ≃ₜ ℝ) (F x)) =
        ((s₀ ^ m : InvarianceGroup g) : Circle ≃ₜ Circle) ((s₀ : Circle ≃ₜ Circle) (pCov x))
      rw [ih (F x), hFp x]
  obtain ⟨x₀, hx₀⟩ := exists_fixed_of_rat_rot hper hlim q hq p_int hrat
  let G : ℝ ≃ₜ ℝ := (F ^ (q : ℤ) : ℝ ≃ₜ ℝ).trans (Homeomorph.addRight (-(p_int : ℝ)))
  have hG_apply : ∀ x : ℝ, G x = (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - p_int := fun x => by
    simp [G, sub_eq_add_neg]
  have hG_mono : StrictMono G := by
    intro a b hab
    rw [hG_apply, hG_apply]
    linarith [homeo_zpow_strictMono hF (q : ℤ) hab]
  have hG_per : ∀ x : ℝ, G (x + 1) = G x + 1 := by
    intro x
    rw [hG_apply, hG_apply, show x + 1 = x + ((1 : ℤ) : ℝ) by simp, homeo_zpow_add_int hper]
    push_cast; ring
  have hG_fix0 : G x₀ = x₀ := by rw [hG_apply, hx₀]; ring
  have hG_fix1 : G (x₀ + 1) = x₀ + 1 := by rw [hG_per, hG_fix0]
  have hG_p : ∀ x : ℝ, pCov (G x) = ((s₀ ^ q : InvarianceGroup g) : Circle ≃ₜ Circle) (pCov x) := by
    intro x
    rw [hG_apply, show (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - (p_int : ℝ) =
      (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x + (-p_int : ℤ) by push_cast; ring, pCov_add_int, hF_pow_p]
  -- Since s₀ ^ q ≠ 1, find y₀ ∈ (x₀, x₀ + 1) with G y₀ ≠ y₀
  obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ : ∃ y₀ ∈ Set.Ioo x₀ (x₀ + 1), G y₀ ≠ y₀ := by
    have hne1 : ((s₀ ^ q : InvarianceGroup g) : Circle ≃ₜ Circle) ≠ 1 := by
      intro h1; exact hs₀_inf q hq (Subtype.ext h1)
    have hex : ∃ z : Circle, ((s₀ ^ q : InvarianceGroup g) : Circle ≃ₜ Circle) z ≠ z := by
      by_contra hall
      push Not at hall
      exact hne1 (Homeomorph.ext hall)
    rcases hex with ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := pCov_surjective z
    let m : ℤ := ⌊y - x₀⌋
    let y₀ : ℝ := y - (m : ℝ)
    have hy₀_ge : x₀ ≤ y₀ := by simp only [y₀, m]; linarith [Int.floor_le (y - x₀)]
    have hy₀_lt : y₀ < x₀ + 1 := by simp only [y₀, m]; linarith [Int.lt_floor_add_one (y - x₀)]
    have hpy₀ : pCov y₀ = pCov y := by
      simp only [y₀]
      rw [show y - (m : ℝ) = y + (-m : ℤ) by push_cast; ring, pCov_add_int]
    have hGy₀_ne : G y₀ ≠ y₀ := by
      intro heq
      apply hz
      rw [← hpy₀, ← hG_p, heq]
    have hy₀_gt : x₀ < y₀ := lt_of_le_of_ne hy₀_ge (fun heq => hGy₀_ne (by rw [← heq, hG_fix0]))
    exact ⟨y₀, ⟨hy₀_gt, hy₀_lt⟩, hGy₀_ne⟩
  -- Maximal fixed-point-free open interval (a, b) around y₀
  let S_left : Set ℝ := {x : ℝ | x ≤ y₀ ∧ G x = x}
  let S_right : Set ℝ := {x : ℝ | y₀ ≤ x ∧ G x = x}
  have hSl_ne : S_left.Nonempty := ⟨x₀, le_of_lt hy₀_mem.1, hG_fix0⟩
  have hSl_bdd : BddAbove S_left := ⟨y₀, fun _ hx => hx.1⟩
  have hSr_ne : S_right.Nonempty := ⟨x₀ + 1, le_of_lt hy₀_mem.2, hG_fix1⟩
  have hSr_bdd : BddBelow S_right := ⟨y₀, fun _ hx => hx.1⟩
  let a : ℝ := sSup S_left
  let b : ℝ := sInf S_right
  have ha_ge : x₀ ≤ a := le_csSup hSl_bdd ⟨le_of_lt hy₀_mem.1, hG_fix0⟩
  have ha_le : a ≤ y₀ := csSup_le hSl_ne (fun _ hx => hx.1)
  have hb_ge : y₀ ≤ b := le_csInf hSr_ne (fun _ hx => hx.1)
  have hb_le : b ≤ x₀ + 1 := csInf_le hSr_bdd ⟨le_of_lt hy₀_mem.2, hG_fix1⟩
  have hSl_closed : IsClosed S_left :=
    isClosed_le continuous_id continuous_const |>.inter (isClosed_eq G.continuous continuous_id)
  have hSr_closed : IsClosed S_right :=
    isClosed_le continuous_const continuous_id |>.inter (isClosed_eq G.continuous continuous_id)
  have ha_mem : a ∈ S_left := hSl_closed.csSup_mem hSl_ne hSl_bdd
  have hb_mem : b ∈ S_right := hSr_closed.csInf_mem hSr_ne hSr_bdd
  have hGa : G a = a := ha_mem.2
  have hGb : G b = b := hb_mem.2
  have ha_lt_y : a < y₀ := lt_of_le_of_ne ha_le (fun heq => hy₀_ne (by rw [← heq, hGa]))
  have hy_lt_b : y₀ < b := lt_of_le_of_ne hb_ge (fun heq => hy₀_ne (by rw [heq, hGb]))
  have hab : a < b := lt_trans ha_lt_y hy_lt_b
  have hba : b - a ≤ 1 := by linarith
  have hno_fix : ∀ x ∈ Set.Ioo a b, G x ≠ x := by
    intro x ⟨hax, hxb⟩ hGx
    rcases le_total x y₀ with hle | hge
    · have : x ≤ a := le_csSup hSl_bdd ⟨hle, hGx⟩
      linarith
    · have : b ≤ x := csInf_le hSr_bdd ⟨hge, hGx⟩
      linarith
  -- By IVT on (a, b), either ∀ x ∈ (a, b), x < G x or ∀ x ∈ (a, b), G x < x
  have hconn : IsPreconnected ((fun x => G x - x) '' Set.Ioo a b) :=
    isPreconnected_Ioo.image _ (G.continuous.sub continuous_id).continuousOn
  have hG_inv_g : ∀ (n : ℕ) (x : ℝ), g (pCov ((G^[n]) x)) = g (pCov x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', hG_p]
      have hmem := (s₀ ^ q).2 (pCov ((G^[m]) x))
      rw [hmem, ih]
  have hconst_val : ∀ x ∈ Set.Ioo a b, g (pCov x) = g (pCov ((a + b) / 2)) := by
    have hmid_mem : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne (hno_fix y₀ ⟨ha_lt_y, hy_lt_b⟩) with hlt_y | hgt_y
    · -- G x < x for all x ∈ (a, b), so G^[n] x → a
      have hall_lt : ∀ x ∈ Set.Ioo a b, G x < x := by
        intro x hx
        by_contra hge
        have hgt : x < G x := lt_of_le_of_ne (not_lt.mp hge) (Ne.symm (hno_fix x hx))
        have h0_mem : (0 : ℝ) ∈ ((fun w => G w - w) '' Set.Ioo a b) :=
          hconn.Icc_subset ⟨y₀, ⟨ha_lt_y, hy_lt_b⟩, rfl⟩ ⟨x, hx, rfl⟩
            ⟨by linarith, by linarith⟩
        rcases h0_mem with ⟨w, hw, hw0⟩
        exact hno_fix w hw (by linarith)
      have hconv_a : ∀ x ∈ Set.Ioo a b, g (pCov x) = g (pCov a) := by
        intro x hx
        have hmem_iter : ∀ n : ℕ, (G^[n]) x ∈ Set.Ioo a b := by
          intro n
          induction n with
          | zero => exact hx
          | succ m ih =>
            rw [Function.iterate_succ_apply']
            exact ⟨by rw [← hGa]; exact hG_mono ih.1, lt_trans (hall_lt _ ih) ih.2⟩
        have hanti : Antitone (fun n : ℕ => (G^[n]) x) :=
          antitone_nat_of_succ_le (fun n => by
            rw [Function.iterate_succ_apply']; exact le_of_lt (hall_lt _ (hmem_iter n)))
        have hbdd : BddBelow (Set.range (fun n : ℕ => (G^[n]) x)) := by
          refine ⟨a, ?_⟩; rintro _ ⟨n, rfl⟩; exact le_of_lt (hmem_iter n).1
        let L : ℝ := ⨅ n : ℕ, (G^[n]) x
        have hL : Tendsto (fun n : ℕ => (G^[n]) x) atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
        have hL_ge : a ≤ L := ge_of_tendsto hL (Eventually.of_forall fun n => le_of_lt (hmem_iter n).1)
        have hL_lt : L < b := lt_of_le_of_lt
          (le_of_tendsto hL (Eventually.of_forall fun n => by
            simpa using hanti (Nat.zero_le n))) hx.2
        have hGL : G L = L := by
          have h1 : Tendsto (fun n : ℕ => G ((G^[n]) x)) atTop (𝓝 (G L)) :=
            (G.continuous.tendsto L).comp hL
          have h2 : Tendsto (fun n : ℕ => (G^[n + 1]) x) atTop (𝓝 L) :=
            hL.comp (tendsto_add_atTop_nat 1)
          have h1' : (fun n : ℕ => G ((G^[n]) x)) = fun n => (G^[n + 1]) x := by
            ext n; rw [Function.iterate_succ_apply']
          rw [h1'] at h1
          exact tendsto_nhds_unique h1 h2
        have hLa : L = a := by
          by_contra hne
          exact hno_fix L ⟨lt_of_le_of_ne hL_ge (Ne.symm hne), hL_lt⟩ hGL
        rw [hLa] at hL
        have hg_lim : Tendsto (fun n : ℕ => g (pCov ((G^[n]) x))) atTop (𝓝 (g (pCov a))) :=
          ((g.continuous.comp continuous_pCov).tendsto a).comp hL
        have hg_const : Tendsto (fun n : ℕ => g (pCov ((G^[n]) x))) atTop (𝓝 (g (pCov x))) := by
          simp [hG_inv_g]
        exact tendsto_nhds_unique hg_const hg_lim
      intro x hx
      rw [hconv_a x hx, hconv_a _ hmid_mem]
    · -- x < G x for all x ∈ (a, b), so G^[n] x → b
      have hall_gt : ∀ x ∈ Set.Ioo a b, x < G x := by
        intro x hx
        by_contra hle
        have hlt : G x < x := lt_of_le_of_ne (not_lt.mp hle) (hno_fix x hx)
        have h0_mem : (0 : ℝ) ∈ ((fun w => G w - w) '' Set.Ioo a b) :=
          hconn.Icc_subset ⟨x, hx, rfl⟩ ⟨y₀, ⟨ha_lt_y, hy_lt_b⟩, rfl⟩
            ⟨by linarith, by linarith⟩
        rcases h0_mem with ⟨w, hw, hw0⟩
        exact hno_fix w hw (by linarith)
      have hconv_b : ∀ x ∈ Set.Ioo a b, g (pCov x) = g (pCov b) := by
        intro x hx
        have hmem_iter : ∀ n : ℕ, (G^[n]) x ∈ Set.Ioo a b := by
          intro n
          induction n with
          | zero => exact hx
          | succ m ih =>
            rw [Function.iterate_succ_apply']
            exact ⟨lt_trans ih.1 (hall_gt _ ih), by rw [← hGb]; exact hG_mono ih.2⟩
        have hmono : Monotone (fun n : ℕ => (G^[n]) x) :=
          monotone_nat_of_le_succ (fun n => by
            rw [Function.iterate_succ_apply']; exact le_of_lt (hall_gt _ (hmem_iter n)))
        have hbdd : BddAbove (Set.range (fun n : ℕ => (G^[n]) x)) := by
          refine ⟨b, ?_⟩; rintro _ ⟨n, rfl⟩; exact le_of_lt (hmem_iter n).2
        let L : ℝ := ⨆ n : ℕ, (G^[n]) x
        have hL : Tendsto (fun n : ℕ => (G^[n]) x) atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
        have hL_le : L ≤ b := le_of_tendsto hL (Eventually.of_forall fun n => le_of_lt (hmem_iter n).2)
        have hL_gt : a < L := lt_of_lt_of_le hx.1
          (ge_of_tendsto hL (Eventually.of_forall fun n => by
            simpa using hmono (Nat.zero_le n)))
        have hGL : G L = L := by
          have h1 : Tendsto (fun n : ℕ => G ((G^[n]) x)) atTop (𝓝 (G L)) :=
            (G.continuous.tendsto L).comp hL
          have h2 : Tendsto (fun n : ℕ => (G^[n + 1]) x) atTop (𝓝 L) :=
            hL.comp (tendsto_add_atTop_nat 1)
          have h1' : (fun n : ℕ => G ((G^[n]) x)) = fun n => (G^[n + 1]) x := by
            ext n; rw [Function.iterate_succ_apply']
          rw [h1'] at h1
          exact tendsto_nhds_unique h1 h2
        have hLb : L = b := by
          by_contra hne
          exact hno_fix L ⟨hL_gt, lt_of_le_of_ne hL_le hne⟩ hGL
        rw [hLb] at hL
        have hg_lim : Tendsto (fun n : ℕ => g (pCov ((G^[n]) x))) atTop (𝓝 (g (pCov b))) :=
          ((g.continuous.comp continuous_pCov).tendsto b).comp hL
        have hg_const : Tendsto (fun n : ℕ => g (pCov ((G^[n]) x))) atTop (𝓝 (g (pCov x))) := by
          simp [hG_inv_g]
        exact tendsto_nhds_unique hg_const hg_lim
      intro x hx
      rw [hconv_b x hx, hconv_b _ hmid_mem]
  exact uncountable_inv_of_const_on_arc g hab hba hconst_val

/-- Density of `ℤ·α + ℤ` in `ℝ` when `α` is irrational. -/
lemma dense_int_mul_add_int {α : ℝ}
    (hirr : ∀ (q : ℕ), 0 < q → ∀ (p_int : ℤ), (q : ℝ) * α ≠ p_int) :
    Dense {y : ℝ | ∃ k m : ℤ, y = (k : ℝ) * α + m} := by
  let H : AddSubgroup ℝ :=
    { carrier := {y : ℝ | ∃ k m : ℤ, y = (k : ℝ) * α + m}
      add_mem' := by
        rintro _ _ ⟨k₁, m₁, rfl⟩ ⟨k₂, m₂, rfl⟩
        exact ⟨k₁ + k₂, m₁ + m₂, by push_cast; ring⟩
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro _ ⟨k, m, rfl⟩
        exact ⟨-k, -m, by push_cast; ring⟩ }
  rcases H.dense_or_isCyclic with hdense | hcyc
  · exact hdense
  · exfalso
    rcases hcyc with ⟨⟨d, hd⟩, hgen⟩
    have h1_mem : (1 : ℝ) ∈ H := ⟨0, 1, by simp⟩
    have hα_mem : α ∈ H := ⟨1, 0, by simp⟩
    rcases hgen ⟨1, h1_mem⟩ with ⟨a, ha⟩
    rcases hgen ⟨α, hα_mem⟩ with ⟨b, hb⟩
    have ha_eq : (a : ℝ) * d = 1 := by
      have := congrArg Subtype.val ha; simpa [zsmul_eq_mul] using this
    have hb_eq : (b : ℝ) * d = α := by
      have := congrArg Subtype.val hb; simpa [zsmul_eq_mul] using this
    have ha_ne : a ≠ 0 := by
      intro h0; rw [h0, Int.cast_zero, zero_mul] at ha_eq; norm_num at ha_eq
    have hab_eq : (a : ℝ) * α = (b : ℝ) := by
      rw [← hb_eq]; calc (a : ℝ) * ((b : ℝ) * d) = (b : ℝ) * ((a : ℝ) * d) := by ring
        _ = (b : ℝ) := by rw [ha_eq, mul_one]
    have hq_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha_ne
    rcases Int.natAbs_eq a with hpos | hneg
    · have h1 : ((a.natAbs : ℕ) : ℝ) * α = (b : ℝ) := by
        have : (a : ℝ) = ((a.natAbs : ℕ) : ℝ) := by simpa using congrArg (Int.cast (R := ℝ)) hpos
        rw [← this, hab_eq]
      exact hirr a.natAbs hq_pos b h1
    · have h1 : ((a.natAbs : ℕ) : ℝ) * α = ((-b : ℤ) : ℝ) := by
        have : (a : ℝ) = -((a.natAbs : ℕ) : ℝ) := by simpa using congrArg (Int.cast (R := ℝ)) hneg
        rw [this] at hab_eq; push_cast; linarith
      exact hirr a.natAbs hq_pos (-b) h1

/-- A monotone function `ℝ → ℝ` with dense range is continuous. -/
lemma continuous_of_monotone_dense_range {q : ℝ → ℝ} (hq_mono : Monotone q)
    (hq_dense : Dense (Set.range q)) : Continuous q := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨y₁, hy₁_range, hy₁_mem⟩ := hq_dense.exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (by linarith : q x - ε < q x))
  obtain ⟨y₂, hy₂_range, hy₂_mem⟩ := hq_dense.exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (by linarith : q x < q x + ε))
  rcases hy₁_range with ⟨x₁, rfl⟩
  rcases hy₂_range with ⟨x₂, rfl⟩
  have hx₁_lt : x₁ < x := by
    by_contra hle; exact not_lt_of_ge (hq_mono (not_lt.mp hle)) hy₁_mem.2
  have hx_lt₂ : x < x₂ := by
    by_contra hle; exact not_lt_of_ge (hq_mono (not_lt.mp hle)) hy₂_mem.1
  let δ : ℝ := min (x - x₁) (x₂ - x)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hy1 : x₁ < y := by
    have := (abs_lt.mp hy).1
    have : δ ≤ x - x₁ := min_le_left _ _
    linarith
  have hy2 : y < x₂ := by
    have := (abs_lt.mp hy).2
    have : δ ≤ x₂ - x := min_le_right _ _
    linarith
  have hqy1 : q x₁ ≤ q y := hq_mono (le_of_lt hy1)
  have hqy2 : q y ≤ q x₂ := hq_mono (le_of_lt hy2)
  rw [abs_lt]
  exact ⟨by linarith [hy₁_mem.1], by linarith [hy₂_mem.2]⟩

lemma case_irrational_rot (g : C(Circle, ℝ)) (s₀ : InvarianceGroup g)
    {F : ℝ ≃ₜ ℝ} (hF : StrictMono F) (hper : ∀ x : ℝ, F (x + 1) = F x + 1)
    (hFp : ∀ x : ℝ, pCov (F x) = (s₀ : Circle ≃ₜ Circle) (pCov x))
    {α : ℝ} (hlim : Tendsto (fun n : ℕ => ((F ^ (n : ℤ) : ℝ ≃ₜ ℝ) 0) / (n : ℝ)) atTop (𝓝 α))
    (hirr : ∀ (q : ℕ), 0 < q → ∀ (p_int : ℤ), (q : ℝ) * α ≠ p_int) :
    ¬ Countable (InvarianceGroup g) := by
  have hF_zpow_p : ∀ (k : ℤ) (x : ℝ), pCov ((F ^ k : ℝ ≃ₜ ℝ) x) =
      ((s₀ ^ k : InvarianceGroup g) : Circle ≃ₜ Circle) (pCov x) := by
    have hFinv_p : ∀ x : ℝ, pCov ((F⁻¹ : ℝ ≃ₜ ℝ) x) =
        ((s₀⁻¹ : InvarianceGroup g) : Circle ≃ₜ Circle) (pCov x) := by
      intro x
      apply (s₀ : Circle ≃ₜ Circle).injective
      rw [← hFp]
      have h1 : F ((F⁻¹ : ℝ ≃ₜ ℝ) x) = x := by
        change (F * F⁻¹) x = x; rw [mul_inv_cancel]; rfl
      have h2 : (s₀ : Circle ≃ₜ Circle) (((s₀⁻¹ : InvarianceGroup g) : Circle ≃ₜ Circle) (pCov x)) =
          pCov x := by
        change ((s₀ * s₀⁻¹ : InvarianceGroup g) : Circle ≃ₜ Circle) (pCov x) = pCov x
        rw [mul_inv_cancel]; rfl
      rw [h1, h2]
    intro k
    induction k using Int.induction_on with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [zpow_add_one, zpow_add_one]
      change pCov ((F ^ (n : ℤ) : ℝ ≃ₜ ℝ) (F x)) =
        ((s₀ ^ (n : ℤ) : InvarianceGroup g) : Circle ≃ₜ Circle) ((s₀ : Circle ≃ₜ Circle) (pCov x))
      rw [ih (F x), hFp x]
    | pred n ih =>
      intro x
      rw [zpow_sub_one, zpow_sub_one]
      change pCov ((F ^ (-(n : ℤ)) : ℝ ≃ₜ ℝ) ((F⁻¹ : ℝ ≃ₜ ℝ) x)) =
        ((s₀ ^ (-(n : ℤ)) : InvarianceGroup g) : Circle ≃ₜ Circle)
          (((s₀⁻¹ : InvarianceGroup g) : Circle ≃ₜ Circle) (pCov x))
      rw [ih ((F⁻¹ : ℝ ≃ₜ ℝ) x), hFinv_p x]
  -- Key order lemma: (F^k 0) + m > 0 ↔ k*α + m > 0
  have hpos_iff : ∀ (k m : ℤ), 0 < (F ^ k : ℝ ≃ₜ ℝ) 0 + m ↔ 0 < (k : ℝ) * α + m := by
    -- First handle k > 0 (i.e. k = q : ℕ, 0 < q)
    have hnat : ∀ (q : ℕ), 0 < q → ∀ (m : ℤ),
        0 < (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) 0 + m ↔ 0 < (q : ℝ) * α + m := by
      intro q hq m
      have hno_eq : ∀ x : ℝ, (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x ≠ (-m : ℤ) := by
        intro x hEq
        have hfix : (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x = x + (-m : ℤ) := by linarith
        -- Then F^(n*q) x = x + n*(-m), forcing q*α = -m
        have hiter : ∀ n : ℕ, (F ^ ((n * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) x = x + (n : ℝ) * ((-m : ℤ) : ℝ) := by
          intro n
          induction n with
          | zero => simp
          | succ r ih =>
            have h1 : (F ^ (((r + 1) * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) x =
                (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) ((F ^ ((r * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) x) := by
              rw [show (((r + 1) * q : ℕ) : ℤ) = (q : ℤ) + ((r * q : ℕ) : ℤ) by push_cast; ring,
                  zpow_add]; rfl
            rw [h1, ih, show x + (r : ℝ) * ((-m : ℤ) : ℝ) = x + ((r * (-m) : ℤ) : ℝ) by push_cast; ring,
                homeo_zpow_add_int hper, hfix]
            push_cast; ring
        have hrat : (q : ℝ) * α = (-m : ℤ) := by
          have hsubseq : Tendsto (fun n : ℕ => ((F ^ ((n * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0) / (n : ℝ))
              atTop (𝓝 ((q : ℝ) * α)) := by
            have hmul : Tendsto (fun n : ℕ => n * q) atTop atTop :=
              tendsto_atTop_atTop_of_monotone (fun i j hij => Nat.mul_le_mul_right q hij)
                (fun b => ⟨b, le_mul_of_one_le_right (Nat.zero_le b) hq⟩)
            have h1 := (hlim.comp hmul).const_mul (q : ℝ)
            refine h1.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with n hn
            simp only [Function.comp_apply, Nat.cast_mul]
            have hq0 : (q : ℝ) ≠ 0 := by positivity
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            field_simp
          have hsubseq_x : Tendsto (fun n : ℕ => ((F ^ ((n * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) x - x) / (n : ℝ))
              atTop (𝓝 ((-m : ℤ) : ℝ)) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with n hn
            rw [hiter n, add_sub_cancel_left]
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            field_simp
          have hdiff : Tendsto (fun n : ℕ =>
              (((F ^ ((n * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0) - ((F ^ ((n * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) x - x)) / (n : ℝ))
              atTop (𝓝 0) := by
            refine squeeze_zero_norm' ?_ tendsto_one_div_atTop_nhds_zero_nat
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
            rw [Real.norm_eq_abs, abs_div, abs_of_pos hn0]
            apply div_le_div_of_nonneg_right _ (le_of_lt hn0)
            simpa using homeo_disp_osc hF hper ((n * q : ℕ) : ℤ) 0 x
          have hsub := hsubseq.sub hsubseq_x
          have heq_f : (fun n : ℕ => ((F ^ ((n * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0) / (n : ℝ) -
              ((F ^ ((n * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) x - x) / (n : ℝ)) =
              fun n : ℕ => (((F ^ ((n * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0) -
                ((F ^ ((n * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) x - x)) / (n : ℝ) := by
            ext n; ring
          rw [heq_f] at hsub
          have hzero := tendsto_nhds_unique hsub hdiff
          linarith
        exact hirr q hq (-m) hrat
      have hconn : IsPreconnected (Set.range (fun x : ℝ => (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x + m)) := by
        rw [← Set.image_univ]
        exact isPreconnected_univ.image _
          (((F ^ (q : ℤ) : ℝ ≃ₜ ℝ).continuous.sub continuous_id).add continuous_const).continuousOn
      have hne0 : ∀ x : ℝ, (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x + m ≠ 0 := fun x hx =>
        hno_eq x (by push_cast; linarith)
      constructor
      · intro hpos
        have hall : ∀ x : ℝ, (-m : ℝ) < (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x := by
          intro x
          by_contra hle
          have hlt : (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x + m < 0 :=
            lt_of_le_of_ne (by linarith) (hne0 x)
          have h0 := hconn.Icc_subset ⟨x, rfl⟩ ⟨0, rfl⟩ ⟨le_of_lt hlt, by simpa using le_of_lt hpos⟩
          rcases h0 with ⟨z, hz⟩
          exact hne0 z hz
        have := rot_gt_of_disp_gt hper hlim q hq (-m) hall
        linarith
      · intro hpos
        by_contra hle
        have hlt0 : (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) 0 - 0 + m < 0 :=
          lt_of_le_of_ne (by linarith) (hne0 0)
        have hall : ∀ x : ℝ, (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x < -m := by
          intro x
          by_contra hge
          have hgt : 0 < (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) x - x + m :=
            lt_of_le_of_ne (by linarith) (Ne.symm (hne0 x))
          have h0 := hconn.Icc_subset ⟨0, rfl⟩ ⟨x, rfl⟩ ⟨le_of_lt hlt0, le_of_lt hgt⟩
          rcases h0 with ⟨z, hz⟩
          exact hne0 z hz
        have := rot_lt_of_disp_lt hper hlim q hq (-m) hall
        linarith
    intro k m
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · -- k < 0: set q = (-k).toNat > 0
      let q : ℕ := (-k).toNat
      have hq_pos : 0 < q := by omega
      have hqk : (q : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have h1 : 0 < (F ^ k : ℝ ≃ₜ ℝ) 0 + m ↔ (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) 0 < (m : ℝ) := by
        have hmono := homeo_zpow_strictMono hF (q : ℤ)
        rw [← hmono.lt_iff_lt, homeo_zpow_add_int hper]
        have hcomp : (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) ((F ^ k : ℝ ≃ₜ ℝ) 0) = 0 := by
          change ((F ^ (q : ℤ) * F ^ k : ℝ ≃ₜ ℝ)) 0 = 0
          rw [← zpow_add, hqk, neg_add_cancel, zpow_zero]; rfl
        rw [hcomp]
        constructor <;> intro h <;> linarith
      rw [h1]
      have hne_F : (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) 0 + (-m : ℤ) ≠ 0 := by
        intro h0
        have := hnat q hq_pos (-m)
        -- If F^q 0 - m = 0, then F^q 0 + (-m) = 0, contradicting irrationality via hnat?
        -- Simpler: use hnat with -m and check directly:
        have hnot1 : ¬ (0 < (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) 0 + ((-m : ℤ) : ℝ)) := by linarith
        have hnot2 : ¬ (0 < (q : ℝ) * α + ((-m : ℤ) : ℝ)) := (this.not).mp hnot1
        -- Also F^q 0 = m implies F^(n*q) 0 = n*m, so q*α = m, contradicting hirr!
        have hfix : (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) 0 = (m : ℝ) := by push_cast at h0; linarith
        have hiter : ∀ n : ℕ, (F ^ ((n * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0 = (n : ℝ) * (m : ℝ) := by
          intro n
          induction n with
          | zero => simp
          | succ r ih =>
            have hstep : (F ^ (((r + 1) * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0 =
                (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) ((F ^ ((r * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0) := by
              rw [show (((r + 1) * q : ℕ) : ℤ) = (q : ℤ) + ((r * q : ℕ) : ℤ) by push_cast; ring,
                  zpow_add]; rfl
            rw [hstep, ih, show (r : ℝ) * (m : ℝ) = 0 + ((r * m : ℤ) : ℝ) by push_cast; ring,
                homeo_zpow_add_int hper, hfix]
            push_cast; ring
        have hsubseq : Tendsto (fun n : ℕ => ((F ^ ((n * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0) / (n : ℝ))
            atTop (𝓝 ((q : ℝ) * α)) := by
          have hmul : Tendsto (fun n : ℕ => n * q) atTop atTop :=
            tendsto_atTop_atTop_of_monotone (fun i j hij => Nat.mul_le_mul_right q hij)
              (fun b => ⟨b, le_mul_of_one_le_right (Nat.zero_le b) hq_pos⟩)
          have hc := (hlim.comp hmul).const_mul (q : ℝ)
          refine hc.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          simp only [Function.comp_apply, Nat.cast_mul]
          have hq0 : (q : ℝ) ≠ 0 := by positivity
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp
        have hsubseq2 : Tendsto (fun n : ℕ => ((F ^ ((n * q : ℕ) : ℤ) : ℝ ≃ₜ ℝ) 0) / (n : ℝ))
            atTop (𝓝 (m : ℝ)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          rw [hiter n]
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp
        exact hirr q hq_pos m (tendsto_nhds_unique hsubseq hsubseq2)
      have hne_α : (q : ℝ) * α + ((-m : ℤ) : ℝ) ≠ 0 := by
        intro h0; exact hirr q hq_pos m (by push_cast at h0; linarith)
      have h2 := hnat q hq_pos (-m)
      have hqk_real : (q : ℝ) = -(k : ℝ) := by exact_mod_cast hqk
      constructor
      · intro hlt
        have hnot : ¬ (0 < (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) 0 + ((-m : ℤ) : ℝ)) := by push_cast; linarith
        have hnotα : ¬ (0 < (q : ℝ) * α + ((-m : ℤ) : ℝ)) := (h2.not).mp hnot
        have hltα : (q : ℝ) * α + ((-m : ℤ) : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hnotα) hne_α
        rw [hqk_real] at hltα; push_cast at hltα; linarith
      · intro hpos
        have hnotα : ¬ (0 < (q : ℝ) * α + ((-m : ℤ) : ℝ)) := by
          rw [hqk_real]; push_cast; linarith
        have hnot : ¬ (0 < (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) 0 + ((-m : ℤ) : ℝ)) := (h2.not).mpr hnotα
        have hltF : (F ^ (q : ℤ) : ℝ ≃ₜ ℝ) 0 + ((-m : ℤ) : ℝ) < 0 :=
          lt_of_le_of_ne (not_lt.mp hnot) hne_F
        push_cast at hltF; linarith
    · simp
    · let q : ℕ := k.toNat
      have hq_pos : 0 < q := by omega
      have hqk : (q : ℤ) = k := Int.toNat_of_nonneg (by omega)
      rw [← hqk]; push_cast
      exact hnat q hq_pos m
  -- Order equivalence between orbit points and ℤ·α + ℤ
  have hord : ∀ (k₁ k₂ m₁ m₂ : ℤ),
      (F ^ k₁ : ℝ ≃ₜ ℝ) 0 + m₁ < (F ^ k₂ : ℝ ≃ₜ ℝ) 0 + m₂ ↔
        (k₁ : ℝ) * α + m₁ < (k₂ : ℝ) * α + m₂ := by
    intro k₁ k₂ m₁ m₂
    have hmono := homeo_zpow_strictMono hF (-k₁)
    rw [← hmono.lt_iff_lt, homeo_zpow_add_int hper, homeo_zpow_add_int hper]
    have h1 : (F ^ (-k₁) : ℝ ≃ₜ ℝ) ((F ^ k₁ : ℝ ≃ₜ ℝ) 0) = 0 := by
      change ((F ^ (-k₁) * F ^ k₁ : ℝ ≃ₜ ℝ)) 0 = 0
      rw [← zpow_add, neg_add_cancel, zpow_zero]; rfl
    have h2 : (F ^ (-k₁) : ℝ ≃ₜ ℝ) ((F ^ k₂ : ℝ ≃ₜ ℝ) 0) = (F ^ (k₂ - k₁) : ℝ ≃ₜ ℝ) 0 := by
      change ((F ^ (-k₁) * F ^ k₂ : ℝ ≃ₜ ℝ)) 0 = _
      rw [← zpow_add, neg_add_eq_sub]
    rw [h1, h2]
    have h3 : (0 : ℝ) + (m₁ : ℝ) < (F ^ (k₂ - k₁) : ℝ ≃ₜ ℝ) 0 + (m₂ : ℝ) ↔
        0 < (F ^ (k₂ - k₁) : ℝ ≃ₜ ℝ) 0 + ((m₂ - m₁ : ℤ) : ℝ) := by
      push_cast; constructor <;> intro h <;> linarith
    rw [h3, hpos_iff]
    push_cast; constructor <;> intro h <;> linarith
  -- Define semiconjugacy lift q_lift
  let S : ℝ → Set ℝ := fun x => {y : ℝ | ∃ k m : ℤ, x < (F ^ k : ℝ ≃ₜ ℝ) 0 + m ∧ y = (k : ℝ) * α + m}
  have hS_ne : ∀ x : ℝ, (S x).Nonempty := fun x =>
    ⟨(⌈x⌉ + 1 : ℤ), 0, ⌈x⌉ + 1, by simp; linarith [Int.le_ceil x], by simp⟩
  have hS_bdd : ∀ x : ℝ, BddBelow (S x) := by
    intro x
    refine ⟨(⌊x⌋ - 1 : ℤ), ?_⟩
    rintro y ⟨k, m, hlt, rfl⟩
    have h0 : (F ^ (0 : ℤ) : ℝ ≃ₜ ℝ) 0 + ((⌊x⌋ - 1 : ℤ) : ℝ) < (F ^ k : ℝ ≃ₜ ℝ) 0 + (m : ℝ) := by
      simp only [zpow_zero, Homeomorph.one_apply, zero_add]
      push_cast; linarith [Int.floor_le x]
    have h1 := (hord 0 k (⌊x⌋ - 1) m).mp h0
    simp only [Int.cast_zero, zero_mul, zero_add] at h1
    exact le_of_lt h1
  let q_lift : ℝ → ℝ := fun x => sInf (S x)
  have hq_mono : Monotone q_lift := by
    intro x₁ x₂ hx
    apply csInf_le_csInf (hS_bdd x₁) (hS_ne x₂)
    rintro y ⟨k, m, hlt, rfl⟩
    exact ⟨k, m, lt_of_le_of_lt hx hlt, rfl⟩
  have hq_add_one : ∀ x : ℝ, q_lift (x + 1) = q_lift x + 1 := by
    intro x
    have hset : S (x + 1) = (fun y => y + 1) '' S x := by
      ext y; constructor
      · rintro ⟨k, m, hlt, rfl⟩
        refine ⟨(k : ℝ) * α + ((m - 1 : ℤ) : ℝ), ⟨k, m - 1, ?_, rfl⟩, ?_⟩
        · push_cast; linarith
        · push_cast; ring
      · rintro ⟨_, ⟨k, m, hlt, rfl⟩, rfl⟩
        exact ⟨k, m + 1, by push_cast; linarith, by push_cast; ring⟩
    simp only [q_lift, hset]
    apply le_antisymm
    · have h1 : sInf ((fun y => y + 1) '' S x) - 1 ≤ sInf (S x) := by
        apply le_csInf (hS_ne x)
        intro y hy
        have hle : sInf ((fun y => y + 1) '' S x) ≤ y + 1 := by
          apply csInf_le
          · rcases hS_bdd x with ⟨b, hb⟩; exact ⟨b + 1, by rintro _ ⟨w, hw, rfl⟩; linarith [hb hw]⟩
          · exact ⟨y, hy, rfl⟩
        linarith
      linarith
    · apply le_csInf ((hS_ne x).image _)
      rintro _ ⟨y, hy, rfl⟩
      linarith [csInf_le (hS_bdd x) hy]
  have hq_F : ∀ x : ℝ, q_lift (F x) = q_lift x + α := by
    intro x
    have hset : S (F x) = (fun y => y + α) '' S x := by
      ext y; constructor
      · rintro ⟨k, m, hlt, rfl⟩
        refine ⟨((k - 1 : ℤ) : ℝ) * α + m, ⟨k - 1, m, ?_, rfl⟩, ?_⟩
        · rw [← hF.lt_iff_lt, homeo_add_int_of_add_one hper]
          have h1 : F ((F ^ (k - 1) : ℝ ≃ₜ ℝ) 0) = (F ^ k : ℝ ≃ₜ ℝ) 0 := by
            change ((F * F ^ (k - 1) : ℝ ≃ₜ ℝ)) 0 = _
            rw [← zpow_one_add, add_sub_cancel]
          rw [h1]; exact hlt
        · push_cast; ring
      · rintro ⟨_, ⟨k, m, hlt, rfl⟩, rfl⟩
        refine ⟨k + 1, m, ?_, by push_cast; ring⟩
        have h1 := hF hlt
        rw [homeo_add_int_of_add_one hper] at h1
        have h2 : F ((F ^ k : ℝ ≃ₜ ℝ) 0) = (F ^ (k + 1) : ℝ ≃ₜ ℝ) 0 := by
          change ((F * F ^ k : ℝ ≃ₜ ℝ)) 0 = _
          rw [← zpow_one_add, add_comm 1 k]
        rw [h2] at h1; exact h1
    simp only [q_lift, hset]
    apply le_antisymm
    · have h1 : sInf ((fun y => y + α) '' S x) - α ≤ sInf (S x) := by
        apply le_csInf (hS_ne x)
        intro y hy
        have hle : sInf ((fun y => y + α) '' S x) ≤ y + α := by
          apply csInf_le
          · rcases hS_bdd x with ⟨b, hb⟩; exact ⟨b + α, by rintro _ ⟨w, hw, rfl⟩; linarith [hb hw]⟩
          · exact ⟨y, hy, rfl⟩
        linarith
      linarith
    · apply le_csInf ((hS_ne x).image _)
      rintro _ ⟨y, hy, rfl⟩
      linarith [csInf_le (hS_bdd x) hy]
  have hq_zpow_add_int : ∀ (k m : ℤ) (x : ℝ),
      q_lift ((F ^ k : ℝ ≃ₜ ℝ) x + m) = q_lift x + (k : ℝ) * α + m := by
    have hq_add_int : ∀ (m : ℤ) (x : ℝ), q_lift (x + m) = q_lift x + m := by
      intro m
      induction m using Int.induction_on with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [show x + ((n + 1 : ℤ) : ℝ) = (x + ((n : ℤ) : ℝ)) + 1 by push_cast; ring, hq_add_one, ih]
        push_cast; ring
      | pred n ih =>
        intro x
        have h1 := hq_add_one (x + ((-(n : ℤ) - 1 : ℤ) : ℝ))
        rw [show x + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring,
            ih] at h1
        push_cast at h1 ⊢; linarith
    have hq_Finv : ∀ x : ℝ, q_lift ((F⁻¹ : ℝ ≃ₜ ℝ) x) = q_lift x - α := by
      intro x
      have h1 := hq_F ((F⁻¹ : ℝ ≃ₜ ℝ) x)
      have h2 : F ((F⁻¹ : ℝ ≃ₜ ℝ) x) = x := by
        change (F * F⁻¹) x = x; rw [mul_inv_cancel]; rfl
      rw [h2] at h1; linarith
    have hq_zpow : ∀ (k : ℤ) (x : ℝ), q_lift ((F ^ k : ℝ ≃ₜ ℝ) x) = q_lift x + (k : ℝ) * α := by
      intro k
      induction k using Int.induction_on with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [zpow_add_one]
        change q_lift ((F ^ (n : ℤ) : ℝ ≃ₜ ℝ) (F x)) = _
        rw [ih (F x), hq_F]
        push_cast; ring
      | pred n ih =>
        intro x
        rw [zpow_sub_one]
        change q_lift ((F ^ (-(n : ℤ)) : ℝ ≃ₜ ℝ) ((F⁻¹ : ℝ ≃ₜ ℝ) x)) = _
        rw [ih ((F⁻¹ : ℝ ≃ₜ ℝ) x), hq_Finv]
        push_cast; ring
    intro k m x
    rw [hq_add_int, hq_zpow]
  -- Evaluate q_lift on orbit points to show dense range
  have hdense := dense_int_mul_add_int hirr
  have hq_orbit : ∀ (k m : ℤ), q_lift ((F ^ k : ℝ ≃ₜ ℝ) 0 + m) = (k : ℝ) * α + m := by
    intro k m
    apply le_antisymm
    · rw [le_iff_forall_pos_lt_add]
      intro ε hε
      obtain ⟨y, ⟨k', m', rfl⟩, hy_mem⟩ := hdense.exists_mem_open isOpen_Ioo
        (nonempty_Ioo.mpr (by linarith : (k : ℝ) * α + m < (k : ℝ) * α + m + ε))
      have hlt : (F ^ k : ℝ ≃ₜ ℝ) 0 + m < (F ^ k' : ℝ ≃ₜ ℝ) 0 + m' := (hord k k' m m').mpr hy_mem.1
      have hle : q_lift ((F ^ k : ℝ ≃ₜ ℝ) 0 + m) ≤ (k' : ℝ) * α + m' :=
        csInf_le (hS_bdd _) ⟨k', m', hlt, rfl⟩
      linarith [hy_mem.2]
    · apply le_csInf (hS_ne _)
      rintro y ⟨k', m', hlt, rfl⟩
      exact le_of_lt ((hord k k' m m').mp hlt)
  have hq_dense_range : Dense (Set.range q_lift) := by
    refine hdense.mono ?_
    rintro y ⟨k, m, rfl⟩
    exact ⟨(F ^ k : ℝ ≃ₜ ℝ) 0 + m, hq_orbit k m⟩
  have hq_cont : Continuous q_lift := continuous_of_monotone_dense_range hq_mono hq_dense_range
  have hq_surj : Function.Surjective q_lift := by
    intro y
    let m : ℤ := ⌈y - q_lift 0⌉
    let n : ℤ := ⌊y - q_lift 0⌋
    have hlo : q_lift (n : ℝ) ≤ y := by
      have h1 := hq_zpow_add_int 0 n 0
      simp only [zpow_zero, Homeomorph.one_apply, zero_add, Int.cast_zero, zero_mul, add_zero] at h1
      rw [h1]; linarith [Int.floor_le (y - q_lift 0)]
    have hhi : y ≤ q_lift (m : ℝ) := by
      have h1 := hq_zpow_add_int 0 m 0
      simp only [zpow_zero, Homeomorph.one_apply, zero_add, Int.cast_zero, zero_mul, add_zero] at h1
      rw [h1]; linarith [Int.le_ceil (y - q_lift 0)]
    have hconn : IsPreconnected (Set.range q_lift) := by
      rw [← Set.image_univ]; exact isPreconnected_univ.image _ hq_cont.continuousOn
    exact hconn.Icc_subset ⟨(n : ℝ), rfl⟩ ⟨(m : ℝ), rfl⟩ ⟨hlo, hhi⟩
  -- Pick y₀ ∈ ℝ whose fiber q_lift⁻¹ {y₀} is a singleton {x₀}
  let Bad : Set ℝ := {y : ℝ | ∃ a b : ℝ, a < b ∧ q_lift a = y ∧ q_lift b = y}
  have hBad_count : Bad.Countable := by
    have hinj : ∃ f : Bad → ℚ, Function.Injective f := by
      let pick : Bad → ℚ := fun y =>
        let a := Classical.choose y.2
        let b := Classical.choose (Classical.choose_spec y.2)
        have hab : a < b := (Classical.choose_spec (Classical.choose_spec y.2)).1
        Classical.choose (exists_rat_btwn hab)
      refine ⟨pick, ?_⟩
      intro y₁ y₂ heq
      have hval : ∀ y : Bad, q_lift (pick y : ℝ) = y.1 := by
        intro y
        let a := Classical.choose y.2
        let b := Classical.choose (Classical.choose_spec y.2)
        have hspec := Classical.choose_spec (Classical.choose_spec y.2)
        have hrat := Classical.choose_spec (exists_rat_btwn hspec.1)
        have h1 : y.1 ≤ q_lift (pick y : ℝ) := by
          rw [← hspec.2.1]; exact hq_mono (le_of_lt hrat.1)
        have h2 : q_lift (pick y : ℝ) ≤ y.1 := by
          rw [← hspec.2.2]; exact hq_mono (le_of_lt hrat.2)
        exact le_antisymm h2 h1
      apply Subtype.ext
      rw [← hval y₁, ← hval y₂, heq]
    rcases hinj with ⟨f, hf⟩
    exact (Function.Injective.countable hf).to_set
  obtain ⟨y₀, hy₀_not⟩ : ∃ y₀ : ℝ, y₀ ∉ Bad := by
    by_contra hall
    push Not at hall
    have huniv : Bad = Set.univ := Set.eq_univ_of_forall hall
    rw [huniv] at hBad_count
    exact not_countable (countable_univ_iff.mp hBad_count)
  obtain ⟨x₀, hx₀⟩ := hq_surj y₀
  have hfiber : ∀ w : ℝ, q_lift w = y₀ → w = x₀ := by
    intro w hw
    rcases lt_trichotomy w x₀ with hlt | rfl | hgt
    · exfalso; exact hy₀_not ⟨w, x₀, hlt, hw, hx₀⟩
    · rfl
    · exfalso; exact hy₀_not ⟨x₀, w, hgt, hx₀, hw⟩
  -- Show g (pCov x) = g (pCov x₀) for ALL x : ℝ
  have hg_const : ∀ x : ℝ, g (pCov x) = g (pCov x₀) := by
    intro x
    have hex_seq : ∀ n : ℕ, ∃ k m : ℤ,
        |(q_lift x + (k : ℝ) * α + m) - y₀| < 1 / ((n : ℝ) + 1) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨y, ⟨k, m, rfl⟩, hy_mem⟩ := hdense.exists_mem_open isOpen_Ioo
        (nonempty_Ioo.mpr (by linarith : y₀ - q_lift x - 1 / ((n : ℝ) + 1) <
          y₀ - q_lift x + 1 / ((n : ℝ) + 1)))
      refine ⟨k, m, ?_⟩
      rw [abs_lt]; constructor <;> linarith [hy_mem.1, hy_mem.2]
    let kSeq : ℕ → ℤ := fun n => Classical.choose (hex_seq n)
    let mSeq : ℕ → ℤ := fun n => Classical.choose (Classical.choose_spec (hex_seq n))
    have hkm : ∀ n : ℕ, |(q_lift x + (kSeq n : ℝ) * α + mSeq n) - y₀| < 1 / ((n : ℝ) + 1) :=
      fun n => Classical.choose_spec (Classical.choose_spec (hex_seq n))
    let zSeq : ℕ → ℝ := fun n => (F ^ (kSeq n) : ℝ ≃ₜ ℝ) x + mSeq n
    have hqz : ∀ n : ℕ, q_lift (zSeq n) = q_lift x + (kSeq n : ℝ) * α + mSeq n :=
      fun n => hq_zpow_add_int (kSeq n) (mSeq n) x
    have hqz_tendsto : Tendsto (fun n : ℕ => q_lift (zSeq n)) atTop (𝓝 y₀) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [Real.dist_eq, hqz n]
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) < ε := by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos]
        have h2 := (div_lt_iff₀ hε).mp hN
        have h3 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      exact lt_trans (hkm n) h1
    have hz_in : ∀ n : ℕ, zSeq (n + 1) ∈ Set.Icc (x₀ - 1) (x₀ + 1) := by
      intro n
      have hlt : |q_lift (zSeq (n + 1)) - y₀| < 1 := by
        rw [hqz (n + 1)]
        refine lt_of_lt_of_le (hkm (n + 1)) ?_
        rw [div_le_one (by positivity)]; push_cast; linarith
      have hq_lo : q_lift (x₀ - 1) < q_lift (zSeq (n + 1)) := by
        have h1 : q_lift (x₀ - 1) = y₀ - 1 := by
          have := hq_add_one (x₀ - 1); rw [sub_add_cancel, hx₀] at this; linarith
        rw [h1]; linarith [(abs_lt.mp hlt).1]
      have hq_hi : q_lift (zSeq (n + 1)) < q_lift (x₀ + 1) := by
        rw [hq_add_one, hx₀]; linarith [(abs_lt.mp hlt).2]
      refine ⟨?_, ?_⟩
      · by_contra hgt; exact not_lt_of_ge (hq_mono (le_of_lt (not_le.mp hgt))) hq_lo
      · by_contra hgt; exact not_lt_of_ge (hq_mono (le_of_lt (not_le.mp hgt))) hq_hi
    obtain ⟨w, _, φ, hφ_mono, hw_lim⟩ := isCompact_Icc.tendsto_subseq hz_in
    have hqw : q_lift w = y₀ := by
      have h1 : Tendsto (fun n : ℕ => q_lift (zSeq (φ n + 1))) atTop (𝓝 (q_lift w)) :=
        (hq_cont.tendsto w).comp hw_lim
      have h2 : Tendsto (fun n : ℕ => q_lift (zSeq (φ n + 1))) atTop (𝓝 y₀) :=
        hqz_tendsto.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
      exact tendsto_nhds_unique h1 h2
    have hwx₀ : w = x₀ := hfiber w hqw
    rw [hwx₀] at hw_lim
    have hg_lim : Tendsto (fun n : ℕ => g (pCov (zSeq (φ n + 1)))) atTop (𝓝 (g (pCov x₀))) :=
      ((g.continuous.comp continuous_pCov).tendsto x₀).comp hw_lim
    have hg_eq : ∀ n : ℕ, g (pCov (zSeq n)) = g (pCov x) := by
      intro n
      simp only [zSeq, pCov_add_int, hF_zpow_p]
      exact (s₀ ^ (kSeq n)).2 (pCov x)
    have hg_const_lim : Tendsto (fun n : ℕ => g (pCov (zSeq (φ n + 1)))) atTop (𝓝 (g (pCov x))) := by
      simp [hg_eq]
    exact tendsto_nhds_unique hg_const_lim hg_lim
  exact uncountable_inv_of_const_on_arc g (a := 0) (b := 1 / 2) (by norm_num) (by norm_num)
    (fun x _ => by rw [hg_const x, hg_const ((0 + 1 / 2) / 2)])

lemma dihedral0_countable : Countable (DihedralGroup 0) := by
  let f : DihedralGroup 0 → ℤ ⊕ ℤ
    | DihedralGroup.r k => Sum.inl k
    | DihedralGroup.sr k => Sum.inr k
  have hf : Function.Injective f := by
    intro a b hab
    rcases a with i | i <;> rcases b with j | j <;> simp [f] at hab
    · exact congrArg DihedralGroup.r (Sum.inl.inj hab)
    · exact congrArg DihedralGroup.sr (Sum.inr.inj hab)
  exact Function.Injective.countable hf

/-- **Lemma 5.3**: No continuous function on `Circle` has invariance group isomorphic to `D_∞`. -/
theorem lemma_5_3 (g : C(Circle, ℝ)) :
    ¬ Nonempty (InvarianceGroup g ≃* DihedralGroup 0) := by
  rintro ⟨e⟩
  have hcount : Countable (InvarianceGroup g) := by
    have : Countable (DihedralGroup 0) := dihedral0_countable
    exact Function.Injective.countable e.injective
  let t : InvarianceGroup g := e.symm (DihedralGroup.r 1)
  let s₀ : InvarianceGroup g := t * t
  have hs₀_inf : ∀ n : ℕ, 0 < n → s₀ ^ n ≠ 1 := by
    intro n hn h1
    have he1 : e (s₀ ^ n) = 1 := by rw [h1, map_one]
    have hes₀ : e s₀ = DihedralGroup.r 2 := by
      simp only [s₀, t, map_mul, MulEquiv.apply_symm_apply, DihedralGroup.r_mul_r]
      rfl
    rw [map_pow, hes₀] at he1
    have hpow : ∀ m : ℕ, (DihedralGroup.r (2 : ZMod 0)) ^ m = DihedralGroup.r ((2 * m : ℕ) : ZMod 0) := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ, ih, DihedralGroup.r_mul_r]
        congr 1
    rw [hpow n] at he1
    have h0 : ((2 * n : ℕ) : ZMod 0) = 0 := DihedralGroup.r.inj he1
    have h0' : (2 * n : ℤ) = 0 := h0
    omega
  obtain ⟨F, hF, hper, hFp⟩ := exists_strictMono_lift_sq (t : Circle ≃ₜ Circle)
  have hFp' : ∀ x : ℝ, pCov (F x) = (s₀ : Circle ≃ₜ Circle) (pCov x) := hFp
  obtain ⟨α, hlim, _⟩ := exists_rot_num hF hper
  by_cases hrat : ∃ (q : ℕ), 0 < q ∧ ∃ (p_int : ℤ), (q : ℝ) * α = p_int
  · rcases hrat with ⟨q, hq, p_int, hqp⟩
    exact case_rational_rot g s₀ hs₀_inf hF hper hFp' hlim q hq p_int hqp hcount
  · push Not at hrat
    exact case_irrational_rot g s₀ hF hper hFp' hlim hrat hcount

end Lemma53

/-- **Theorem 1.2(b)** (Complete 1D Dichotomy):
For `(M, N) = (ℝ, S¹)`, `InvarianceGroup circleMaxNegSin ≃* (ℝ ≃ₜ ℝ)`,
`InvarianceGroup realSin ≃* DihedralGroup 0`, and no `g : C(Circle, ℝ)` has
`InvarianceGroup g ≃* DihedralGroup 0`. -/
theorem theorem_1_2_b_proved :
    Nonempty (InvarianceGroup circleMaxNegSin ≃* (ℝ ≃ₜ ℝ)) ∧
    Nonempty (InvarianceGroup realSin ≃* DihedralGroup 0) ∧
    (∀ g : C(Circle, ℝ), ¬ Nonempty (InvarianceGroup g ≃* DihedralGroup 0)) :=
  ⟨prop_5_1, prop_5_2, lemma_5_3⟩

end ScottishBook166
