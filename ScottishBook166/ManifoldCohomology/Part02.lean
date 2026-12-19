import ScottishBook166.ManifoldCohomology.Part01

open scoped unitInterval

namespace ScottishBook166

/-! ### Section 3: Cohomology of `(D^n, S^{n-1})` and `S^n` -/

section BallAndSphereCohomology

/-- Shorthand for `EuclideanSpace ℝ (Fin n)`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The unit closed ball `D^n = Metric.closedBall (0 : Euc n) 1`. -/
abbrev ClosedBallEuc (n : ℕ) : Set (Euc n) := Metric.closedBall (0 : Euc n) 1

/-- The boundary sphere `S^{n-1}` viewed as a closed subset of `D^n`. -/
abbrev SphereInBall (n : ℕ) : Set ↥(ClosedBallEuc n) :=
  (Subtype.val : ↥(ClosedBallEuc n) → Euc n) ⁻¹' Metric.sphere (0 : Euc n) 1

lemma isClosed_sphereInBall (n : ℕ) : IsClosed (SphereInBall n) :=
  Metric.isClosed_sphere.preimage continuous_subtype_val

instance instCompactSpaceClosedBallEuc (n : ℕ) : CompactSpace ↥(ClosedBallEuc n) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc n) 1)

instance instConnectedSpaceClosedBallEuc (n : ℕ) : ConnectedSpace ↥(ClosedBallEuc n) := by
  have hconv : Convex ℝ (ClosedBallEuc n) := convex_closedBall (0 : Euc n) 1
  have hne : (ClosedBallEuc n).Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  exact Subtype.connectedSpace ⟨hne, hconv.isPreconnected⟩

/-- `D^n` is contractible to `0`, so `H̄^k(D^n) = 0` for all `k ≥ 1`. -/
lemma AS_cohom_closedBall_subsingleton (n k : ℕ) (hk : 1 ≤ k) :
    Subsingleton (AS_Cohom ↥(ClosedBallEuc n) k) := by
  let x₀ : ↥(ClosedBallEuc n) := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let H : ↥(ClosedBallEuc n) × I → ↥(ClosedBallEuc n) := fun p =>
    ⟨(1 - (p.2 : ℝ)) • p.1.1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by
        have := p.2.2.2; linarith)]
      have h1 : 1 - (p.2 : ℝ) ≤ 1 := by have := p.2.2.1; linarith
      have h2 : ‖p.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
      nlinarith [norm_nonneg p.1.1]⟩
  have hH : Continuous H := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp continuous_fst)
  exact AS_cohom_zero_of_contractible x₀ H hH
    (fun x => by apply Subtype.ext; simp [H])
    (fun x => by apply Subtype.ext; simp [H, x₀])
    k hk

/-- Relative cohomology modulo `∅` is canonically isomorphic to absolute cohomology. -/
noncomputable def AS_relCohom_empty_equiv (X : Type*) [TopologicalSpace X] (k : ℕ) :
    AS_RelCohom X ∅ k ≃ₗ[ZMod 2] AS_Cohom X k := by
  refine LinearEquiv.ofBijective (AS_RelToAbs X ∅ k) ?_
  refine CochainComplexZ2.Hom.mapCohomology_bijective_of_bijective (AS_RelInclCochain X ∅) ?_ k
  intro m
  constructor
  · exact Subtype.val_injective
  · intro c
    refine ⟨⟨c, ?_⟩, rfl⟩
    change (AS_RestrictCochain X ∅).f m c = 0
    induction c using Submodule.Quotient.induction_on with | H φ =>
    change (Submodule.Quotient.mk (AS_FuncPullback (Subtype.val : ↥(∅ : Set X) → X) m φ) :
      AS_Cochain ↥(∅ : Set X) m) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨{Set.univ}, by simp, by simp, fun _ _ x _ => (x 0).2.elim⟩

/-- Helper: a linear map between `ZMod 2`-modules that is bijective yields a `LinearEquiv`. -/
noncomputable def linearEquivOfBijective {M N : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [AddCommGroup N] [Module (ZMod 2) N] (f : M →ₗ[ZMod 2] N) (hf : Function.Bijective f) :
    M ≃ₗ[ZMod 2] N :=
  LinearEquiv.ofBijective f hf

/-- A homeomorphism `e : X ≃ₜ Y` induces a linear equivalence `AS_Cohom Y k ≃ₗ[ZMod 2] AS_Cohom X k`. -/
noncomputable def AS_Map_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (k : ℕ) : AS_Cohom Y k ≃ₗ[ZMod 2] AS_Cohom X k :=
  LinearEquiv.ofLinearMap (AS_Map e e.continuous k) (AS_Map e.symm e.symm.continuous k)
    (by
      rw [← AS_Map_comp]
      have h : (e.symm ∘ e : X → X) = id := funext (fun x => e.symm_apply_apply x)
      convert AS_Map_id X k)
    (by
      rw [← AS_Map_comp]
      have h : (e ∘ e.symm : Y → Y) = id := funext (fun y => e.apply_symm_apply y)
      convert AS_Map_id Y k)

/-- A homeomorphism of pairs induces a linear equivalence on relative cohomology. -/
noncomputable def AS_RelMap_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (hAB : e '' A = B) (k : ℕ) :
    AS_RelCohom Y B k ≃ₗ[ZMod 2] AS_RelCohom X A k := by
  have h1 : e '' A ⊆ B := hAB.subset
  have h2 : e.symm '' B ⊆ A := by
    rw [← hAB]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    simpa using ha
  refine LinearEquiv.ofLinearMap (AS_RelMap e e.continuous h1 k) (AS_RelMap e.symm e.symm.continuous h2 k) ?_ ?_
  · rw [← AS_RelMap_comp]
    have h : (e.symm ∘ e : X → X) = id := funext (fun x => e.symm_apply_apply x)
    have heq : AS_RelMap (A := A) (B := A) (e.symm ∘ e) (e.symm.continuous.comp e.continuous) (by rintro _ ⟨a, ha, rfl⟩; exact h2 ⟨e a, h1 ⟨a, ha, rfl⟩, rfl⟩) k =
        AS_RelMap (A := A) (B := A) (id : X → X) continuous_id (by simp) k := by
      apply LinearMap.ext; intro c
      induction c using Submodule.Quotient.induction_on with | H c =>
      rcases c with ⟨⟨c, hc'⟩, hc⟩
      induction c using Submodule.Quotient.induction_on with | H φ =>
      change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk (AS_FuncPullback (e.symm ∘ e) k φ), _⟩, _⟩ :
        AS_RelCohom X A k) = _
      simp only [h]; rfl
    rw [heq, AS_RelMap_id]
  · rw [← AS_RelMap_comp]
    have h : (e ∘ e.symm : Y → Y) = id := funext (fun y => e.apply_symm_apply y)
    have heq : AS_RelMap (A := B) (B := B) (e ∘ e.symm) (e.continuous.comp e.symm.continuous) (by rintro _ ⟨b, hb, rfl⟩; exact h1 ⟨e.symm b, h2 ⟨b, hb, rfl⟩, rfl⟩) k =
        AS_RelMap (A := B) (B := B) (id : Y → Y) continuous_id (by simp) k := by
      apply LinearMap.ext; intro c
      induction c using Submodule.Quotient.induction_on with | H c =>
      rcases c with ⟨⟨c, hc'⟩, hc⟩
      induction c using Submodule.Quotient.induction_on with | H φ =>
      change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk (AS_FuncPullback (e ∘ e.symm) k φ), _⟩, _⟩ :
        AS_RelCohom Y B k) = _
      simp only [h]; rfl
    rw [heq, AS_RelMap_id]

/-- Base case `n = 0`: `H̄^0(D^0, ∅) ≃ₗ ZMod 2` and `H̄^k(D^0, ∅) = 0` for `k ≥ 1`. -/
lemma AS_relCohom_closedBall_sphere_zero :
    Nonempty (AS_RelCohom ↥(ClosedBallEuc 0) (SphereInBall 0) 0 ≃ₗ[ZMod 2] ZMod 2) ∧
    ∀ k ≠ 0, Subsingleton (AS_RelCohom ↥(ClosedBallEuc 0) (SphereInBall 0) k) := by
  have hemp : SphereInBall 0 = ∅ := by
    ext x
    simp only [SphereInBall, Set.mem_preimage, Metric.mem_sphere, dist_zero_right,
      Set.mem_empty_iff_false, iff_false]
    have hx0 : x.1 = 0 := Subsingleton.elim _ _
    rw [hx0, norm_zero]
    norm_num
  rw [hemp]
  constructor
  · exact ⟨(AS_relCohom_empty_equiv ↥(ClosedBallEuc 0) 0).trans
      (AS_cohom_zero_equiv_of_connected ⟨0, Metric.mem_closedBall_self zero_le_one⟩)⟩
  · intro k hk
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hsub := AS_cohom_closedBall_subsingleton 0 k hk1
    exact (AS_relCohom_empty_equiv ↥(ClosedBallEuc 0) k).toEquiv.subsingleton

/-- Base case `n = 1`: `H̄^1(D^1, S^0) ≃ₗ ZMod 2` and `H̄^k(D^1, S^0) = 0` for `k ≠ 1`. -/
lemma AS_relCohom_closedBall_sphere_one :
    Nonempty (AS_RelCohom ↥(ClosedBallEuc 1) (SphereInBall 1) 1 ≃ₗ[ZMod 2] ZMod 2) ∧
    ∀ k ≠ 1, Subsingleton (AS_RelCohom ↥(ClosedBallEuc 1) (SphereInBall 1) k) := by
  let p_pos : ↥(SphereInBall 1) :=
    ⟨⟨WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)), by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      simp⟩, by
      rw [SphereInBall, Set.mem_preimage, Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simp⟩
  let p_neg : ↥(SphereInBall 1) :=
    ⟨⟨WithLp.toLp 2 (fun _ : Fin 1 => (-1 : ℝ)), by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      simp⟩, by
      rw [SphereInBall, Set.mem_preimage, Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simp⟩
  have hS0_two : ∀ x : ↥(SphereInBall 1), x = p_pos ∨ x = p_neg := by
    intro x
    have hnorm : ‖x.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    rw [EuclideanSpace.norm_eq] at hnorm
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hnorm
    have hsq : (x.1.1 0) ^ 2 = 1 := by
      have := congrArg (fun t => t ^ 2) hnorm
      rw [Real.sq_sqrt (sq_nonneg _), one_pow] at this
      exact this
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · left
      apply Subtype.ext; apply Subtype.ext; ext i
      fin_cases i; exact h1
    · right
      apply Subtype.ext; apply Subtype.ext; ext i
      fin_cases i; exact hm1
  have hp_ne : p_pos ≠ p_neg := by
    intro h
    have h0 := congrArg (fun z : ↥(SphereInBall 1) => z.1.1 0) h
    norm_num [p_pos, p_neg] at h0
  -- S^0 is a 2-point discrete space, hence satisfies HasFiniteClopenRefinement
  have hS0_zero_dim : HasFiniteClopenRefinement ↥(SphereInBall 1) := by
    intro 𝒰 _ hcov
    have hp1 : p_pos ∈ ⋃₀ 𝒰 := by rw [hcov]; trivial
    have hp2 : p_neg ∈ ⋃₀ 𝒰 := by rw [hcov]; trivial
    rcases hp1 with ⟨U₁, hU₁, hp1U⟩
    rcases hp2 with ⟨U₂, hU₂, hp2U⟩
    have hcl1 : IsClopen ({p_pos} : Set ↥(SphereInBall 1)) := by
      refine ⟨isClosed_singleton, ?_⟩
      have heq : ({p_pos} : Set ↥(SphereInBall 1)) = ({p_neg} : Set ↥(SphereInBall 1))ᶜ := by
        ext z; simp only [Set.mem_singleton_iff, Set.mem_compl_iff]
        rcases hS0_two z with rfl | rfl
        · simp [hp_ne]
        · simp [hp_ne.symm]
      rw [heq]; exact isClosed_singleton.isOpen_compl
    have hcl2 : IsClopen ({p_neg} : Set ↥(SphereInBall 1)) := by
      refine ⟨isClosed_singleton, ?_⟩
      have heq : ({p_neg} : Set ↥(SphereInBall 1)) = ({p_pos} : Set ↥(SphereInBall 1))ᶜ := by
        ext z; simp only [Set.mem_singleton_iff, Set.mem_compl_iff]
        rcases hS0_two z with rfl | rfl
        · simp [hp_ne]
        · simp [hp_ne.symm]
      rw [heq]; exact isClosed_singleton.isOpen_compl
    refine ⟨{{p_pos}, {p_neg}}, ?_, ?_, ?_, ?_⟩
    · intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl <;> assumption
    · ext z
      simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop,
        Set.mem_univ, iff_true]
      rcases hS0_two z with rfl | rfl
      · exact ⟨{p_pos}, Or.inl rfl, rfl⟩
      · exact ⟨{p_neg}, Or.inr rfl, rfl⟩
    · intro C₁ hC₁ C₂ hC₂ hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hC₁ hC₂
      rcases hC₁ with rfl | rfl <;> rcases hC₂ with rfl | rfl
      · exact absurd rfl hne
      · exact Set.disjoint_singleton.mpr hp_ne
      · exact Set.disjoint_singleton.mpr hp_ne.symm
      · exact absurd rfl hne
    · intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · exact ⟨U₁, hU₁, Set.singleton_subset_iff.mpr hp1U⟩
      · exact ⟨U₂, hU₂, Set.singleton_subset_iff.mpr hp2U⟩
  -- Evaluation map on H^0(S^0): c ↦ f(p_pos) + f(p_neg)
  let evalDiffFunc : AS_Func ↥(SphereInBall 1) 0 →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun f => f (fun _ => p_pos) + f (fun _ => p_neg)
      map_add' := fun _ _ => by simp only [Pi.add_apply]; abel
      map_smul' := fun r f => by simp only [Pi.smul_apply, smul_eq_mul, mul_add]; rfl }
  have hevalDiff_lz : ∀ f ∈ LocallyZeroSubmodule ↥(SphereInBall 1) 0, evalDiffFunc f = 0 := by
    rintro f ⟨𝒰, _, hcov, hzero⟩
    have h1 : p_pos ∈ ⋃₀ 𝒰 := by rw [hcov]; trivial
    have h2 : p_neg ∈ ⋃₀ 𝒰 := by rw [hcov]; trivial
    rcases h1 with ⟨U₁, hU₁, hp1⟩
    rcases h2 with ⟨U₂, hU₂, hp2⟩
    show f (fun _ => p_pos) + f (fun _ => p_neg) = 0
    rw [hzero U₁ hU₁ (fun _ => p_pos) (fun _ => hp1),
        hzero U₂ hU₂ (fun _ => p_neg) (fun _ => hp2), add_zero]
  let evalDiffCohom : AS_Cohom ↥(SphereInBall 1) 0 →ₗ[ZMod 2] ZMod 2 :=
    Submodule.liftQ ((AS_Complex ↥(SphereInBall 1)).coboundaries 0)
      ((Submodule.liftQ (LocallyZeroSubmodule ↥(SphereInBall 1) 0) evalDiffFunc hevalDiff_lz).comp
        ((AS_Complex ↥(SphereInBall 1)).cocycles 0).subtype)
      (by intro c hc; simp only [CochainComplexZ2.coboundaries, Submodule.mem_bot] at hc; simp [hc])
  -- Check ker(evalDiffCohom) = range(AS_AbsToSub D^1 S^0 0) = ker(AS_Connecting D^1 S^0 0)
  have hker_eval : ∀ c : AS_Cohom ↥(SphereInBall 1) 0,
      evalDiffCohom c = 0 ↔ AS_Connecting ↥(ClosedBallEuc 1) (SphereInBall 1) 0 c = 0 := by
    intro c
    rw [AS_Pair_exact_sub_conn ↥(ClosedBallEuc 1) (SphereInBall 1) 0 c]
    constructor
    · intro h0
      induction c using Submodule.Quotient.induction_on with | H c =>
      rcases c with ⟨c, hc⟩
      induction c using Submodule.Quotient.induction_on with | H f =>
      have hfp : f (fun _ => p_pos) = f (fun _ => p_neg) := by
        have hsum : f (fun _ => p_pos) + f (fun _ => p_neg) = 0 := h0
        calc
          f (fun _ => p_pos) = f (fun _ => p_pos) + (f (fun _ => p_neg) + f (fun _ => p_neg)) := by
            rw [CharTwo.add_self_eq_zero, add_zero]
          _ = (f (fun _ => p_pos) + f (fun _ => p_neg)) + f (fun _ => p_neg) := by rw [add_assoc]
          _ = f (fun _ => p_neg) := by rw [hsum, zero_add]
      let g : AS_Func ↥(ClosedBallEuc 1) 0 := fun _ => f (fun _ => p_pos)
      have hdg : (AS_Complex ↥(ClosedBallEuc 1)).d 0 (Submodule.Quotient.mk g) = 0 := by
        change Submodule.Quotient.mk (AS_Coboundary ↥(ClosedBallEuc 1) 0 g) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨{Set.univ}, by simp, by simp, fun _ _ x _ => ?_⟩
        rw [AS_Coboundary_apply, Fin.sum_univ_two]
        exact CharTwo.add_self_eq_zero _
      refine ⟨(AS_Complex ↥(ClosedBallEuc 1)).mkClass 0 (Submodule.Quotient.mk g) hdg, ?_⟩
      have hfun : AS_FuncPullback (Subtype.val : ↥(SphereInBall 1) → ↥(ClosedBallEuc 1)) 0 g = f := by
        ext t
        have ht : t = fun _ => t 0 := by ext j; fin_cases j; rfl
        rw [ht]
        change f (fun _ => p_pos) = f (fun _ => t 0)
        rcases hS0_two (t 0) with h1 | h2
        · rw [h1]
        · rw [h2, hfp]
      change (Submodule.Quotient.mk ⟨Submodule.Quotient.mk (AS_FuncPullback _ 0 g), _⟩ :
        AS_Cohom ↥(SphereInBall 1) 0) = Submodule.Quotient.mk ⟨Submodule.Quotient.mk f, hc⟩
      simp only [hfun]
    · rintro ⟨u, rfl⟩
      -- u ∈ H^0(D^1) is constant since D^1 is connected
      let eD1 := AS_cohom_zero_equiv_of_connected (⟨0, Metric.mem_closedBall_self zero_le_one⟩ : ↥(ClosedBallEuc 1))
      have hu_eq : u = eD1.symm (eD1 u) := (eD1.symm_apply_apply u).symm
      rw [hu_eq]
      exact CharTwo.add_self_eq_zero (eD1 u)
  -- Construct a witness in H^0(S^0) with evalDiffCohom = 1
  have hsurj_eval : Function.Surjective evalDiffCohom := by
    classical
    let ind : AS_Func ↥(SphereInBall 1) 0 := fun x => if x 0 = p_pos then 1 else 0
    have hind_coc : (AS_Complex ↥(SphereInBall 1)).d 0 (Submodule.Quotient.mk ind) = 0 := by
      change Submodule.Quotient.mk (AS_Coboundary ↥(SphereInBall 1) 0 ind) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have hcl1 : IsOpen ({p_pos} : Set ↥(SphereInBall 1)) := by
        have heq : ({p_pos} : Set ↥(SphereInBall 1)) = ({p_neg} : Set ↥(SphereInBall 1))ᶜ := by
          ext z; simp only [Set.mem_singleton_iff, Set.mem_compl_iff]
          rcases hS0_two z with rfl | rfl <;> simp [hp_ne, hp_ne.symm]
        rw [heq]; exact isClosed_singleton.isOpen_compl
      have hcl2 : IsOpen ({p_neg} : Set ↥(SphereInBall 1)) := by
        have heq : ({p_neg} : Set ↥(SphereInBall 1)) = ({p_pos} : Set ↥(SphereInBall 1))ᶜ := by
          ext z; simp only [Set.mem_singleton_iff, Set.mem_compl_iff]
          rcases hS0_two z with rfl | rfl <;> simp [hp_ne, hp_ne.symm]
        rw [heq]; exact isClosed_singleton.isOpen_compl
      refine ⟨{{p_pos}, {p_neg}}, ?_, ?_, ?_⟩
      · rintro U (rfl | rfl) <;> assumption
      · ext z
        simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        rcases hS0_two z with rfl | rfl
        · exact ⟨{p_pos}, Or.inl rfl, rfl⟩
        · exact ⟨{p_neg}, Or.inr rfl, rfl⟩
      · rintro U (rfl | rfl) x hx
        · rw [AS_Coboundary_apply, Fin.sum_univ_two]
          have h0 : (x ∘ (0 : Fin 2).succAbove) 0 = p_pos := hx _
          have h1 : (x ∘ (1 : Fin 2).succAbove) 0 = p_pos := hx _
          simp only [ind, h0, h1, ↓reduceIte]
          exact CharTwo.add_self_eq_zero 1
        · rw [AS_Coboundary_apply, Fin.sum_univ_two]
          have h0 : (x ∘ (0 : Fin 2).succAbove) 0 = p_neg := hx _
          have h1 : (x ∘ (1 : Fin 2).succAbove) 0 = p_neg := hx _
          simp only [ind, h0, h1, hp_ne.symm, ↓reduceIte, add_zero]
    let c₁ : AS_Cohom ↥(SphereInBall 1) 0 :=
      (AS_Complex ↥(SphereInBall 1)).mkClass 0 (Submodule.Quotient.mk ind) hind_coc
    have hc₁ : evalDiffCohom c₁ = 1 := by
      show (if p_pos = p_pos then (1 : ZMod 2) else 0) + (if p_neg = p_pos then 1 else 0) = 1
      simp [hp_ne.symm]
    intro r
    exact ⟨r • c₁, by rw [map_smul, hc₁, smul_eq_mul, mul_one]⟩
  -- Connecting map ∂_0 : H^0(S^0) → H^1(D^1, S^0) is surjective since H^1(D^1) = 0
  have hconn_surj : Function.Surjective (AS_Connecting ↥(ClosedBallEuc 1) (SphereInBall 1) 0) := by
    intro y
    have hj0 : AS_RelToAbs ↥(ClosedBallEuc 1) (SphereInBall 1) 1 y = 0 := by
      have := AS_cohom_closedBall_subsingleton 1 1 le_rfl
      exact Subsingleton.elim _ _
    exact (AS_Pair_exact_rel_abs ↥(ClosedBallEuc 1) (SphereInBall 1) 0 y).mp hj0
  constructor
  · -- Construct H^1(D^1, S^0) ≃ₗ ZMod 2 via ∂_0 and evalDiffCohom
    let toZ2 : AS_RelCohom ↥(ClosedBallEuc 1) (SphereInBall 1) 1 →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun y => evalDiffCohom (Classical.choose (hconn_surj y))
        map_add' := fun y₁ y₂ => by
          let c₁ := Classical.choose (hconn_surj y₁)
          let c₂ := Classical.choose (hconn_surj y₂)
          let c₁₂ := Classical.choose (hconn_surj (y₁ + y₂))
          have hdiff : AS_Connecting ↥(ClosedBallEuc 1) (SphereInBall 1) 0 (c₁₂ - (c₁ + c₂)) = 0 := by
            rw [map_sub, map_add, Classical.choose_spec (hconn_surj (y₁ + y₂)),
                Classical.choose_spec (hconn_surj y₁), Classical.choose_spec (hconn_surj y₂),
                sub_self]
          have hev := (hker_eval _).mpr hdiff
          rw [map_sub, map_add] at hev
          exact sub_eq_zero.mp hev
        map_smul' := fun r y => by
          let c := Classical.choose (hconn_surj y)
          let cr := Classical.choose (hconn_surj (r • y))
          have hdiff : AS_Connecting ↥(ClosedBallEuc 1) (SphereInBall 1) 0 (cr - r • c) = 0 := by
            rw [map_sub, map_smul, Classical.choose_spec (hconn_surj (r • y)),
                Classical.choose_spec (hconn_surj y), sub_self]
          have hev := (hker_eval _).mpr hdiff
          rw [map_sub, map_smul] at hev
          exact sub_eq_zero.mp hev }
    have hbij : Function.Bijective toZ2 := by
      constructor
      · intro y₁ y₂ hEq
        suffices hker : ∀ y, toZ2 y = 0 → y = 0 by
          exact sub_eq_zero.mp (hker (y₁ - y₂) (by rw [map_sub, hEq, sub_self]))
        intro y hy
        have hc0 := (hker_eval _).mp hy
        rw [← Classical.choose_spec (hconn_surj y), hc0]
      · intro r
        obtain ⟨c, hc⟩ := hsurj_eval r
        refine ⟨AS_Connecting ↥(ClosedBallEuc 1) (SphereInBall 1) 0 c, ?_⟩
        have hdiff : AS_Connecting ↥(ClosedBallEuc 1) (SphereInBall 1) 0
            (Classical.choose (hconn_surj (AS_Connecting ↥(ClosedBallEuc 1) (SphereInBall 1) 0 c)) - c) = 0 := by
          rw [map_sub, Classical.choose_spec (hconn_surj _), sub_self]
        have hev := (hker_eval _).mpr hdiff
        rw [map_sub] at hev
        exact (sub_eq_zero.mp hev).trans hc
    exact ⟨LinearEquiv.ofBijective toZ2 hbij⟩
  · intro k hk
    cases k with
    | zero =>
      -- H^0(D^1, S^0) = 0 because j* : H^0(D^1, S^0) → H^0(D^1) is injective and i* is injective
      rw [subsingleton_iff]
      intro a b
      suffices h0 : ∀ x : AS_RelCohom ↥(ClosedBallEuc 1) (SphereInBall 1) 0, x = 0 by
        rw [h0 a, h0 b]
      intro x
      have hi0 : AS_AbsToSub ↥(ClosedBallEuc 1) (SphereInBall 1) 0
          (AS_RelToAbs ↥(ClosedBallEuc 1) (SphereInBall 1) 0 x) = 0 :=
        (AS_Pair_exact_abs_sub ↥(ClosedBallEuc 1) (SphereInBall 1) 0 _).mpr ⟨x, rfl⟩
      -- Show AS_RelToAbs x = 0 since D^1 is connected and p_pos ∈ S^0
      have hj0 : AS_RelToAbs ↥(ClosedBallEuc 1) (SphereInBall 1) 0 x = 0 := by
        let eD1 := AS_cohom_zero_equiv_of_connected p_pos.1
        apply eD1.injective
        rw [map_zero]
        have hev : eD1 (AS_RelToAbs ↥(ClosedBallEuc 1) (SphereInBall 1) 0 x) = 0 := by
          -- Evaluation at p_pos factors through AS_AbsToSub
          generalize hu : AS_RelToAbs ↥(ClosedBallEuc 1) (SphereInBall 1) 0 x = u at hi0 ⊢
          induction u using Submodule.Quotient.induction_on with | H u =>
          rcases u with ⟨c, hc⟩
          induction c using Submodule.Quotient.induction_on with | H φ =>
          have hφS : IsLocallyZero ↥(SphereInBall 1) 0
              (AS_FuncPullback (Subtype.val : ↥(SphereInBall 1) → ↥(ClosedBallEuc 1)) 0 φ) := by
            have := ((AS_Complex ↥(SphereInBall 1)).mkClass_eq_zero_iff_zero _ _).mp hi0
            exact (Submodule.Quotient.mk_eq_zero _).mp this
          rcases hφS with ⟨𝒰, _, hcov, hzero⟩
          have hp : p_pos ∈ ⋃₀ 𝒰 := by rw [hcov]; trivial
          rcases hp with ⟨U, hU, hpU⟩
          exact hzero U hU (fun _ => p_pos) (fun _ => hpU)
        exact hev
      -- In degree 0, AS_RelToAbs is injective
      induction x using Submodule.Quotient.induction_on with | H x =>
      rcases x with ⟨⟨c, hcS⟩, hc⟩
      have hc0 : c = 0 := ((AS_Complex ↥(ClosedBallEuc 1)).mkClass_eq_zero_iff_zero _ _).mp hj0
      rw [Submodule.Quotient.mk_eq_zero]
      simp only [CochainComplexZ2.coboundaries, Submodule.mem_bot]
      exact Subtype.ext (Subtype.ext hc0)
    | succ m =>
      have hm : 1 ≤ m := by omega
      have := AS_cohom_zero_of_zero_dim ↥(SphereInBall 1) hS0_zero_dim m hm
      have := AS_cohom_closedBall_subsingleton 1 (m + 1) (by omega)
      rw [subsingleton_iff]
      intro a b
      suffices h0 : ∀ x : AS_RelCohom ↥(ClosedBallEuc 1) (SphereInBall 1) (m + 1), x = 0 by
        rw [h0 a, h0 b]
      intro x
      have hj0 : AS_RelToAbs ↥(ClosedBallEuc 1) (SphereInBall 1) (m + 1) x = 0 :=
        Subsingleton.elim _ _
      obtain ⟨y, hy⟩ := (AS_Pair_exact_rel_abs ↥(ClosedBallEuc 1) (SphereInBall 1) m x).mp hj0
      rw [← hy, Subsingleton.elim y 0, map_zero]

/-- Explicit homeomorphism from `D^m` onto the upper hemisphere
`{x ∈ S^m | 0 ≤ x_m}` of `S^m = SphereInBall (m + 1)`. -/
noncomputable def upperHemiHomeo (m : ℕ) :
    ↥(ClosedBallEuc m) ≃ₜ
      ↥({x : ↥(SphereInBall (m + 1)) | 0 ≤ x.1.1 (Fin.last m)}) where
  toFun x :=
    ⟨⟨⟨WithLp.toLp 2 (Fin.snoc (fun i : Fin m => x.1 i) (Real.sqrt (1 - ‖x.1‖ ^ 2))), by
        rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
        have hx : ‖x.1‖ ^ 2 ≤ 1 := by
          have h1 : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
          nlinarith [norm_nonneg x.1]
        have hsum : ∑ i : Fin (m + 1), ‖(Fin.snoc (fun i : Fin m => x.1 i)
            (Real.sqrt (1 - ‖x.1‖ ^ 2)) : Fin (m + 1) → ℝ) i‖ ^ 2 = 1 := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt (sub_nonneg.mpr hx)]
          have hsq : ∑ i : Fin m, (x.1 i) ^ 2 = ‖x.1‖ ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
            simp [Real.norm_eq_abs, sq_abs]
          rw [hsq]
          ring
        change Real.sqrt (∑ i : Fin (m + 1), ‖(Fin.snoc (fun i : Fin m => x.1 i)
            (Real.sqrt (1 - ‖x.1‖ ^ 2)) : Fin (m + 1) → ℝ) i‖ ^ 2) ≤ 1
        rw [hsum, Real.sqrt_one]⟩, by
        rw [SphereInBall, Set.mem_preimage, Metric.mem_sphere, dist_zero_right,
          EuclideanSpace.norm_eq]
        have hx : ‖x.1‖ ^ 2 ≤ 1 := by
          have h1 : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
          nlinarith [norm_nonneg x.1]
        have hsum : ∑ i : Fin (m + 1), ‖(Fin.snoc (fun i : Fin m => x.1 i)
            (Real.sqrt (1 - ‖x.1‖ ^ 2)) : Fin (m + 1) → ℝ) i‖ ^ 2 = 1 := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt (sub_nonneg.mpr hx)]
          have hsq : ∑ i : Fin m, (x.1 i) ^ 2 = ‖x.1‖ ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
            simp [Real.norm_eq_abs, sq_abs]
          rw [hsq]
          ring
        change Real.sqrt (∑ i : Fin (m + 1), ‖(Fin.snoc (fun i : Fin m => x.1 i)
            (Real.sqrt (1 - ‖x.1‖ ^ 2)) : Fin (m + 1) → ℝ) i‖ ^ 2) = 1
        rw [hsum, Real.sqrt_one]⟩, by
        change 0 ≤ Fin.snoc (α := fun _ => ℝ) (fun i : Fin m => x.1 i) (Real.sqrt (1 - ‖x.1‖ ^ 2)) (Fin.last m)
        rw [Fin.snoc_last]
        exact Real.sqrt_nonneg _⟩
  invFun y :=
    ⟨WithLp.toLp 2 (fun i : Fin m => y.1.1.1 i.castSucc), by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      have hy : ‖y.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.1.2
      have hsq : ∑ i : Fin (m + 1), (y.1.1.1 i) ^ 2 = 1 := by
        have := congrArg (fun t => t ^ 2) hy
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
          one_pow] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      rw [Fin.sum_univ_castSucc] at hsq
      have hle : ∑ i : Fin m, (y.1.1.1 i.castSucc) ^ 2 ≤ 1 := by linarith [sq_nonneg (y.1.1.1 (Fin.last m))]
      calc
        Real.sqrt (∑ i : Fin m, ‖y.1.1.1 i.castSucc‖ ^ 2)
            = Real.sqrt (∑ i : Fin m, (y.1.1.1 i.castSucc) ^ 2) := by simp [Real.norm_eq_abs, sq_abs]
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle
        _ = 1 := Real.sqrt_one⟩
  left_inv x := by
    apply Subtype.ext; ext i
    simp [Fin.snoc_castSucc]
  right_inv y := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last]
      have hy : ‖y.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.1.2
      have hsq : ∑ j : Fin (m + 1), (y.1.1.1 j) ^ 2 = 1 := by
        have := congrArg (fun t => t ^ 2) hy
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
          one_pow] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      rw [Fin.sum_univ_castSucc] at hsq
      have hnorm_proj : ‖WithLp.toLp 2 (fun j : Fin m => y.1.1.1 j.castSucc)‖ ^ 2 =
          ∑ j : Fin m, (y.1.1.1 j.castSucc) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm_proj]
      have hsub : 1 - ∑ j : Fin m, (y.1.1.1 j.castSucc) ^ 2 = (y.1.1.1 (Fin.last m)) ^ 2 := by linarith
      rw [hsub, Real.sqrt_sq y.2]
    · intro j
      simp [Fin.snoc_castSucc]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)).comp ?_
    rw [continuous_pi_iff]
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last]
      exact (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2)).sqrt
    · intro j
      simp only [Fin.snoc_castSucc]
      exact (PiLp.continuous_apply 2 (fun _ => ℝ) j).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp ?_
    rw [continuous_pi_iff]
    intro i
    exact (PiLp.continuous_apply 2 (fun _ => ℝ) i.castSucc).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))

/-- Reflection homeomorphism swapping the upper and lower hemispheres of `S^m`. -/
noncomputable def hemiFlipHomeo (m : ℕ) :
    ↥({x : ↥(SphereInBall (m + 1)) | 0 ≤ x.1.1 (Fin.last m)}) ≃ₜ
    ↥({x : ↥(SphereInBall (m + 1)) | x.1.1 (Fin.last m) ≤ 0}) where
  toFun y :=
    ⟨⟨⟨-y.1.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_neg]; exact mem_closedBall_zero_iff.mp y.1.1.2)⟩,
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp y.1.2)⟩, by
        have hy : 0 ≤ y.1.1.1 (Fin.last m) := y.2
        change -(y.1.1.1 (Fin.last m)) ≤ 0
        linarith⟩
  invFun y :=
    ⟨⟨⟨-y.1.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_neg]; exact mem_closedBall_zero_iff.mp y.1.1.2)⟩,
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp y.1.2)⟩, by
        have hy : y.1.1.1 (Fin.last m) ≤ 0 := y.2
        change 0 ≤ -(y.1.1.1 (Fin.last m))
        linarith⟩
  left_inv y := by apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; simp
  right_inv y := by apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; simp
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).neg _) _) _
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).neg _) _) _

/-- **Cohomology of `(D^n, S^{n-1})`**: For every `n : ℕ`,
`H̄^n(D^n, S^{n-1}; ZMod 2) ≃ₗ[ZMod 2] ZMod 2` and `H̄^k(D^n, S^{n-1}; ZMod 2) = 0` for `k ≠ n`. -/
theorem AS_relCohom_closedBall_sphere (n : ℕ) :
    Nonempty (AS_RelCohom ↥(ClosedBallEuc n) (SphereInBall n) n ≃ₗ[ZMod 2] ZMod 2) ∧
    ∀ k ≠ n, Subsingleton (AS_RelCohom ↥(ClosedBallEuc n) (SphereInBall n) k) := by
  induction n with
  | zero => exact AS_relCohom_closedBall_sphere_zero
  | succ m ih =>
    cases m with
    | zero => exact AS_relCohom_closedBall_sphere_one
    | succ m' =>
      set d := m' + 1 with hd_def
      -- Now we are proving the result for d + 1 ≥ 2, given ih for d ≥ 1!
      let S := ↥(SphereInBall (d + 1))
      let H_pos : Set S := {x : S | 0 ≤ x.1.1 (Fin.last d)}
      let H_neg : Set S := {x : S | x.1.1 (Fin.last d) ≤ 0}
      have hHpos_closed : IsClosed H_pos :=
        isClosed_le continuous_const
          ((PiLp.continuous_apply 2 (fun _ => ℝ) (Fin.last d)).comp
            (continuous_subtype_val.comp continuous_subtype_val))
      have hHneg_closed : IsClosed H_neg :=
        isClosed_le
          ((PiLp.continuous_apply 2 (fun _ => ℝ) (Fin.last d)).comp
            (continuous_subtype_val.comp continuous_subtype_val))
          continuous_const
      have hS_comp : CompactSpace S :=
        isCompact_iff_compactSpace.mp (isClosed_sphereInBall (d + 1)).isCompact
      have hHpos_comp : CompactSpace ↥H_pos := isCompact_iff_compactSpace.mp hHpos_closed.isCompact
      have hHneg_comp : CompactSpace ↥H_neg := isCompact_iff_compactSpace.mp hHneg_closed.isCompact
      -- S^d = H_pos ∪ H_neg is connected since both hemispheres ≃ₜ D^d are connected and meet at e₀
      have hS_conn : ConnectedSpace S := by
        have hHpos_conn : IsConnected H_pos := by
          have h1 : ConnectedSpace ↥H_pos :=
            (upperHemiHomeo d).surjective.connectedSpace (upperHemiHomeo d).continuous
          exact isConnected_iff_connectedSpace.mpr h1
        have hHneg_conn' : IsConnected H_neg := by
          let eN := (upperHemiHomeo d).trans (hemiFlipHomeo d)
          have h1 : ConnectedSpace ↥H_neg := eN.surjective.connectedSpace eN.continuous
          exact isConnected_iff_connectedSpace.mpr h1
        let e0 : S := (upperHemiHomeo d ⟨WithLp.toLp 2 (fun i : Fin d => if i.val = 0 then 1 else 0), by
          rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
          have hsum : ∑ i : Fin d, ‖(if i.val = 0 then (1 : ℝ) else 0)‖ ^ 2 = 1 := by
            rw [Finset.sum_eq_single (0 : Fin d)]
            · simp
            · intro b _ hb; have hne : b.val ≠ 0 := fun h => hb (Fin.ext h); simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          change Real.sqrt (∑ i : Fin d, ‖(if i.val = 0 then (1 : ℝ) else 0)‖ ^ 2) ≤ 1
          rw [hsum, Real.sqrt_one]⟩).1
        have he0_pos : e0 ∈ H_pos := ((upperHemiHomeo d) _).2
        have he0_neg : e0 ∈ H_neg := by
          change Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => if i.val = 0 then (1 : ℝ) else 0)
            (Real.sqrt (1 - ‖WithLp.toLp 2 (fun i : Fin d => if i.val = 0 then (1 : ℝ) else 0)‖ ^ 2)) (Fin.last d) ≤ 0
          rw [Fin.snoc_last]
          have hnorm : ‖WithLp.toLp 2 (fun i : Fin d => if i.val = 0 then (1 : ℝ) else 0)‖ = 1 := by
            rw [EuclideanSpace.norm_eq]
            have hsum : ∑ i : Fin d, ‖(if i.val = 0 then (1 : ℝ) else 0)‖ ^ 2 = 1 := by
              rw [Finset.sum_eq_single (0 : Fin d)]
              · simp
              · intro b _ hb; have hne : b.val ≠ 0 := fun h => hb (Fin.ext h); simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            change Real.sqrt (∑ i : Fin d, ‖(if i.val = 0 then (1 : ℝ) else 0)‖ ^ 2) = 1
            rw [hsum, Real.sqrt_one]
          rw [hnorm]; norm_num
        have hunion : H_pos ∪ H_neg = Set.univ := by
          ext x
          simp only [Set.mem_union, H_pos, H_neg, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact le_total 0 (x.1.1 (Fin.last d))
        have huniv_conn : IsConnected (Set.univ : Set S) := by
          rw [← hunion]
          exact ⟨⟨e0, Or.inl he0_pos⟩, hHpos_conn.isPreconnected.union' ⟨e0, he0_pos, he0_neg⟩ hHneg_conn'.isPreconnected⟩
        exact connectedSpace_iff_univ.mpr huniv_conn
      -- H_neg ≃ₜ D^d is connected and has vanishing positive cohomology
      let eHneg : ↥(ClosedBallEuc d) ≃ₜ ↥H_neg := (upperHemiHomeo d).trans (hemiFlipHomeo d)
      have hHneg_conn : ConnectedSpace ↥H_neg :=
        eHneg.surjective.connectedSpace eHneg.continuous
      have hHneg_zero : ∀ k, 1 ≤ k → Subsingleton (AS_Cohom ↥H_neg k) := by
        intro k hk
        have := AS_cohom_closedBall_subsingleton d k hk
        exact (AS_Map_homeomorph eHneg k).toEquiv.subsingleton
      -- Step 1: Excision (H_pos, H_pos ∩ H_neg) ↪ (S, H_neg) + upperHemiHomeo d
      let eqSet : Set ↥H_pos := (Subtype.val : ↥H_pos → S) ⁻¹' H_neg
      have heqSet_closed : IsClosed eqSet := hHneg_closed.preimage continuous_subtype_val
      have himg_eq : (upperHemiHomeo d) '' (SphereInBall d) = eqSet := by
        ext y
        simp only [Set.mem_image, eqSet, Set.mem_preimage, H_neg, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨x, hx, rfl⟩
          change Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => x.1 i) (Real.sqrt (1 - ‖x.1‖ ^ 2)) (Fin.last d) ≤ 0
          rw [Fin.snoc_last]
          have hx1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp hx
          rw [hx1]; norm_num
        · intro hy_le
          have hy0 : y.1.1.1 (Fin.last d) = 0 := le_antisymm hy_le y.2
          refine ⟨(upperHemiHomeo d).symm y, ?_, (upperHemiHomeo d).apply_symm_apply y⟩
          refine mem_sphere_zero_iff_norm.mpr ?_
          have hy1 : ‖y.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.1.2
          have hsq : ∑ j : Fin (d + 1), (y.1.1.1 j) ^ 2 = 1 := by
            have := congrArg (fun t => t ^ 2) hy1
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
              one_pow] at this
            simpa [Real.norm_eq_abs, sq_abs] using this
          rw [Fin.sum_univ_castSucc, hy0, zero_pow two_ne_zero, add_zero] at hsq
          rw [EuclideanSpace.norm_eq]
          change Real.sqrt (∑ i : Fin d, ‖y.1.1.1 i.castSucc‖ ^ 2) = 1
          simp only [Real.norm_eq_abs, sq_abs, hsq, Real.sqrt_one]
      have hincl_bij : Set.BijOn (Subtype.val : ↥H_pos → S) eqSetᶜ H_negᶜ := by
        refine ⟨fun x hx => hx, fun _ _ _ _ h => Subtype.ext h, ?_⟩
        intro y hy
        have hy_pos : y ∈ H_pos := by
          change 0 ≤ y.1.1 (Fin.last d)
          have hlt : ¬ (y.1.1 (Fin.last d) ≤ 0) := hy
          linarith
        exact ⟨⟨y, hy_pos⟩, hy, rfl⟩
      have hRel_S_Hneg : ∀ k, Nonempty (AS_RelCohom S H_neg k ≃ₗ[ZMod 2]
          AS_RelCohom ↥(ClosedBallEuc d) (SphereInBall d) k) := by
        intro k
        have he1 := LinearEquiv.ofBijective
          (AS_RelMap (Subtype.val : ↥H_pos → S) continuous_subtype_val
            (fun _ ⟨x, hx, hEq⟩ => hEq ▸ hx) k)
          (AS_strong_excision heqSet_closed hHneg_closed (Subtype.val : ↥H_pos → S)
            continuous_subtype_val (fun _ ⟨x, hx, hEq⟩ => hEq ▸ hx) hincl_bij k)
        have he2 := AS_RelMap_homeomorph (upperHemiHomeo d) himg_eq k
        exact ⟨he1.trans he2⟩
      -- Step 2: From LES of (S, H_neg), AS_RelToAbs : H^k(S, H_neg) → H^k(S) is bijective for k ≥ 1
      have hS_cohom : ∀ k, 1 ≤ k → Nonempty (AS_Cohom S k ≃ₗ[ZMod 2]
          AS_RelCohom ↥(ClosedBallEuc d) (SphereInBall d) k) := by
        intro k hk
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
        have hbij_j : Function.Bijective (AS_RelToAbs S H_neg (r + 1)) := by
          constructor
          · intro a b hab
            suffices hker : ∀ u, AS_RelToAbs S H_neg (r + 1) u = 0 → u = 0 by
              exact sub_eq_zero.mp (hker (a - b) (by rw [map_sub, hab, sub_self]))
            intro u hu
            obtain ⟨v, hv⟩ := (AS_Pair_exact_rel_abs S H_neg r u).mp hu
            cases r with
            | zero =>
              -- i*_0 : H^0(S) → H^0(H_neg) is surjective since both are connected
              have hi0_surj := (AS_map_zero_bijective_of_connected
                (Subtype.val : ↥H_neg → S) continuous_subtype_val).2
              obtain ⟨w, hw⟩ := hi0_surj v
              have h0 : AS_Connecting S H_neg 0 v = 0 :=
                (AS_Pair_exact_sub_conn S H_neg 0 v).mpr ⟨w, hw⟩
              rw [← hv, h0]
            | succ r' =>
              have := hHneg_zero (r' + 1) (Nat.succ_pos _)
              rw [← hv, Subsingleton.elim v 0, map_zero]
          · intro y
            have := hHneg_zero (r + 1) (Nat.succ_pos _)
            have hi0 : AS_AbsToSub S H_neg (r + 1) y = 0 := Subsingleton.elim _ _
            exact (AS_Pair_exact_abs_sub S H_neg (r + 1) y).mp hi0
        obtain ⟨e⟩ := hRel_S_Hneg (r + 1)
        exact ⟨(LinearEquiv.ofBijective (AS_RelToAbs S H_neg (r + 1)) hbij_j).symm.trans e⟩
      -- Step 3: From LES of (D^{d+1}, S), ∂_k : H^k(S) → H^{k+1}(D^{d+1}, S) is bijective for k ≥ 1
      have hconn_bij : ∀ k, 1 ≤ k →
          Function.Bijective (AS_Connecting ↥(ClosedBallEuc (d + 1)) (SphereInBall (d + 1)) k) := by
        intro k hk
        have := AS_cohom_closedBall_subsingleton (d + 1) k hk
        have := AS_cohom_closedBall_subsingleton (d + 1) (k + 1) (by omega)
        constructor
        · intro a b hab
          suffices hker : ∀ u, AS_Connecting ↥(ClosedBallEuc (d + 1)) (SphereInBall (d + 1)) k u = 0 → u = 0 by
            exact sub_eq_zero.mp (hker (a - b) (by rw [map_sub, hab, sub_self]))
          intro u hu
          obtain ⟨v, hv⟩ := (AS_Pair_exact_sub_conn ↥(ClosedBallEuc (d + 1)) (SphereInBall (d + 1)) k u).mp hu
          rw [← hv, Subsingleton.elim v 0, map_zero]
        · intro y
          have hj0 : AS_RelToAbs ↥(ClosedBallEuc (d + 1)) (SphereInBall (d + 1)) (k + 1) y = 0 :=
            Subsingleton.elim _ _
          exact (AS_Pair_exact_rel_abs ↥(ClosedBallEuc (d + 1)) (SphereInBall (d + 1)) k y).mp hj0
      constructor
      · -- k = d + 1
        obtain ⟨eS⟩ := hS_cohom d (by omega)
        obtain ⟨eD⟩ := ih.1
        exact ⟨(LinearEquiv.ofBijective _ (hconn_bij d (by omega))).symm.trans (eS.trans eD)⟩
      · intro k hk
        cases k with
        | zero =>
          -- H^0(D^{d+1}, S) = 0 since i*_0 is bijective (both connected) and j*_0 is injective
          have hi0_inj := (AS_map_zero_bijective_of_connected
            (Subtype.val : S → ↥(ClosedBallEuc (d + 1))) continuous_subtype_val).1
          rw [subsingleton_iff]
          intro a b
          suffices h0 : ∀ x : AS_RelCohom ↥(ClosedBallEuc (d + 1)) (SphereInBall (d + 1)) 0, x = 0 by
            rw [h0 a, h0 b]
          intro x
          have hi0 : AS_AbsToSub ↥(ClosedBallEuc (d + 1)) (SphereInBall (d + 1)) 0
              (AS_RelToAbs ↥(ClosedBallEuc (d + 1)) (SphereInBall (d + 1)) 0 x) = 0 :=
            (AS_Pair_exact_abs_sub ↥(ClosedBallEuc (d + 1)) (SphereInBall (d + 1)) 0 _).mpr ⟨x, rfl⟩
          have hj0 : AS_RelToAbs ↥(ClosedBallEuc (d + 1)) (SphereInBall (d + 1)) 0 x = 0 :=
            hi0_inj (by change AS_AbsToSub _ _ 0 _ = AS_AbsToSub _ _ 0 0; rw [hi0, map_zero])
          induction x using Submodule.Quotient.induction_on with | H x =>
          rcases x with ⟨⟨c, hcS⟩, hc⟩
          have hc0 : c = 0 := ((AS_Complex ↥(ClosedBallEuc (d + 1))).mkClass_eq_zero_iff_zero _ _).mp hj0
          rw [Submodule.Quotient.mk_eq_zero]
          simp only [CochainComplexZ2.coboundaries, Submodule.mem_bot]
          exact Subtype.ext (Subtype.ext hc0)
        | succ r =>
          cases r with
          | zero =>
            -- H^1(D^{d+1}, S) = 0 since i*_0 is surjective and H^1(D^{d+1}) = 0
            have := AS_cohom_closedBall_subsingleton (d + 1) 1 le_rfl
            have hi0_surj := (AS_map_zero_bijective_of_connected
              (Subtype.val : S → ↥(ClosedBallEuc (d + 1))) continuous_subtype_val).2
            rw [subsingleton_iff]
            intro a b
            suffices h0 : ∀ x : AS_RelCohom ↥(ClosedBallEuc (d + 1)) (SphereInBall (d + 1)) 1, x = 0 by
              rw [h0 a, h0 b]
            intro x
            have hj0 : AS_RelToAbs ↥(ClosedBallEuc (d + 1)) (SphereInBall (d + 1)) 1 x = 0 :=
              Subsingleton.elim _ _
            obtain ⟨y, hy⟩ := (AS_Pair_exact_rel_abs ↥(ClosedBallEuc (d + 1)) (SphereInBall (d + 1)) 0 x).mp hj0
            obtain ⟨w, hw⟩ := hi0_surj y
            have hconn0 : AS_Connecting ↥(ClosedBallEuc (d + 1)) (SphereInBall (d + 1)) 0 y = 0 :=
              (AS_Pair_exact_sub_conn ↥(ClosedBallEuc (d + 1)) (SphereInBall (d + 1)) 0 y).mpr ⟨w, hw⟩
            rw [← hy, hconn0]
          | succ r' =>
            have hr' : r' + 1 ≠ d := by omega
            obtain ⟨eS⟩ := hS_cohom (r' + 1) (Nat.succ_pos _)
            have := ih.2 (r' + 1) hr'
            have eAll := (LinearEquiv.ofBijective _ (hconn_bij (r' + 1) (Nat.succ_pos _))).symm.trans eS
            exact eAll.toEquiv.subsingleton

/-- Explicit linear equivalence `H̄^n(D^n, S^{n-1}; ZMod 2) ≃ₗ[ZMod 2] ZMod 2`. -/
noncomputable def AS_relCohom_closedBall_sphere_equiv (n : ℕ) :
    AS_RelCohom ↥(ClosedBallEuc n) (SphereInBall n) n ≃ₗ[ZMod 2] ZMod 2 :=
  Classical.choice (AS_relCohom_closedBall_sphere n).1

/-- Vanishing `H̄^k(D^n, S^{n-1}; ZMod 2) = 0` for `k ≠ n`. -/
theorem AS_relCohom_closedBall_sphere_subsingleton (n k : ℕ) (hk : k ≠ n) :
    Subsingleton (AS_RelCohom ↥(ClosedBallEuc n) (SphereInBall n) k) :=
  (AS_relCohom_closedBall_sphere n).2 k hk

/-! ### Section 4: Brouwer's Invariance of Domain (`open_embedding_dim_eq`) -/

/-- The compact annulus `A_r = {x ∈ D^n | r ≤ ‖x‖}` deformation retracts onto `S^{n-1}`,
so the inclusion `(D^n, S^{n-1}) ↪ (D^n, A_r)` induces a bijection on `AS_RelCohom` in all degrees. -/
theorem AS_relCohom_closedBall_annulus_bijective (n : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    Function.Bijective
      (AS_RelMap (A := SphereInBall n) (B := {x : ↥(ClosedBallEuc n) | r ≤ ‖x.1‖})
        (id : ↥(ClosedBallEuc n) → ↥(ClosedBallEuc n)) continuous_id
        (by
          rintro x ⟨y, hy, rfl⟩
          have hy1 : ‖y.1‖ = 1 := by simpa [SphereInBall, Metric.mem_sphere, dist_zero_right] using hy
          change r ≤ ‖y.1‖
          linarith) k) := by
  let A_r : Set ↥(ClosedBallEuc n) := {x : ↥(ClosedBallEuc n) | r ≤ ‖x.1‖}
  have hS_sub : SphereInBall n ⊆ A_r := by
    intro y hy
    have hy1 : ‖y.1‖ = 1 := by simpa [SphereInBall, Metric.mem_sphere, dist_zero_right] using hy
    change r ≤ ‖y.1‖; linarith
  have hAr_closed : IsClosed A_r :=
    isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)
  have hAr_comp : CompactSpace ↥A_r := isCompact_iff_compactSpace.mp hAr_closed.isCompact
  -- Radial retraction ρ : A_r → S^{n-1}
  let ρ : ↥A_r → ↥(SphereInBall n) := fun x =>
    ⟨⟨(‖x.1.1‖)⁻¹ • x.1.1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm]
      have hxpos : 0 < ‖x.1.1‖ := lt_of_lt_of_le hr0 x.2
      rw [inv_mul_cancel₀ (ne_of_gt hxpos)]⟩, by
      rw [SphereInBall, Set.mem_preimage, Metric.mem_sphere, dist_zero_right, norm_smul,
        norm_inv, norm_norm]
      have hxpos : 0 < ‖x.1.1‖ := lt_of_lt_of_le hr0 x.2
      exact inv_mul_cancel₀ (ne_of_gt hxpos)⟩
  have hρ_cont : Continuous ρ := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hne : ∀ x : ↥A_r, ‖x.1.1‖ ≠ 0 := fun x => ne_of_gt (lt_of_lt_of_le hr0 x.2)
    exact ((continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀ hne).smul
      (continuous_subtype_val.comp continuous_subtype_val)
  let incl : ↥(SphereInBall n) → ↥A_r := Set.inclusion hS_sub
  have hincl_cont : Continuous incl := continuous_inclusion hS_sub
  -- Homotopy H : A_r × I → A_r from id to incl ∘ ρ
  let H : ↥A_r × I → ↥A_r := fun p =>
    let c : ℝ := (1 - (p.2 : ℝ)) + (p.2 : ℝ) * (‖p.1.1.1‖)⁻¹
    ⟨⟨c • p.1.1.1, by
      have hxpos : 0 < ‖p.1.1.1‖ := lt_of_lt_of_le hr0 p.1.2
      have hxle1 : ‖p.1.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.1.2
      have hc_nonneg : 0 ≤ c := by
        have ht0 : 0 ≤ (p.2 : ℝ) := p.2.2.1
        have ht1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
        have hinv : 0 ≤ (‖p.1.1.1‖)⁻¹ := inv_nonneg.mpr (le_of_lt hxpos)
        nlinarith
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hc_nonneg]
      have hmul : c * ‖p.1.1.1‖ = (1 - (p.2 : ℝ)) * ‖p.1.1.1‖ + (p.2 : ℝ) := by
        simp only [c, add_mul, mul_assoc, inv_mul_cancel₀ (ne_of_gt hxpos), mul_one]
      rw [hmul]
      have ht0 : 0 ≤ (p.2 : ℝ) := p.2.2.1
      have ht1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
      nlinarith⟩, by
      have hxpos : 0 < ‖p.1.1.1‖ := lt_of_lt_of_le hr0 p.1.2
      have hc_nonneg : 0 ≤ c := by
        have ht0 : 0 ≤ (p.2 : ℝ) := p.2.2.1
        have ht1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
        have hinv : 0 ≤ (‖p.1.1.1‖)⁻¹ := inv_nonneg.mpr (le_of_lt hxpos)
        nlinarith
      change r ≤ ‖c • p.1.1.1‖
      rw [norm_smul, Real.norm_of_nonneg hc_nonneg]
      have hmul : c * ‖p.1.1.1‖ = (1 - (p.2 : ℝ)) * ‖p.1.1.1‖ + (p.2 : ℝ) := by
        simp only [c, add_mul, mul_assoc, inv_mul_cancel₀ (ne_of_gt hxpos), mul_one]
      rw [hmul]
      have ht0 : 0 ≤ (p.2 : ℝ) := p.2.2.1
      have ht1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
      have hxle : r ≤ ‖p.1.1.1‖ := p.1.2
      nlinarith⟩
  have hH_cont : Continuous H := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hne : ∀ p : ↥A_r × I, ‖p.1.1.1‖ ≠ 0 := fun p => ne_of_gt (lt_of_lt_of_le hr0 p.1.2)
    have ht_cont : Continuous (fun p : ↥A_r × I => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hnorm_cont : Continuous (fun p : ↥A_r × I => ‖p.1.1.1‖) :=
      continuous_norm.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
    have hc_cont : Continuous (fun p : ↥A_r × I => (1 - (p.2 : ℝ)) + (p.2 : ℝ) * (‖p.1.1.1‖)⁻¹) :=
      (continuous_const.sub ht_cont).add (ht_cont.mul (hnorm_cont.inv₀ hne))
    exact hc_cont.smul (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
  -- incl* : H^m(A_r) → H^m(S^{n-1}) is bijective for every m
  have hincl_cohom_bij : ∀ m, Function.Bijective (AS_Map incl hincl_cont m) := by
    intro m
    have hcomp1 : (AS_Map incl hincl_cont m).comp (AS_Map ρ hρ_cont m) = LinearMap.id := by
      rw [← AS_Map_comp]
      have hEq : ρ ∘ incl = id := by
        ext x i
        have hx1 : ‖x.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
        simp [ρ, incl, hx1]
      convert AS_Map_id ↥(SphereInBall n) m
    have hcomp2 : (AS_Map ρ hρ_cont m).comp (AS_Map incl hincl_cont m) = LinearMap.id := by
      rw [← AS_Map_comp]
      rw [← AS_Map_id ↥A_r m]
      exact (AS_homotopy_invariant continuous_id (hincl_cont.comp hρ_cont) H hH_cont
        (fun x => by apply Subtype.ext; apply Subtype.ext; simp [H])
        (fun x => by apply Subtype.ext; apply Subtype.ext; simp [H, incl, ρ]) m).symm
    exact Function.bijective_iff_has_inverse.mpr
      ⟨AS_Map ρ hρ_cont m, fun x => LinearMap.congr_fun hcomp2 x,
        fun y => LinearMap.congr_fun hcomp1 y⟩
  -- Use the Triple LES for SphereInBall n ⊆ A_r ⊆ D^n? Even simpler: LES of (D^n, A_r) vs (D^n, S^{n-1})!
  -- Actually, in the Triple LES for SphereInBall n ⊆ A_r ⊆ D^n:
  -- H^m(A_r, S^{n-1}) = 0 for all m since H^m(A_r) ≃ H^m(S^{n-1})!
  have hAr_S_zero : ∀ m, Subsingleton (AS_RelCohom ↥A_r ((Subtype.val : ↥A_r → ↥(ClosedBallEuc n)) ⁻¹' SphereInBall n) m) := by
    intro m
    let S_in_Ar : Set ↥A_r := (Subtype.val : ↥A_r → ↥(ClosedBallEuc n)) ⁻¹' SphereInBall n
    let eS : ↥(SphereInBall n) ≃ₜ ↥S_in_Ar :=
      { toFun := fun x => ⟨incl x, x.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := Continuous.subtype_mk hincl_cont _
        continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
    have hi_bij : ∀ q, Function.Bijective (AS_AbsToSub ↥A_r S_in_Ar q) := by
      intro q
      have hcomp : (AS_Map eS eS.continuous q).comp (AS_AbsToSub ↥A_r S_in_Ar q) =
          AS_Map incl hincl_cont q := by
        apply LinearMap.ext; intro c
        induction c using Submodule.Quotient.induction_on with | H c =>
        rcases c with ⟨c, hc⟩
        induction c using Submodule.Quotient.induction_on with | H φ => rfl
      have hbij_comp : Function.Bijective ((AS_Map eS eS.continuous q).comp (AS_AbsToSub ↥A_r S_in_Ar q)) := by
        rw [hcomp]; exact hincl_cohom_bij q
      exact (Function.Bijective.of_comp_iff' (AS_Map_homeomorph eS q).bijective _).mp hbij_comp
    rw [subsingleton_iff]
    intro a b
    suffices h0 : ∀ u : AS_RelCohom ↥A_r S_in_Ar m, u = 0 by rw [h0 a, h0 b]
    intro u
    have hj0 : AS_RelToAbs ↥A_r S_in_Ar m u = 0 := by
      apply (hi_bij m).1
      rw [map_zero]
      exact (AS_Pair_exact_abs_sub ↥A_r S_in_Ar m _).mpr ⟨u, rfl⟩
    cases m with
    | zero =>
      induction u using Submodule.Quotient.induction_on with | H u =>
      rcases u with ⟨⟨c, hcS⟩, hc⟩
      have hc0 : c = 0 := ((AS_Complex ↥A_r).mkClass_eq_zero_iff_zero _ _).mp hj0
      rw [Submodule.Quotient.mk_eq_zero]
      simp only [CochainComplexZ2.coboundaries, Submodule.mem_bot]
      exact Subtype.ext (Subtype.ext hc0)
    | succ q =>
      obtain ⟨v, hv⟩ := (AS_Pair_exact_rel_abs ↥A_r S_in_Ar q u).mp hj0
      obtain ⟨w, hw⟩ := (hi_bij q).2 v
      have hconn0 : AS_Connecting ↥A_r S_in_Ar q v = 0 :=
        (AS_Pair_exact_sub_conn ↥A_r S_in_Ar q v).mpr ⟨w, hw⟩
      rw [← hv, hconn0]
  -- Now apply the Triple LES for SphereInBall n ⊆ A_r ⊆ ClosedBallEuc n!
  let S_tr := AS_TripleShortExact hS_sub
  change Function.Bijective (S_tr.i.mapCohomology k)
  constructor
  · intro a b hab
    suffices hker : ∀ u, S_tr.i.mapCohomology k u = 0 → u = 0 by
      exact sub_eq_zero.mp (hker (a - b) (by rw [map_sub, hab, sub_self]))
    intro u hu
    cases k with
    | zero =>
      induction u using Submodule.Quotient.induction_on with | H u =>
      rcases u with ⟨⟨c, hcA⟩, hc⟩
      induction c using Submodule.Quotient.induction_on with | H φ =>
      have h0' := ((AS_RelComplex ↥(ClosedBallEuc n) (SphereInBall n)).mkClass_eq_zero_iff_zero _ _).mp hu
      have hφ0 : (Submodule.Quotient.mk φ : AS_Cochain ↥(ClosedBallEuc n) 0) = 0 :=
        congrArg Subtype.val h0'
      rw [Submodule.Quotient.mk_eq_zero]
      simp only [CochainComplexZ2.coboundaries, Submodule.mem_bot]
      exact Subtype.ext (Subtype.ext hφ0)
    | succ q =>
      obtain ⟨v, hv⟩ := (S_tr.exact_connecting_i q u).mp hu
      have := hAr_S_zero q
      rw [← hv, Subsingleton.elim v 0, map_zero]
  · intro y
    have := hAr_S_zero k
    have hp0 : S_tr.p.mapCohomology k y = 0 := Subsingleton.elim _ _
    exact (S_tr.exact_i_p k y).mp hp0

/-- Given a chart of a manifold `M` at `x₀` and an open neighborhood `U` of `x₀`,
there exists a closed ball `B ⊆ U` around `x₀` with a homeomorphism `e : D^m ≃ₜ B` mapping `0`
to `x₀` and mapping the open unit ball `(SphereInBall m)ᶜ` onto an open neighborhood of `x₀` in `M`. -/
lemma exists_closedBall_in_open
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {m : ℕ} [ChartedSpace (Euc m) M]
    {U : Set M} (hU_open : IsOpen U) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∃ (B : Set M) (e : ↥(ClosedBallEuc m) ≃ₜ ↥B),
      IsClosed B ∧ B ⊆ U ∧
      (e ⟨0, Metric.mem_closedBall_self zero_le_one⟩).1 = x₀ ∧
      IsOpen ((Subtype.val : ↥B → M) '' (e '' (SphereInBall m)ᶜ)) := by
  let φ := chartAt (Euc m) x₀
  have hx₀_src : x₀ ∈ φ.source := mem_chart_source (Euc m) x₀
  have hx₀_tgt : φ x₀ ∈ φ.target := φ.map_source hx₀_src
  let O : Set (Euc m) := φ.target ∩ φ.symm ⁻¹' U
  have hO_open : IsOpen O := by
    have h1 := φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hU_open
    exact h1
  have hx₀_O : φ x₀ ∈ O := ⟨hx₀_tgt, by simp [φ.left_inv hx₀_src, hx₀]⟩
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hO_open (φ x₀) hx₀_O
  let r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε_pos
  have hr_lt : r < ε := half_lt_self hε_pos
  have hcl_sub : Metric.closedBall (φ x₀) r ⊆ O :=
    (Metric.closedBall_subset_ball hr_lt).trans hball_sub
  let B : Set M := φ.symm '' Metric.closedBall (φ x₀) r
  have hB_comp : IsCompact B :=
    (isCompact_closedBall (φ x₀) r).image_of_continuousOn
      (φ.continuousOn_symm.mono (hcl_sub.trans Set.inter_subset_left))
  have hB_closed : IsClosed B := hB_comp.isClosed
  have hB_sub : B ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hcl_sub hy).2
  -- Affine homeomorphism D^m ≃ₜ closedBall (φ x₀) r
  let aff : ↥(ClosedBallEuc m) ≃ₜ ↥(Metric.closedBall (φ x₀) r) :=
    { toFun := fun x => ⟨φ x₀ + r • x.1, by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hr_pos)]
        have hx1 : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
        nlinarith⟩
      invFun := fun y => ⟨r⁻¹ • (y.1 - φ x₀), by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr_pos))]
        have hyr : ‖y.1 - φ x₀‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using y.2
        calc r⁻¹ * ‖y.1 - φ x₀‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hyr (inv_nonneg.mpr (le_of_lt hr_pos))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hr_pos)⟩
      left_inv := fun x => by
        apply Subtype.ext
        simp [smul_smul, inv_mul_cancel₀ (ne_of_gt hr_pos)]
      right_inv := fun y => by
        apply Subtype.ext
        simp [smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos)]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  -- Chart homeomorphism closedBall (φ x₀) r ≃ₜ B
  let ch : ↥(Metric.closedBall (φ x₀) r) ≃ₜ ↥B :=
    { toFun := fun y => ⟨φ.symm y.1, ⟨y.1, y.2, rfl⟩⟩
      invFun := fun z => ⟨φ z.1, by
        rcases z.2 with ⟨y, hy, hEq⟩
        rw [← hEq, φ.right_inv (hcl_sub hy).1]
        exact hy⟩
      left_inv := fun y => Subtype.ext (φ.right_inv (hcl_sub y.2).1)
      right_inv := fun z => by
        rcases z with ⟨z, ⟨y, hy, rfl⟩⟩
        apply Subtype.ext
        dsimp only
        rw [φ.right_inv (hcl_sub hy).1]
      continuous_toFun := Continuous.subtype_mk
        (φ.continuousOn_symm.comp_continuous continuous_subtype_val (fun y => (hcl_sub y.2).1)) _
      continuous_invFun := Continuous.subtype_mk
        (φ.continuousOn.comp_continuous continuous_subtype_val (fun z => by
          rcases z.2 with ⟨y, hy, hEq⟩
          rw [← hEq]
          exact φ.map_target (hcl_sub hy).1)) (fun z => by
          rcases z.2 with ⟨y, hy, hEq⟩
          change φ z.1 ∈ Metric.closedBall (φ x₀) r
          rw [← hEq, φ.right_inv (hcl_sub hy).1]
          exact hy) }
  let e : ↥(ClosedBallEuc m) ≃ₜ ↥B := aff.trans ch
  refine ⟨B, e, hB_closed, hB_sub, ?_, ?_⟩
  · change φ.symm (φ x₀ + r • (0 : Euc m)) = x₀
    simp [φ.left_inv hx₀_src]
  · -- Open interior is φ.symm '' Metric.ball (φ x₀) r
    have hint_eq : (Subtype.val : ↥B → M) '' (e '' (SphereInBall m)ᶜ) =
        φ.symm '' Metric.ball (φ x₀) r := by
      ext z
      simp only [Set.mem_image, Set.mem_compl_iff]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨φ x₀ + r • x.1, ?_, rfl⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hr_pos)]
        have hx1 : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
        have hxne : ‖x.1‖ ≠ 1 := fun h => hx (mem_sphere_zero_iff_norm.mpr h)
        have hxlt : ‖x.1‖ < 1 := lt_of_le_of_ne hx1 hxne
        nlinarith
      · rintro ⟨y, hy, rfl⟩
        have hy_cl : y ∈ Metric.closedBall (φ x₀) r := Metric.ball_subset_closedBall hy
        let x : ↥(ClosedBallEuc m) := aff.symm ⟨y, hy_cl⟩
        have hx_not_sph : x ∉ SphereInBall m := by
          simp only [SphereInBall, Set.mem_preimage, Metric.mem_sphere, dist_zero_right]
          change ‖r⁻¹ • (y - φ x₀)‖ ≠ 1
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr_pos))]
          have hylt : ‖y - φ x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
          have hlt : r⁻¹ * ‖y - φ x₀‖ < 1 := by
            calc r⁻¹ * ‖y - φ x₀‖ < r⁻¹ * r := mul_lt_mul_of_pos_left hylt (inv_pos.mpr hr_pos)
            _ = 1 := inv_mul_cancel₀ (ne_of_gt hr_pos)
          exact ne_of_lt hlt
        refine ⟨e x, ⟨x, hx_not_sph, rfl⟩, ?_⟩
        change φ.symm (aff (aff.symm ⟨y, hy_cl⟩)).1 = φ.symm y
        rw [aff.apply_symm_apply]
    rw [hint_eq]
    have hball_tgt : Metric.ball (φ x₀) r ⊆ φ.target :=
      Metric.ball_subset_closedBall.trans (hcl_sub.trans Set.inter_subset_left)
    have hpre_eq : φ.symm '' Metric.ball (φ x₀) r = φ.source ∩ φ ⁻¹' Metric.ball (φ x₀) r := by
      ext z
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨φ.map_target (hball_tgt hy), by rw [φ.right_inv (hball_tgt hy)]; exact hy⟩
      · rintro ⟨hz_src, hz_ball⟩
        exact ⟨φ z, hz_ball, φ.left_inv hz_src⟩
    rw [hpre_eq]
    exact φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball

/-- **Brouwer's Invariance of Domain**: If an `m`-manifold `M` is homeomorphic to a nonempty open
subset `W` of an `n`-manifold `N`, then `m = n`. -/
theorem open_embedding_dim_eq
    {M N : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
    {m n : ℕ} [ChartedSpace (Euc m) M] [ChartedSpace (Euc n) N]
    {W : Set N} (hW_open : IsOpen W) (hW_ne : W.Nonempty)
    (ψ : M ≃ₜ W) : m = n := by
  obtain ⟨y₀, hy₀W⟩ := hW_ne
  let x₀ : M := ψ.symm ⟨y₀, hy₀W⟩
  have hψx₀ : (ψ x₀).1 = y₀ := by simp [x₀]
  -- Case n = 0: W is discrete, so M is discrete, forcing m = 0
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨B_N, e_N, _, hBN_W, heN0, hBN_int_open⟩ := exists_closedBall_in_open (m := 0) hW_open hy₀W
    -- In Euc 0, ClosedBallEuc 0 is a singleton, so B_N = {y₀} and int(B_N) = {y₀} is open in N
    have hy₀_open : IsOpen ({y₀} : Set N) := by
      have heq : (Subtype.val : ↥B_N → N) '' (e_N '' (SphereInBall 0)ᶜ) = {y₀} := by
        ext z
        simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, ⟨x, _, rfl⟩, rfl⟩
          have hx0 : x = ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := by
            apply Subtype.ext; exact Subsingleton.elim _ _
          rw [hx0, heN0]
        · rintro rfl
          refine ⟨e_N ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
            ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, ?_, rfl⟩, heN0⟩
          simp [SphereInBall]
      rwa [← heq]
    have hx₀_open : IsOpen ({x₀} : Set M) := by
      have hpre : (Subtype.val ∘ ψ) ⁻¹' ({y₀} : Set N) = {x₀} := by
        ext x
        simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff]
        constructor
        · intro h
          have : ψ x = ⟨y₀, hy₀W⟩ := Subtype.ext h
          exact ψ.injective (this.trans (by simp [x₀]))
        · rintro rfl; exact hψx₀
      rw [← hpre]
      exact hy₀_open.preimage (continuous_subtype_val.comp ψ.continuous)
    -- Now inside a chart of M around x₀, {0} is open in Euc m, forcing m = 0
    obtain ⟨B_M, e_M, _, hBM_sub, heM0, hBM_int_open⟩ := exists_closedBall_in_open (m := m) hx₀_open rfl
    by_contra hm0
    have hm1 : 0 < m := Nat.pos_of_ne_zero hm0
    let v : Euc m := WithLp.toLp 2 (fun _ : Fin m => (1 : ℝ) / (2 * Real.sqrt m))
    have hv_norm : ‖v‖ = 1 / 2 := by
      rw [EuclideanSpace.norm_eq]
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
      have hsq : ∑ _i : Fin m, ‖(1 : ℝ) / (2 * Real.sqrt m)‖ ^ 2 = (1 / 2) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.norm_eq_abs, sq_abs, div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]
        field_simp
      change Real.sqrt (∑ _i : Fin m, ‖(1 : ℝ) / (2 * Real.sqrt m)‖ ^ 2) = 1 / 2
      rw [hsq, Real.sqrt_sq (by norm_num)]
    let xv : ↥(ClosedBallEuc m) := ⟨v, by rw [Metric.mem_closedBall, dist_zero_right, hv_norm]; norm_num⟩
    have hxv_eq : (e_M xv).1 = x₀ := hBM_sub (e_M xv).2
    have h0_eq : e_M xv = e_M ⟨0, Metric.mem_closedBall_self zero_le_one⟩ :=
      Subtype.ext (hxv_eq.trans heM0.symm)
    have hv0 : v = 0 := congrArg Subtype.val (e_M.injective h0_eq)
    rw [hv0, norm_zero] at hv_norm
    norm_num at hv_norm
  -- Main case: n ≥ 1
  -- Step 1: Closed ball B_N ⊆ W around y₀ with homeomorphism e_N : D^n ≃ₜ B_N
  obtain ⟨B_N, e_N, hBN_closed, hBN_W, heN0, hBN_int_open⟩ := exists_closedBall_in_open (m := n) hW_open hy₀W
  let U_N : Set N := (Subtype.val : ↥B_N → N) '' (e_N '' (SphereInBall n)ᶜ)
  have hy₀_UN : y₀ ∈ U_N := by
    refine ⟨e_N ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
      ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, ?_, rfl⟩, heN0⟩
    simp [SphereInBall]
  -- Step 2: Pull U_N back to M via ψ, pick closed ball B_M ⊆ ψ⁻¹(U_N) around x₀
  let U_M : Set M := (Subtype.val ∘ ψ) ⁻¹' U_N
  have hUM_open : IsOpen U_M := hBN_int_open.preimage (continuous_subtype_val.comp ψ.continuous)
  have hx₀_UM : x₀ ∈ U_M := by change (ψ x₀).1 ∈ U_N; rw [hψx₀]; exact hy₀_UN
  obtain ⟨B_M, e_M, hBM_closed, hBM_UM, heM0, hBM_int_open⟩ := exists_closedBall_in_open (m := m) hUM_open hx₀_UM
  -- Step 3: Push B_M and its open interior into D^n via e_N.symm ∘ ψ
  let int_M : Set M := (Subtype.val : ↥B_M → M) '' (e_M '' (SphereInBall m)ᶜ)
  have hintM_sub_BM : int_M ⊆ B_M := by rintro _ ⟨b, _, rfl⟩; exact b.2
  have hintM_open_W : IsOpen ((Subtype.val : ↥W → N) '' (ψ '' int_M)) := by
    have h1 : IsOpen (ψ '' int_M) := ψ.isOpenMap int_M hBM_int_open
    exact hW_open.isOpenMap_subtype_val _ h1
  let f_MN : ↥B_M → ↥(ClosedBallEuc n) := fun b =>
    e_N.symm ⟨(ψ b.1).1, by
      have hmem : (ψ b.1).1 ∈ U_N := hBM_UM b.2
      rcases hmem with ⟨z, _, hEq⟩
      rw [← hEq]; exact z.2⟩
  have hfMN_cont : Continuous f_MN :=
    e_N.symm.continuous.comp (Continuous.subtype_mk
      (continuous_subtype_val.comp (ψ.continuous.comp continuous_subtype_val)) _)
  let O_D : Set ↥(ClosedBallEuc n) :=
    (Subtype.val ∘ e_N) ⁻¹' ((Subtype.val : ↥W → N) '' (ψ '' int_M))
  have hOD_open : IsOpen O_D :=
    hintM_open_W.preimage (continuous_subtype_val.comp e_N.continuous)
  have h0_OD : (⟨0, Metric.mem_closedBall_self zero_le_one⟩ : ↥(ClosedBallEuc n)) ∈ O_D := by
    simp only [O_D, Set.mem_preimage, Function.comp_apply, heN0]
    refine ⟨ψ x₀, ⟨x₀, ?_, rfl⟩, hψx₀⟩
    refine ⟨e_M ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
      ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, ?_, rfl⟩, heM0⟩
    simp [SphereInBall]
  -- Pick 0 < r < 1 such that openBall 0 r ⊆ O_D
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hOD_open
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ h0_OD
  let r : ℝ := min (1 / 2) (ε / 2)
  have hr0 : 0 < r := lt_min (by norm_num) (half_pos hε_pos)
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hrε : r < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_pos)
  let A_M : Set ↥(ClosedBallEuc n) := O_Dᶜ
  let A_r : Set ↥(ClosedBallEuc n) := {x : ↥(ClosedBallEuc n) | r ≤ ‖x.1‖}
  have hAM_closed : IsClosed A_M := hOD_open.isClosed_compl
  have hS_AM : SphereInBall n ⊆ A_M := by
    intro x hx hxOD
    rcases hxOD with ⟨w, ⟨z, hz_int, rfl⟩, hEq⟩
    have hz_UN : (ψ z).1 ∈ U_N := hBM_UM (hintM_sub_BM hz_int)
    rw [hEq] at hz_UN
    rcases hz_UN with ⟨b, ⟨y, hy_not_sph, rfl⟩, hEq2⟩
    have hxy : x = y := e_N.injective (Subtype.ext hEq2.symm)
    exact hy_not_sph (hxy ▸ hx)
  have hAM_Ar : A_M ⊆ A_r := by
    intro x hxAM
    change r ≤ ‖x.1‖
    by_contra hlt
    push Not at hlt
    have hx_ball : x ∈ Metric.ball (⟨0, Metric.mem_closedBall_self zero_le_one⟩ : ↥(ClosedBallEuc n)) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
      exact lt_trans hlt hrε
    exact hxAM (hε_sub hx_ball)
  -- Step 4: Excision on f_MN ∘ e_M : (D^m, S^{m-1}) → (D^n, A_M)
  let g : ↥(ClosedBallEuc m) → ↥(ClosedBallEuc n) := f_MN ∘ e_M
  have hg_cont : Continuous g := hfMN_cont.comp e_M.continuous
  have hg_maps : g '' SphereInBall m ⊆ A_M := by
    rintro _ ⟨x, hx, rfl⟩ hxOD
    rcases hxOD with ⟨w, ⟨z, ⟨b, ⟨x', hx'_not_sph, rfl⟩, rfl⟩, rfl⟩, hEq⟩
    have heq_N : (ψ (e_M x).1).1 = (ψ (e_M x').1).1 := by
      have h1 : (e_N (g x)).1 = (ψ (e_M x).1).1 := by
        simp only [g, Function.comp_apply, f_MN, e_N.apply_symm_apply]
      rw [← h1]; exact hEq.symm
    have hxx' : x = x' := e_M.injective (Subtype.ext (ψ.injective (Subtype.ext heq_N)))
    exact hx'_not_sph (hxx' ▸ hx)
  have hg_bij : Set.BijOn g (SphereInBall m)ᶜ A_Mᶜ := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [A_M, compl_compl, O_D, Set.mem_preimage, Function.comp_apply]
      have h1 : (e_N (g x)).1 = (ψ (e_M x).1).1 := by
        simp only [g, Function.comp_apply, f_MN, e_N.apply_symm_apply]
      rw [h1]
      exact ⟨ψ (e_M x).1, ⟨(e_M x).1, ⟨e_M x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    · intro x₁ _ x₂ _ hEq
      have h1 : (e_N (g x₁)).1 = (e_N (g x₂)).1 := congrArg (fun z => (e_N z).1) hEq
      simp only [g, Function.comp_apply, f_MN, e_N.apply_symm_apply] at h1
      exact e_M.injective (Subtype.ext (ψ.injective (Subtype.ext h1)))
    · intro y hy
      have hyOD : y ∈ O_D := by simpa [A_M] using hy
      rcases hyOD with ⟨w, ⟨z, ⟨b, ⟨x, hx_not_sph, rfl⟩, rfl⟩, rfl⟩, hEq⟩
      refine ⟨x, hx_not_sph, ?_⟩
      apply e_N.injective
      apply Subtype.ext
      simp only [g, Function.comp_apply, f_MN, e_N.apply_symm_apply]
      exact hEq
  have hExc_bij := AS_strong_excision (isClosed_sphereInBall m) hAM_closed g hg_cont hg_maps hg_bij n
  -- Step 5: Factor the annulus isomorphism H^n(D^n, A_r) → H^n(D^n, S^{n-1}) through H^n(D^n, A_M)
  have hAnn_bij := AS_relCohom_closedBall_annulus_bijective n r hr0 hr1 n
  have hfac :
      AS_RelMap (A := SphereInBall n) (B := A_r)
        (id : ↥(ClosedBallEuc n) → ↥(ClosedBallEuc n)) continuous_id
        (by rintro _ ⟨x, hx, rfl⟩; exact hAM_Ar (hS_AM hx)) n =
      (AS_RelMap (A := SphereInBall n) (B := A_M)
        (id : ↥(ClosedBallEuc n) → ↥(ClosedBallEuc n)) continuous_id
        (by simpa using hS_AM) n).comp
      (AS_RelMap (A := A_M) (B := A_r)
        (id : ↥(ClosedBallEuc n) → ↥(ClosedBallEuc n)) continuous_id
        (by simpa using hAM_Ar) n) :=
    AS_RelMap_comp (id : ↥(ClosedBallEuc n) → ↥(ClosedBallEuc n)) continuous_id (by simpa using hAM_Ar)
      (id : ↥(ClosedBallEuc n) → ↥(ClosedBallEuc n)) continuous_id (by simpa using hS_AM) n
  -- If m ≠ n, then H^n(D^m, S^{m-1}) is Subsingleton, hence H^n(D^n, A_M) is Subsingleton,
  -- contradicting surjectivity onto H^n(D^n, S^{n-1}) ≃ ZMod 2!
  by_contra hmn
  have hSub_m : Subsingleton (AS_RelCohom ↥(ClosedBallEuc m) (SphereInBall m) n) :=
    AS_relCohom_closedBall_sphere_subsingleton m n (Ne.symm hmn)
  have hSub_AM : Subsingleton (AS_RelCohom ↥(ClosedBallEuc n) A_M n) :=
    (LinearEquiv.ofBijective _ hExc_bij).toEquiv.subsingleton
  let e_n := AS_relCohom_closedBall_sphere_equiv n
  let a := e_n.symm 0
  let b := e_n.symm 1
  have hab : a ≠ b := fun h => zero_ne_one (e_n.symm.injective h)
  obtain ⟨u, hu⟩ := hAnn_bij.2 a
  obtain ⟨v, hv⟩ := hAnn_bij.2 b
  rw [hfac] at hu hv
  have hEq_ab : a = b := by
    rw [← hu, ← hv]
    simp only [LinearMap.comp_apply]
    congr 1
    exact Subsingleton.elim _ _
  exact hab hEq_ab

end BallAndSphereCohomology


end ScottishBook166
