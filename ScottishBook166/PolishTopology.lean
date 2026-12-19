import ChallengeDefs
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Polish Topology on `Homeo(N)` and `G^N_g` (Lemma 2.2) and the Damping Lemma (Lemma 3.1)

This file establishes:
1. **Lemma 2.2**: For any locally compact, second-countable, Hausdorff topological space `N`,
   the one-point compactification `OnePoint N` is compact metrizable (by Urysohn's metrization
   theorem), and the metric
   `ρ(h₁, h₂) = sup_{x ∈ OnePoint N} d(h₁⁺ x, h₂⁺ x) + sup_{y ∈ OnePoint N} d((h₁⁻¹)⁺ y, (h₂⁻¹)⁺ y)`
   defines a Polish topological group topology `homeoPolishTopology N` on `N ≃ₜ N` in which
   evaluation `(h, x) ↦ h x` and inverse evaluation `(h, y) ↦ h.symm y` are jointly continuous,
   and `InvarianceGroup g` is a closed (hence Polish and separable) subgroup for every `g : C(N, ℝ)`.
2. **Lemma 3.1 (Damping Lemma)**: Given a monolithic subgroup `S ≤ InvarianceGroup g` containing
   a nontrivial continuous path starting at `1`, there exists a unique constant `c₀ : ℝ` such that
   `g` equals `c₀` on the open support `openSupport S` and `openSupport S ⊆ interior (g ⁻¹' {c₀})`.
-/

namespace ScottishBook166

open Topology TopologicalSpace Filter Set

section OnePointMetrizable

/-- The one-point compactification of a locally compact, second-countable, Hausdorff space
is second-countable. -/
private theorem secondCountableTopology_onePoint
    (N : Type*) [TopologicalSpace N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [T2Space N] : SecondCountableTopology (OnePoint N) := by
  let K : CompactExhaustion N := CompactExhaustion.choice N
  let B : Set (Set N) := countableBasis N
  let ℬ : Set (Set (OnePoint N)) :=
    (((↑) : N → OnePoint N) '' ·) '' B ∪
      Set.range (fun n : ℕ => (((↑) : N → OnePoint N) '' K n)ᶜ)
  have hℬ_count : ℬ.Countable := by
    refine Set.Countable.union ?_ (Set.countable_range _)
    exact (countable_countableBasis N).image _
  have hℬ_basis : IsTopologicalBasis ℬ := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro u (⟨V, hV, rfl⟩ | ⟨n, rfl⟩)
      · exact OnePoint.isOpen_image_coe.mpr (isOpen_of_mem_countableBasis hV)
      · rw [OnePoint.isOpen_iff_of_mem (by simp)]
        have hpre : ((↑) : N → OnePoint N) ⁻¹' (((↑) : N → OnePoint N) '' K n)ᶜ = (K n)ᶜ := by
          ext x
          simp [OnePoint.coe_injective.mem_set_image]
        rw [hpre, compl_compl]
        exact ⟨(K.isCompact n).isClosed, K.isCompact n⟩
    · intro x W hxW hW
      cases x with
      | infty =>
        have hcomp : IsCompact (((↑) : N → OnePoint N) ⁻¹' W)ᶜ :=
          ((OnePoint.isOpen_iff_of_mem hxW).mp hW).2
        obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hcomp
        refine ⟨(((↑) : N → OnePoint N) '' K n)ᶜ, Or.inr ⟨n, rfl⟩, ?_, ?_⟩
        · simp
        · intro y hy
          cases y with
          | infty => exact hxW
          | coe a =>
            by_contra haW
            have haK : a ∈ K n := hn haW
            exact hy ⟨a, haK, rfl⟩
      | coe a =>
        have hpre_open : IsOpen (((↑) : N → OnePoint N) ⁻¹' W) :=
          hW.preimage OnePoint.continuous_coe
        have ha_mem : a ∈ ((↑) : N → OnePoint N) ⁻¹' W := hxW
        obtain ⟨V, hVB, haV, hVW⟩ :=
          (isBasis_countableBasis N).exists_subset_of_mem_open ha_mem hpre_open
        refine ⟨((↑) : N → OnePoint N) '' V, Or.inl ⟨V, hVB, rfl⟩, ⟨a, haV, rfl⟩, ?_⟩
        rintro _ ⟨b, hbV, rfl⟩
        exact hVW hbV
  exact ⟨⟨ℬ, hℬ_count, hℬ_basis.eq_generateFrom⟩⟩

/-- A compatible metric space structure on `OnePoint N` obtained via Urysohn's metrization
theorem. Its induced topology is definitionally the `OnePoint N` topology. -/
@[instance_reducible]
private noncomputable def onePointMetricSpace
    (N : Type*) [TopologicalSpace N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [T2Space N] : MetricSpace (OnePoint N) :=
  haveI : SecondCountableTopology (OnePoint N) := secondCountableTopology_onePoint N
  haveI : MetrizableSpace (OnePoint N) := metrizableSpace_of_t3_secondCountable (OnePoint N)
  metrizableSpaceMetric (OnePoint N)

end OnePointMetrizable

section HomeoPolish

/-- Extension of `h : N ≃ₜ N` to a continuous self-map of `OnePoint N` fixing `OnePoint.infty`. -/
private def toOnePointMap {N : Type*} [TopologicalSpace N] (h : N ≃ₜ N) :
    C(OnePoint N, OnePoint N) :=
  ⟨Homeomorph.onePointCongr h, (Homeomorph.onePointCongr h).continuous⟩

@[simp]
private lemma toOnePointMap_coe {N : Type*} [TopologicalSpace N] (h : N ≃ₜ N) (x : N) :
    toOnePointMap h (x : OnePoint N) = (h x : OnePoint N) :=
  rfl

@[simp]
private lemma toOnePointMap_infty {N : Type*} [TopologicalSpace N] (h : N ≃ₜ N) :
    toOnePointMap h (OnePoint.infty : OnePoint N) = OnePoint.infty :=
  rfl

private lemma toOnePointMap_mul {N : Type*} [TopologicalSpace N] (h₁ h₂ : N ≃ₜ N) :
    toOnePointMap (h₁ * h₂) = (toOnePointMap h₁).comp (toOnePointMap h₂) := by
  ext x
  cases x <;> rfl

private lemma toOnePointMap_one {N : Type*} [TopologicalSpace N] :
    toOnePointMap (1 : N ≃ₜ N) = ContinuousMap.id (OnePoint N) := by
  ext x
  cases x <;> rfl

/-- The diagonal embedding `h ↦ (h⁺, (h⁻¹)⁺)` of `N ≃ₜ N` into
`C(OnePoint N, OnePoint N) × C(OnePoint N, OnePoint N)`. -/
private def homeoToProdOnePoint (N : Type*) [TopologicalSpace N] (h : N ≃ₜ N) :
    C(OnePoint N, OnePoint N) × C(OnePoint N, OnePoint N) :=
  (toOnePointMap h, toOnePointMap h.symm)

private lemma injective_homeoToProdOnePoint (N : Type*) [TopologicalSpace N] :
    Function.Injective (homeoToProdOnePoint N) := by
  intro h₁ h₂ h
  have h1 : toOnePointMap h₁ = toOnePointMap h₂ := congrArg Prod.fst h
  ext x
  have hx := congrArg (fun f : C(OnePoint N, OnePoint N) => f (x : OnePoint N)) h1
  exact OnePoint.coe_injective hx

private lemma range_homeoToProdOnePoint (N : Type*) [TopologicalSpace N] :
    Set.range (homeoToProdOnePoint N) =
      {p : C(OnePoint N, OnePoint N) × C(OnePoint N, OnePoint N) |
        p.1.comp p.2 = ContinuousMap.id _ ∧
        p.2.comp p.1 = ContinuousMap.id _ ∧
        p.1 OnePoint.infty = OnePoint.infty} := by
  ext ⟨f, g⟩
  constructor
  · rintro ⟨h, hEq⟩
    have hf : toOnePointMap h = f := congrArg Prod.fst hEq
    have hg : toOnePointMap h.symm = g := congrArg Prod.snd hEq
    refine ⟨?_, ?_, ?_⟩
    · rw [← hf, ← hg, ← toOnePointMap_mul]
      have : h * h.symm = 1 := mul_inv_cancel h
      rw [this, toOnePointMap_one]
    · rw [← hf, ← hg, ← toOnePointMap_mul]
      have : h.symm * h = 1 := inv_mul_cancel h
      rw [this, toOnePointMap_one]
    · rw [← hf, toOnePointMap_infty]
  · rintro ⟨hfg, hgf, hfinf⟩
    have hginf : g OnePoint.infty = OnePoint.infty := by
      have h1 : (g.comp f) OnePoint.infty = OnePoint.infty := by rw [hgf]; rfl
      simpa [ContinuousMap.comp_apply, hfinf] using h1
    have hf_ne : ∀ x : N, f (x : OnePoint N) ≠ OnePoint.infty := by
      intro x hx
      have h1 : g (f (x : OnePoint N)) = (x : OnePoint N) := by
        simpa [ContinuousMap.comp_apply] using
          congrArg (fun u : C(OnePoint N, OnePoint N) => u (x : OnePoint N)) hgf
      rw [hx, hginf] at h1
      exact OnePoint.infty_ne_coe x h1
    have hg_ne : ∀ x : N, g (x : OnePoint N) ≠ OnePoint.infty := by
      intro x hx
      have h1 : f (g (x : OnePoint N)) = (x : OnePoint N) := by
        simpa [ContinuousMap.comp_apply] using
          congrArg (fun u : C(OnePoint N, OnePoint N) => u (x : OnePoint N)) hfg
      rw [hx, hfinf] at h1
      exact OnePoint.infty_ne_coe x h1
    let toFun : N → N := fun x =>
      Classical.choose (OnePoint.ne_infty_iff_exists.mp (hf_ne x))
    let invFun : N → N := fun x =>
      Classical.choose (OnePoint.ne_infty_iff_exists.mp (hg_ne x))
    have hto : ∀ x : N, (toFun x : OnePoint N) = f (x : OnePoint N) := fun x =>
      Classical.choose_spec (OnePoint.ne_infty_iff_exists.mp (hf_ne x))
    have hinv : ∀ x : N, (invFun x : OnePoint N) = g (x : OnePoint N) := fun x =>
      Classical.choose_spec (OnePoint.ne_infty_iff_exists.mp (hg_ne x))
    have hleft : Function.LeftInverse invFun toFun := by
      intro x
      apply OnePoint.coe_injective
      rw [hinv, hto]
      simpa [ContinuousMap.comp_apply] using
        congrArg (fun u : C(OnePoint N, OnePoint N) => u (x : OnePoint N)) hgf
    have hright : Function.RightInverse invFun toFun := by
      intro x
      apply OnePoint.coe_injective
      rw [hto, hinv]
      simpa [ContinuousMap.comp_apply] using
        congrArg (fun u : C(OnePoint N, OnePoint N) => u (x : OnePoint N)) hfg
    have hcont_to : Continuous toFun := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
      have hEq : ((↑) : N → OnePoint N) ∘ toFun = f ∘ ((↑) : N → OnePoint N) := by
        funext x; exact hto x
      rw [hEq]
      exact f.continuous.comp OnePoint.continuous_coe
    have hcont_inv : Continuous invFun := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
      have hEq : ((↑) : N → OnePoint N) ∘ invFun = g ∘ ((↑) : N → OnePoint N) := by
        funext x; exact hinv x
      rw [hEq]
      exact g.continuous.comp OnePoint.continuous_coe
    let h : N ≃ₜ N :=
      { toFun := toFun
        invFun := invFun
        left_inv := hleft
        right_inv := hright
        continuous_toFun := hcont_to
        continuous_invFun := hcont_inv }
    refine ⟨h, Prod.ext ?_ ?_⟩
    · ext x
      cases x with
      | infty => exact hfinf.symm
      | coe a => exact hto a
    · ext x
      cases x with
      | infty => exact hginf.symm
      | coe a => exact hinv a

private lemma isClosed_range_homeoToProdOnePoint
    (N : Type*) [TopologicalSpace N] [LocallyCompactSpace N] [T2Space N] :
    IsClosed (Set.range (homeoToProdOnePoint N)) := by
  rw [range_homeoToProdOnePoint]
  have : T2Space (OnePoint N) := inferInstance
  have : LocallyCompactSpace (OnePoint N) := inferInstance
  have h1 : IsClosed {p : C(OnePoint N, OnePoint N) × C(OnePoint N, OnePoint N) |
      p.1.comp p.2 = ContinuousMap.id _} :=
    isClosed_eq (ContinuousMap.continuous_comp'.comp continuous_swap) continuous_const
  have h2 : IsClosed {p : C(OnePoint N, OnePoint N) × C(OnePoint N, OnePoint N) |
      p.2.comp p.1 = ContinuousMap.id _} :=
    isClosed_eq ContinuousMap.continuous_comp' continuous_const
  have h3 : IsClosed {p : C(OnePoint N, OnePoint N) × C(OnePoint N, OnePoint N) |
      p.1 OnePoint.infty = OnePoint.infty} :=
    isClosed_eq ((continuous_eval_const OnePoint.infty).comp continuous_fst) continuous_const
  exact h1.inter (h2.inter h3)

/-- The complete separable metric
`ρ(h₁, h₂) = sup_{x ∈ OnePoint N} d(h₁⁺ x, h₂⁺ x) + sup_{y ∈ OnePoint N} d((h₁⁻¹)⁺ y, (h₂⁻¹)⁺ y)`
on `N ≃ₜ N`. -/
@[instance_reducible]
noncomputable def homeoPolishMetricSpace
    (N : Type*) [TopologicalSpace N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [T2Space N] : MetricSpace (N ≃ₜ N) :=
  letI : MetricSpace (OnePoint N) := onePointMetricSpace N
  letI : MetricSpace C(OnePoint N, OnePoint N) := ContinuousMap.instMetricSpace (OnePoint N)
  { dist := fun h₁ h₂ =>
      dist (toOnePointMap h₁) (toOnePointMap h₂) +
        dist (toOnePointMap h₁.symm) (toOnePointMap h₂.symm)
    dist_self := fun h => by simp
    dist_comm := fun h₁ h₂ => by rw [dist_comm, dist_comm (toOnePointMap h₁.symm)]
    dist_triangle := fun h₁ h₂ h₃ => by
      have d1 := dist_triangle (toOnePointMap h₁) (toOnePointMap h₂) (toOnePointMap h₃)
      have d2 := dist_triangle (toOnePointMap h₁.symm) (toOnePointMap h₂.symm) (toOnePointMap h₃.symm)
      linarith
    eq_of_dist_eq_zero := fun {h₁ h₂} hdist => by
      have h1 : dist (toOnePointMap h₁) (toOnePointMap h₂) = 0 := by
        have hnn1 : 0 ≤ dist (toOnePointMap h₁) (toOnePointMap h₂) := dist_nonneg
        have hnn2 : 0 ≤ dist (toOnePointMap h₁.symm) (toOnePointMap h₂.symm) := dist_nonneg
        linarith
      have h2 : dist (toOnePointMap h₁.symm) (toOnePointMap h₂.symm) = 0 := by
        have hnn1 : 0 ≤ dist (toOnePointMap h₁) (toOnePointMap h₂) := dist_nonneg
        have hnn2 : 0 ≤ dist (toOnePointMap h₁.symm) (toOnePointMap h₂.symm) := dist_nonneg
        linarith
      exact injective_homeoToProdOnePoint N
        (Prod.ext (dist_eq_zero.mp h1) (dist_eq_zero.mp h2)) }

/-- **Lemma 2.2 (Polish topology on `Homeo(N)`)**:
The topology on `N ≃ₜ N` induced by the metric
`ρ(h₁, h₂) = sup_{x ∈ OnePoint N} d(h₁⁺ x, h₂⁺ x) + sup_{y ∈ OnePoint N} d((h₁⁻¹)⁺ y, (h₂⁻¹)⁺ y)`. -/
@[instance_reducible]
noncomputable def homeoPolishTopology
    (N : Type*) [TopologicalSpace N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [T2Space N] : TopologicalSpace (N ≃ₜ N) :=
  (homeoPolishMetricSpace N).toUniformSpace.toTopologicalSpace

private lemma isInducing_homeoToProdOnePoint
    (N : Type*) [TopologicalSpace N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [T2Space N] :
    @IsInducing (N ≃ₜ N) (C(OnePoint N, OnePoint N) × C(OnePoint N, OnePoint N))
      (homeoPolishTopology N) _ (homeoToProdOnePoint N) := by
  let : MetricSpace (OnePoint N) := onePointMetricSpace N
  let : MetricSpace C(OnePoint N, OnePoint N) := ContinuousMap.instMetricSpace (OnePoint N)
  let : MetricSpace (N ≃ₜ N) := homeoPolishMetricSpace N
  have hunif : IsUniformInducing (homeoToProdOnePoint N) := by
    rw [Metric.isUniformInducing_iff]
    constructor
    · rw [Metric.uniformContinuous_iff]
      intro ε hε
      refine ⟨ε, hε, fun {h₁ h₂} hlt => ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      dsimp [homeoToProdOnePoint]
      have hnn1 : 0 ≤ dist (toOnePointMap h₁) (toOnePointMap h₂) := dist_nonneg
      have hnn2 : 0 ≤ dist (toOnePointMap h₁.symm) (toOnePointMap h₂.symm) := dist_nonneg
      change dist (toOnePointMap h₁) (toOnePointMap h₂) +
        dist (toOnePointMap h₁.symm) (toOnePointMap h₂.symm) < ε at hlt
      exact ⟨by linarith, by linarith⟩
    · intro ε hε
      refine ⟨ε / 2, half_pos hε, fun {h₁ h₂} hlt => ?_⟩
      rw [Prod.dist_eq, max_lt_iff] at hlt
      dsimp [homeoToProdOnePoint] at hlt
      change dist (toOnePointMap h₁) (toOnePointMap h₂) +
        dist (toOnePointMap h₁.symm) (toOnePointMap h₂.symm) < ε
      linarith
  exact hunif.isInducing

private lemma isClosedEmbedding_homeoToProdOnePoint
    (N : Type*) [TopologicalSpace N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [T2Space N] :
    @IsClosedEmbedding (N ≃ₜ N) (C(OnePoint N, OnePoint N) × C(OnePoint N, OnePoint N))
      (homeoPolishTopology N) _ (homeoToProdOnePoint N) := by
  let : TopologicalSpace (N ≃ₜ N) := homeoPolishTopology N
  exact ⟨⟨isInducing_homeoToProdOnePoint N, injective_homeoToProdOnePoint N⟩,
    isClosed_range_homeoToProdOnePoint N⟩

/-- **Lemma 2.2**: `(N ≃ₜ N, homeoPolishTopology N)` is a Polish space. -/
theorem polishSpace_homeoPolish
    (N : Type*) [TopologicalSpace N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [T2Space N] :
    @PolishSpace (N ≃ₜ N) (homeoPolishTopology N) := by
  have : SecondCountableTopology (OnePoint N) := secondCountableTopology_onePoint N
  let : MetricSpace (OnePoint N) := onePointMetricSpace N
  let : MetricSpace C(OnePoint N, OnePoint N) := ContinuousMap.instMetricSpace (OnePoint N)
  let : TopologicalSpace (N ≃ₜ N) := homeoPolishTopology N
  have : CompleteSpace (OnePoint N) := inferInstance
  have : CompleteSpace C(OnePoint N, OnePoint N) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (OnePoint N) (OnePoint N)).completeSpace_iff.mpr
      inferInstance
  have : SecondCountableTopology C(OnePoint N, OnePoint N) :=
    ContinuousMap.instSecondCountableTopology
  have : PolishSpace C(OnePoint N, OnePoint N) := inferInstance
  have : PolishSpace (C(OnePoint N, OnePoint N) × C(OnePoint N, OnePoint N)) := inferInstance
  exact (isClosedEmbedding_homeoToProdOnePoint N).polishSpace

/-- **Lemma 2.2**: `(N ≃ₜ N, homeoPolishTopology N)` is a separable space. -/
theorem separableSpace_homeoPolish
    (N : Type*) [TopologicalSpace N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [T2Space N] :
    @SeparableSpace (N ≃ₜ N) (homeoPolishTopology N) := by
  let : TopologicalSpace (N ≃ₜ N) := homeoPolishTopology N
  have : PolishSpace (N ≃ₜ N) := polishSpace_homeoPolish N
  infer_instance

/-- **Lemma 2.2**: `(N ≃ₜ N, homeoPolishTopology N)` is a topological group. -/
theorem isTopologicalGroup_homeoPolish
    (N : Type*) [TopologicalSpace N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [T2Space N] :
    @IsTopologicalGroup (N ≃ₜ N) (homeoPolishTopology N) _ := by
  let : TopologicalSpace (N ≃ₜ N) := homeoPolishTopology N
  have hEmb := isClosedEmbedding_homeoToProdOnePoint N
  have hInd := hEmb.isInducing
  have hCont := hEmb.continuous
  have : LocallyCompactSpace (OnePoint N) := inferInstance
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · rw [hInd.continuous_iff]
    have hEq : homeoToProdOnePoint N ∘ (fun p : (N ≃ₜ N) × (N ≃ₜ N) => p.1 * p.2) =
        fun p : (N ≃ₜ N) × (N ≃ₜ N) =>
          ((homeoToProdOnePoint N p.1).1.comp (homeoToProdOnePoint N p.2).1,
           (homeoToProdOnePoint N p.2).2.comp (homeoToProdOnePoint N p.1).2) := by
      funext ⟨h₁, h₂⟩
      refine Prod.ext ?_ ?_
      · exact toOnePointMap_mul h₁ h₂
      · exact toOnePointMap_mul h₂.symm h₁.symm
    rw [hEq]
    refine Continuous.prodMk ?_ ?_
    · exact ContinuousMap.continuous_comp'.comp
        ((continuous_fst.comp (hCont.comp continuous_snd)).prodMk
          (continuous_fst.comp (hCont.comp continuous_fst)))
    · exact ContinuousMap.continuous_comp'.comp
        ((continuous_snd.comp (hCont.comp continuous_fst)).prodMk
          (continuous_snd.comp (hCont.comp continuous_snd)))
  · rw [hInd.continuous_iff]
    have hEq : homeoToProdOnePoint N ∘ (Inv.inv : (N ≃ₜ N) → (N ≃ₜ N)) =
        Prod.swap ∘ homeoToProdOnePoint N := by
      funext h
      rfl
    rw [hEq]
    exact continuous_swap.comp hCont

/-- **Lemma 2.2(a)**: The evaluation map `(h, x) ↦ h x` is jointly continuous on
`(N ≃ₜ N) × N` with `homeoPolishTopology N`. -/
theorem continuous_eval_homeoPolish
    (N : Type*) [TopologicalSpace N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [T2Space N] :
    @Continuous ((N ≃ₜ N) × N) N (@instTopologicalSpaceProd _ _ (homeoPolishTopology N) _) _
      (fun p => p.1 p.2) := by
  let : TopologicalSpace (N ≃ₜ N) := homeoPolishTopology N
  have : LocallyCompactSpace (OnePoint N) := inferInstance
  have hCont := (isClosedEmbedding_homeoToProdOnePoint N).continuous
  rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
  have hEq : ((↑) : N → OnePoint N) ∘ (fun p : (N ≃ₜ N) × N => p.1 p.2) =
      fun p : (N ≃ₜ N) × N => (homeoToProdOnePoint N p.1).1 (p.2 : OnePoint N) := by
    funext ⟨h, x⟩
    rfl
  rw [hEq]
  exact continuous_eval.comp
    ((continuous_fst.comp (hCont.comp continuous_fst)).prodMk
      (OnePoint.continuous_coe.comp continuous_snd))

/-- **Lemma 2.2(a)**: The inverse evaluation map `(h, y) ↦ h.symm y` is jointly continuous on
`(N ≃ₜ N) × N` with `homeoPolishTopology N`. -/
theorem continuous_eval_inv_homeoPolish
    (N : Type*) [TopologicalSpace N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [T2Space N] :
    @Continuous ((N ≃ₜ N) × N) N (@instTopologicalSpaceProd _ _ (homeoPolishTopology N) _) _
      (fun p => p.1.symm p.2) := by
  let : TopologicalSpace (N ≃ₜ N) := homeoPolishTopology N
  have : LocallyCompactSpace (OnePoint N) := inferInstance
  have hCont := (isClosedEmbedding_homeoToProdOnePoint N).continuous
  rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
  have hEq : ((↑) : N → OnePoint N) ∘ (fun p : (N ≃ₜ N) × N => p.1.symm p.2) =
      fun p : (N ≃ₜ N) × N => (homeoToProdOnePoint N p.1).2 (p.2 : OnePoint N) := by
    funext ⟨h, x⟩
    rfl
  rw [hEq]
  exact continuous_eval.comp
    ((continuous_snd.comp (hCont.comp continuous_fst)).prodMk
      (OnePoint.continuous_coe.comp continuous_snd))

/-- **Lemma 2.2(b)**: The invariance group `InvarianceGroup g` is a closed subgroup of
`(N ≃ₜ N, homeoPolishTopology N)`. -/
theorem isClosed_invarianceGroup
    {N : Type*} [TopologicalSpace N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [T2Space N] (g : C(N, ℝ)) :
    @IsClosed (N ≃ₜ N) (homeoPolishTopology N) (InvarianceGroup g : Set (N ≃ₜ N)) := by
  let : TopologicalSpace (N ≃ₜ N) := homeoPolishTopology N
  have hEq : (InvarianceGroup g : Set (N ≃ₜ N)) = ⋂ x : N, {h : N ≃ₜ N | g (h x) = g x} := by
    ext h
    simp [Set.mem_iInter]
    rfl
  rw [hEq]
  refine isClosed_iInter fun x => ?_
  have heval_x : Continuous (fun h : N ≃ₜ N => h x) :=
    (continuous_eval_homeoPolish N).comp (continuous_id.prodMk continuous_const)
  exact isClosed_eq (g.continuous.comp heval_x) continuous_const

/-- **Lemma 2.2(b)**: `InvarianceGroup g` is a Polish space with the subspace topology from
`homeoPolishTopology N`. -/
theorem polishSpace_invarianceGroup
    {N : Type*} [TopologicalSpace N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [T2Space N] (g : C(N, ℝ)) :
    @PolishSpace (InvarianceGroup g) (@instTopologicalSpaceSubtype _ _ (homeoPolishTopology N)) := by
  let : TopologicalSpace (N ≃ₜ N) := homeoPolishTopology N
  have : PolishSpace (N ≃ₜ N) := polishSpace_homeoPolish N
  exact (isClosed_invarianceGroup g).polishSpace

/-- **Lemma 2.2(b)**: `InvarianceGroup g` is a separable space with the subspace topology from
`homeoPolishTopology N`. -/
theorem separableSpace_invarianceGroup
    {N : Type*} [TopologicalSpace N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [T2Space N] (g : C(N, ℝ)) :
    @SeparableSpace (InvarianceGroup g) (@instTopologicalSpaceSubtype _ _ (homeoPolishTopology N)) := by
  let : TopologicalSpace (N ≃ₜ N) := homeoPolishTopology N
  have : PolishSpace (InvarianceGroup g) := polishSpace_invarianceGroup g
  infer_instance

end HomeoPolish

section DampingLemma

/-- The open support `U_S = {x ∈ N : ∃ h ∈ S, h(x) ≠ x}` of a set `S` of homeomorphisms of `N`. -/
def openSupport {N : Type*} [TopologicalSpace N] (S : Set (N ≃ₜ N)) : Set N :=
  {x | ∃ h ∈ S, h x ≠ x}

/-- The open support of any set of homeomorphisms of a Hausdorff space is open. -/
lemma isOpen_openSupport {N : Type*} [TopologicalSpace N] [T2Space N] (S : Set (N ≃ₜ N)) :
    IsOpen (openSupport S) := by
  have hEq : openSupport S = ⋃ h ∈ S, {x : N | h x ≠ x} := by
    ext x
    simp [openSupport]
  rw [hEq]
  exact isOpen_biUnion fun h _ => isOpen_ne_fun h.continuous continuous_id

/-- If `S` contains a non-identity homeomorphism, then `openSupport S` is nonempty. -/
lemma nonempty_openSupport {N : Type*} [TopologicalSpace N] {S : Set (N ≃ₜ N)}
    (hS : ∃ h ∈ S, h ≠ 1) : (openSupport S).Nonempty := by
  obtain ⟨h, hhS, hh1⟩ := hS
  have hne : ∃ x : N, h x ≠ x := by
    by_contra hall
    push Not at hall
    apply hh1
    ext x
    exact hall x
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, h, hhS, hx⟩

/-- **Lemma 3.1 (Damping Lemma)**:
Let `N` be a locally compact, second-countable, Hausdorff space, `g : C(N, ℝ)`, and
`S : Subgroup (InvarianceGroup g)` a monolithic subgroup (`∀ H ⊴ G^N_g, H ≠ ⊥ → S ≤ H`).
If there exists a continuous path `γ : [0, 1] → G^N_g` (with respect to the subspace topology of
`homeoPolishTopology N`) lying in `S` with `γ(0) = 1` and `γ(1) ≠ 1`, then there exists a unique
constant `c₀ : ℝ` such that `g(x) = c₀` for all `x ∈ openSupport S`, and moreover
`openSupport S ⊆ interior (g ⁻¹' {c₀})`. -/
theorem damping_lemma
    {N : Type*} [TopologicalSpace N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [T2Space N] (g : C(N, ℝ))
    (S : Subgroup (InvarianceGroup g))
    (hmono : ∀ H : Subgroup (InvarianceGroup g), H.Normal → H ≠ ⊥ → S ≤ H)
    (γ : Set.Icc (0 : ℝ) 1 → InvarianceGroup g)
    (hγ_cont : @Continuous (Set.Icc (0 : ℝ) 1) (InvarianceGroup g) _
      (@instTopologicalSpaceSubtype _ _ (homeoPolishTopology N)) γ)
    (hγ_mem : ∀ t, γ t ∈ S)
    (hγ0 : γ ⟨0, by norm_num⟩ = 1)
    (hγ1 : γ ⟨1, by norm_num⟩ ≠ 1) :
    ∃! c₀ : ℝ,
      (∀ x ∈ openSupport ((S.map (InvarianceGroup g).subtype : Subgroup (N ≃ₜ N)) : Set (N ≃ₜ N)),
        g x = c₀) ∧
      openSupport ((S.map (InvarianceGroup g).subtype : Subgroup (N ≃ₜ N)) : Set (N ≃ₜ N)) ⊆
        interior (g ⁻¹' {c₀}) := by
  let : TopologicalSpace (N ≃ₜ N) := homeoPolishTopology N
  set U : Set N :=
    openSupport ((S.map (InvarianceGroup g).subtype : Subgroup (N ≃ₜ N)) : Set (N ≃ₜ N))
  have h1_ne : ((γ ⟨1, by norm_num⟩ : InvarianceGroup g) : N ≃ₜ N) ≠ 1 := by
    intro h
    apply hγ1
    exact Subtype.ext h
  have hx0_ex : ∃ x₀ : N, ((γ ⟨1, by norm_num⟩ : InvarianceGroup g) : N ≃ₜ N) x₀ ≠ x₀ := by
    by_contra hall
    push Not at hall
    apply h1_ne
    ext x
    exact hall x
  obtain ⟨x₀, hx₀⟩ := hx0_ex
  set c₀ : ℝ := g x₀
  have hx₀_mem : x₀ ∈ U := by
    refine ⟨((γ ⟨1, by norm_num⟩ : InvarianceGroup g) : N ≃ₜ N), ?_, hx₀⟩
    exact ⟨γ ⟨1, by norm_num⟩, hγ_mem ⟨1, by norm_num⟩, rfl⟩
  have hconst : ∀ x ∈ U, g x = c₀ := by
    intro x hxU
    obtain ⟨h, hhS, hne⟩ := hxU
    obtain ⟨h', hh'S, rfl⟩ := hhS
    have hlt_all : ∀ ε : ℝ, 0 < ε → |g x - c₀| < ε := by
      intro ε hε
      let χ : ℝ → Set.Icc (0 : ℝ) 1 := fun r =>
        ⟨max 0 (1 - |r - c₀| / ε),
          le_max_left _ _,
          max_le (by norm_num) (by
            have hnn : 0 ≤ |r - c₀| / ε := div_nonneg (abs_nonneg _) hε.le
            linarith)⟩
      have hχ_cont : Continuous χ := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      have hχ_c0 : χ c₀ = ⟨1, by norm_num⟩ := by
        apply Subtype.ext
        simp [χ]
      have hχ_zero : ∀ r : ℝ, ε ≤ |r - c₀| → χ r = ⟨0, by norm_num⟩ := by
        intro r hr
        apply Subtype.ext
        have h1 : 1 ≤ |r - c₀| / ε := (one_le_div hε).mpr hr
        change max 0 (1 - |r - c₀| / ε) = 0
        exact max_eq_left (by linarith)
      let toFun : N → N := fun y => ((γ (χ (g y)) : InvarianceGroup g) : N ≃ₜ N) y
      let invFun : N → N := fun y => ((γ (χ (g y)) : InvarianceGroup g) : N ≃ₜ N).symm y
      have hto_g : ∀ y : N, g (toFun y) = g y := fun y => (γ (χ (g y))).2 y
      have hinv_g : ∀ y : N, g (invFun y) = g y := fun y =>
        ((InvarianceGroup g).inv_mem (γ (χ (g y))).2) y
      have hleft : Function.LeftInverse invFun toFun := by
        intro y
        change ((γ (χ (g (toFun y))) : InvarianceGroup g) : N ≃ₜ N).symm (toFun y) = y
        rw [hto_g y]
        exact ((γ (χ (g y)) : InvarianceGroup g) : N ≃ₜ N).symm_apply_apply y
      have hright : Function.RightInverse invFun toFun := by
        intro y
        change ((γ (χ (g (invFun y))) : InvarianceGroup g) : N ≃ₜ N) (invFun y) = y
        rw [hinv_g y]
        exact ((γ (χ (g y)) : InvarianceGroup g) : N ≃ₜ N).apply_symm_apply y
      have hγ_val_cont : Continuous (fun y : N => ((γ (χ (g y)) : InvarianceGroup g) : N ≃ₜ N)) :=
        continuous_subtype_val.comp (hγ_cont.comp (hχ_cont.comp g.continuous))
      have hcont_to : Continuous toFun :=
        (continuous_eval_homeoPolish N).comp (hγ_val_cont.prodMk continuous_id)
      have hcont_inv : Continuous invFun :=
        (continuous_eval_inv_homeoPolish N).comp (hγ_val_cont.prodMk continuous_id)
      let hTildeHomeo : N ≃ₜ N :=
        { toFun := toFun
          invFun := invFun
          left_inv := hleft
          right_inv := hright
          continuous_toFun := hcont_to
          continuous_invFun := hcont_inv }
      let hTilde : InvarianceGroup g := ⟨hTildeHomeo, hto_g⟩
      let Hε : Subgroup (InvarianceGroup g) :=
        { carrier := {φ : InvarianceGroup g | ∀ y : N, ε ≤ |g y - c₀| → (φ : N ≃ₜ N) y = y}
          mul_mem' := fun {φ₁ φ₂} hφ₁ hφ₂ y hy => by
            change (φ₁ : N ≃ₜ N) ((φ₂ : N ≃ₜ N) y) = y
            rw [hφ₂ y hy, hφ₁ y hy]
          one_mem' := fun _ _ => rfl
          inv_mem' := fun {φ} hφ y hy => by
            have h1 := hφ y hy
            have h2 := congrArg (fun z => (φ : N ≃ₜ N).symm z) h1
            simpa using h2.symm }
      have hHε_norm : Hε.Normal := by
        refine ⟨fun φ hφ α => ?_⟩
        intro y hy
        have hαy : g ((α : N ≃ₜ N).symm y) = g y := ((InvarianceGroup g).inv_mem α.2) y
        have hy' : ε ≤ |g ((α : N ≃ₜ N).symm y) - c₀| := by rwa [hαy]
        change (α : N ≃ₜ N) ((φ : N ≃ₜ N) ((α : N ≃ₜ N).symm y)) = y
        rw [hφ _ hy']
        exact (α : N ≃ₜ N).apply_symm_apply y
      have hhTilde_mem : hTilde ∈ Hε := by
        intro y hy
        change ((γ (χ (g y)) : InvarianceGroup g) : N ≃ₜ N) y = y
        rw [hχ_zero (g y) hy, hγ0]
        rfl
      have hhTilde_ne : hTilde ≠ 1 := by
        intro hEq
        have h0 := congrArg (fun φ : InvarianceGroup g => (φ : N ≃ₜ N) x₀) hEq
        change ((γ (χ (g x₀)) : InvarianceGroup g) : N ≃ₜ N) x₀ = x₀ at h0
        rw [show g x₀ = c₀ from rfl, hχ_c0] at h0
        exact hx₀ h0
      have hHε_ne : Hε ≠ ⊥ := by
        intro hbot
        apply hhTilde_ne
        have : hTilde ∈ (⊥ : Subgroup (InvarianceGroup g)) := hbot ▸ hhTilde_mem
        exact Subgroup.mem_bot.mp this
      have hSle : S ≤ Hε := hmono Hε hHε_norm hHε_ne
      have hh'H : h' ∈ Hε := hSle hh'S
      by_contra hnotlt
      push Not at hnotlt
      exact hne (hh'H x hnotlt)
    have habs : |g x - c₀| = 0 := by
      by_contra hne0
      have hpos : 0 < |g x - c₀| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne0)
      exact lt_irrefl _ (hlt_all |g x - c₀| hpos)
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  refine ⟨c₀, ⟨hconst, ?_⟩, ?_⟩
  · exact interior_maximal (fun x hx => hconst x hx) (isOpen_openSupport _)
  · rintro c' ⟨hc', _⟩
    exact (hc' x₀ hx₀_mem).symm

end DampingLemma

end ScottishBook166
