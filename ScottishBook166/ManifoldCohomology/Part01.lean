import ScottishBook166.AlexanderSpanier
import ScottishBook166.FreudenthalEnds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.UnitInterval

/-!
# Manifold Cohomology, Brouwer's Invariance of Domain, and Proposition 4.2

Using the ground-up Alexander–Spanier cohomology over `ZMod 2` (`ScottishBook166.AlexanderSpanier`)
and the Freudenthal end compactification (`ScottishBook166.FreudenthalEnds`), this file proves:

1. The long exact sequence of a triple `(Z, B, A)` and relative Mayer–Vietoris for compact
   Hausdorff spaces.
2. Homotopy invariance of `AS_Cohom` on compact spaces, contractibility, and `H^0` of connected
   spaces.
3. Cohomology of `(D^n, S^{n-1})` and `S^n` by induction on `n : ℕ`.
4. Brouwer's Invariance of Domain (`open_embedding_dim_eq`).
5. Compactly supported cohomology `H_c^k`, the unique `ZMod 2`-trace functional on connected
   `n`-manifolds, and Proposition 4.2 (`exists_nontrivial_end_impression`).
-/

namespace ScottishBook166

open scoped BigOperators unitInterval

/-! ### Section 1: Long Exact Sequence of a Triple & Relative Mayer–Vietoris -/

section TripleAndMayerVietoris

/-- Inclusion of relative cochains `C*(Z, B) → C*(Z, A)` when `A ⊆ B`. -/
def AS_TripleIncl {Z : Type*} [TopologicalSpace Z] {A B : Set Z} (hAB : A ⊆ B) :
    CochainComplexZ2.Hom (AS_RelComplex Z B) (AS_RelComplex Z A) :=
  AS_RelCochainMap (id : Z → Z) continuous_id (by simpa using hAB)

/-- Restriction of relative cochains `C*(Z, A) → C*(B, A_B)` when `A ⊆ B`,
where `A_B = (Subtype.val : B → Z) ⁻¹' A`. -/
def AS_TripleRestr {Z : Type*} [TopologicalSpace Z] {A B : Set Z} (_hAB : A ⊆ B) :
    CochainComplexZ2.Hom (AS_RelComplex Z A)
      (AS_RelComplex B ((Subtype.val : B → Z) ⁻¹' A)) :=
  AS_RelCochainMap (Subtype.val : B → Z) continuous_subtype_val (by
    rintro _ ⟨b, hb, rfl⟩
    exact hb)

/-- The canonical short exact sequence of a triple `A ⊆ B ⊆ Z`:
`0 → C*(Z, B) → C*(Z, A) → C*(B, A|_B) → 0`. -/
def AS_TripleShortExact {Z : Type*} [TopologicalSpace Z] {A B : Set Z} (hAB : A ⊆ B) :
    CochainComplexZ2.ShortExact
      (AS_RelComplex Z B)
      (AS_RelComplex Z A)
      (AS_RelComplex B ((Subtype.val : B → Z) ⁻¹' A)) where
  i := AS_TripleIncl hAB
  p := AS_TripleRestr hAB
  i_inj k := by
    intro x y hxy
    apply Subtype.ext
    have hval := congrArg Subtype.val hxy
    rcases x with ⟨cx, _⟩
    rcases y with ⟨cy, _⟩
    induction cx using Submodule.Quotient.induction_on with | H fx =>
    induction cy using Submodule.Quotient.induction_on with | H fy =>
    exact hval
  p_surj k := by
    classical
    intro c
    rcases c with ⟨c, hcA⟩
    induction c using Submodule.Quotient.induction_on with | H g =>
    let f : AS_Func Z k := fun x =>
      if h : ∀ j, x j ∈ B then g (fun j => ⟨x j, h j⟩) else 0
    have hfA : Submodule.Quotient.mk f ∈ AS_RelCochain Z A k := by
      change Submodule.Quotient.mk (AS_FuncPullback (Subtype.val : A → Z) k f) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have hgA : IsLocallyZero (↥((Subtype.val : B → Z) ⁻¹' A)) k
          (AS_FuncPullback (Subtype.val : ↥((Subtype.val : B → Z) ⁻¹' A) → B) k g) :=
        (Submodule.Quotient.mk_eq_zero _).mp hcA
      let e : A → ↥((Subtype.val : B → Z) ⁻¹' A) := fun a => ⟨⟨a.1, hAB a.2⟩, a.2⟩
      have he_cont : Continuous e := by
        refine Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      have hpull := isLocallyZero_pullback he_cont hgA
      have hEq : AS_FuncPullback (Subtype.val : A → Z) k f =
          AS_FuncPullback e k
            (AS_FuncPullback (Subtype.val : ↥((Subtype.val : B → Z) ⁻¹' A) → B) k g) := by
        ext x
        simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk, f, e, Function.comp_apply]
        have hxB : ∀ j, (x j).1 ∈ B := fun j => hAB (x j).2
        simp [hxB]
        rfl
      rw [hEq]
      exact hpull
    refine ⟨⟨Submodule.Quotient.mk f, hfA⟩, ?_⟩
    apply Subtype.ext
    change Submodule.Quotient.mk (AS_FuncPullback (Subtype.val : B → Z) k f) =
      Submodule.Quotient.mk g
    congr 1
    ext x
    simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk, f, Function.comp_apply]
    have hxB : ∀ j, (x j).1 ∈ B := fun j => (x j).2
    simp [hxB]
  exact_ip k := by
    intro x
    rcases x with ⟨cx, hcxA⟩
    constructor
    · intro hpx
      have hcxB : cx ∈ AS_RelCochain Z B k := congrArg Subtype.val hpx
      refine ⟨⟨cx, hcxB⟩, ?_⟩
      apply Subtype.ext
      induction cx using Submodule.Quotient.induction_on with | H fx =>
      rfl
    · rintro ⟨⟨cy, hcyB⟩, hEq⟩
      apply Subtype.ext
      have hval : cy = cx := by
        have h := congrArg Subtype.val hEq
        induction cy using Submodule.Quotient.induction_on with | H fy =>
        exact h
      subst hval
      exact hcyB

/-- Relative Mayer–Vietoris exactness for two closed subsets `A, B` of a compact Hausdorff space `Z`:
if `(x, y) ∈ H^k(Z, A) × H^k(Z, B)` have equal images in `H^k(Z, A ∩ B)`, then `(x, y)` comes
from a common class `z ∈ H^k(Z, A ∪ B)`. -/
theorem AS_mayerVietoris_exact_mid
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {A B : Set Z} (hA : IsClosed A) (hB : IsClosed B) (k : ℕ)
    (x : AS_RelCohom Z A k) (y : AS_RelCohom Z B k)
    (hEq : AS_RelMap (A := A ∩ B) (id : Z → Z) continuous_id (by simp) k x =
           AS_RelMap (A := A ∩ B) (id : Z → Z) continuous_id (by simp) k y) :
    ∃ z : AS_RelCohom Z (A ∪ B) k,
      AS_RelMap (id : Z → Z) continuous_id (by simp) k z = x ∧
      AS_RelMap (id : Z → Z) continuous_id (by simp) k z = y := by
  let S₁ := AS_TripleShortExact (Z := Z) (Set.subset_union_left : A ⊆ A ∪ B)
  let S₂ := AS_TripleShortExact (Z := Z) (Set.inter_subset_right : A ∩ B ⊆ B)
  -- Excision map e : (B, (A ∩ B)|_B) → (A ∪ B, A|_{A ∪ B})
  let incl : ↥B → ↥(A ∪ B) := Set.inclusion Set.subset_union_right
  have hincl_cont : Continuous incl := continuous_inclusion Set.subset_union_right
  have hincl_maps : incl '' ((Subtype.val : B → Z) ⁻¹' (A ∩ B)) ⊆
      (Subtype.val : ↥(A ∪ B) → Z) ⁻¹' A := by
    rintro _ ⟨b, hb, rfl⟩
    exact hb.1
  have hB_comp : CompactSpace ↥B := isCompact_iff_compactSpace.mp hB.isCompact
  have hAB_comp : CompactSpace ↥(A ∪ B) := isCompact_iff_compactSpace.mp (hA.union hB).isCompact
  have hcl₁ : IsClosed ((Subtype.val : B → Z) ⁻¹' (A ∩ B)) :=
    (hA.inter hB).preimage continuous_subtype_val
  have hcl₂ : IsClosed ((Subtype.val : ↥(A ∪ B) → Z) ⁻¹' A) :=
    hA.preimage continuous_subtype_val
  have hincl_bij : Set.BijOn incl
      ((Subtype.val : B → Z) ⁻¹' (A ∩ B))ᶜ
      ((Subtype.val : ↥(A ∪ B) → Z) ⁻¹' A)ᶜ := by
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      change b.1 ∉ A
      intro hbA
      exact hb ⟨hbA, b.2⟩
    · intro b₁ _ b₂ _ h
      exact Subtype.ext (congrArg (Subtype.val : ↥(A ∪ B) → Z) h)
    · rintro ⟨u, huAB⟩ huA
      have huB : u ∈ B := by
        rcases huAB with huA' | huB'
        · exact absurd huA' huA
        · exact huB'
      refine ⟨⟨u, huB⟩, ?_, rfl⟩
      intro hmem
      exact huA hmem.1
  have he_bij : ∀ m, Function.Bijective (AS_RelMap incl hincl_cont hincl_maps m) :=
    fun m => AS_strong_excision hcl₁ hcl₂ incl hincl_cont hincl_maps hincl_bij m
  -- Morphism of triples S₁ → S₂
  have hcomm_p : ∀ m (u : AS_RelCohom Z A m),
      AS_RelMap incl hincl_cont hincl_maps m (S₁.p.mapCohomology m u) =
        S₂.p.mapCohomology m
          (AS_RelMap (id : Z → Z) continuous_id (by simp) m u) := by
    intro m u
    induction u using Submodule.Quotient.induction_on with | H u =>
    rcases u with ⟨⟨c, hc⟩, hc'⟩
    induction c using Submodule.Quotient.induction_on with | H φ =>
    rfl
  -- Step 1: S₁.p (x) maps to 0 under excision e, hence S₁.p (x) = 0
  have hpx0 : S₁.p.mapCohomology k x = 0 := by
    apply (he_bij k).1
    rw [map_zero, hcomm_p, hEq]
    exact (S₂.exact_i_p k _).mpr ⟨y, rfl⟩
  -- Step 2: Lift x to z₁ ∈ H^k(Z, A ∪ B)
  obtain ⟨z₁, hz₁⟩ := (S₁.exact_i_p k x).mp hpx0
  -- Step 3: Compare y with S₂.i (z₁) = incl_{B ⊆ A ∪ B}*(z₁)
  let y₁ : AS_RelCohom Z B k :=
    AS_RelMap (id : Z → Z) continuous_id (by simp) k z₁
  have hdiff_ker : S₂.i.mapCohomology k (y - y₁) = 0 := by
    rw [map_sub]
    have hy₁_eq : S₂.i.mapCohomology k y₁ =
        AS_RelMap (id : Z → Z) continuous_id (by simp) k x := by
      rw [← hz₁]
      induction z₁ using Submodule.Quotient.induction_on with | H z₁ =>
      rcases z₁ with ⟨⟨c, hc⟩, hc'⟩
      induction c using Submodule.Quotient.induction_on with | H φ =>
      rfl
    rw [hy₁_eq]
    change AS_RelMap (A := A ∩ B) (id : Z → Z) continuous_id (by simp) k y -
      AS_RelMap (A := A ∩ B) (id : Z → Z) continuous_id (by simp) k x = 0
    rw [hEq, sub_self]
  cases k with
  | zero =>
    -- In degree 0, S₂.i is injective (cocycles mod ⊥)
    have hy_eq : y = y₁ := by
      have h0 : y - y₁ = 0 := by
        generalize hd_eq : y - y₁ = d at hdiff_ker ⊢
        induction d using Submodule.Quotient.induction_on with | H d =>
        rcases d with ⟨⟨c, hcB⟩, hdc⟩
        induction c using Submodule.Quotient.induction_on with | H φ =>
        have h0' := ((AS_RelComplex Z (A ∩ B)).mkClass_eq_zero_iff_zero _ _).mp hdiff_ker
        have hφ0 : (Submodule.Quotient.mk φ : AS_Cochain Z 0) = 0 := congrArg Subtype.val h0'
        rw [Submodule.Quotient.mk_eq_zero]
        simp only [CochainComplexZ2.coboundaries, Submodule.mem_bot]
        exact Subtype.ext (Subtype.ext hφ0)
      exact sub_eq_zero.mp h0
    exact ⟨z₁, hz₁, hy_eq.symm⟩
  | succ n =>
    obtain ⟨w, hw⟩ := (S₂.exact_connecting_i n (y - y₁)).mp hdiff_ker
    obtain ⟨w', hw'⟩ := (he_bij n).2 w
    let z₂ : AS_RelCohom Z (A ∪ B) (n + 1) := S₁.connecting n w'
    have hz₂_A : S₁.i.mapCohomology (n + 1) z₂ = 0 :=
      (S₁.exact_connecting_i n z₂).mpr ⟨w', rfl⟩
    have hz₂_B :
        AS_RelMap (id : Z → Z) continuous_id (by simp)
          (n + 1) z₂ = y - y₁ := by
      have hnat := S₁.connecting_natural S₂
        (AS_RelCochainMap (id : Z → Z) continuous_id (by simp))
        (AS_RelCochainMap (id : Z → Z) continuous_id (by simp))
        (AS_RelCochainMap incl hincl_cont hincl_maps)
        (fun _ u => by
          rcases u with ⟨c, hc⟩
          apply Subtype.ext
          induction c using Submodule.Quotient.induction_on with | H φ => rfl)
        (fun _ u => by
          rcases u with ⟨c, hc⟩
          apply Subtype.ext
          induction c using Submodule.Quotient.induction_on with | H φ => rfl)
        n w'
      change ((AS_RelCochainMap (id : Z → Z) continuous_id (by simp)).mapCohomology (n + 1))
        (S₁.connecting n w') = _
      rw [hnat]
      change S₂.connecting n (AS_RelMap incl hincl_cont hincl_maps n w') = y - y₁
      rw [hw', hw]
    refine ⟨z₁ + z₂, ?_, ?_⟩
    · change S₁.i.mapCohomology (n + 1) (z₁ + z₂) = x
      rw [map_add, hz₁, hz₂_A, add_zero]
    · rw [map_add, hz₂_B]
      change y₁ + (y - y₁) = y
      abel

/-- Relative Mayer–Vietoris surjectivity onto `H^k(Z, A ∩ B)` when `H^{k+1}(Z, A ∪ B)` vanishes. -/
theorem AS_mayerVietoris_surj
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {A B : Set Z} (hA : IsClosed A) (hB : IsClosed B) (k : ℕ)
    (hvanish : Subsingleton (AS_RelCohom Z (A ∪ B) (k + 1)))
    (w : AS_RelCohom Z (A ∩ B) k) :
    ∃ (x : AS_RelCohom Z A k) (y : AS_RelCohom Z B k),
      AS_RelMap (id : Z → Z) continuous_id (by simp) k x +
      AS_RelMap (id : Z → Z) continuous_id (by simp) k y = w := by
  let S₁ := AS_TripleShortExact (Z := Z) (Set.subset_union_left : A ⊆ A ∪ B)
  let S₂ := AS_TripleShortExact (Z := Z) (Set.inter_subset_right : A ∩ B ⊆ B)
  let incl : ↥B → ↥(A ∪ B) := Set.inclusion Set.subset_union_right
  have hincl_cont : Continuous incl := continuous_inclusion Set.subset_union_right
  have hincl_maps : incl '' ((Subtype.val : B → Z) ⁻¹' (A ∩ B)) ⊆
      (Subtype.val : ↥(A ∪ B) → Z) ⁻¹' A := by
    rintro _ ⟨b, hb, rfl⟩; exact hb.1
  have hB_comp : CompactSpace ↥B := isCompact_iff_compactSpace.mp hB.isCompact
  have hAB_comp : CompactSpace ↥(A ∪ B) := isCompact_iff_compactSpace.mp (hA.union hB).isCompact
  have hcl₁ : IsClosed ((Subtype.val : B → Z) ⁻¹' (A ∩ B)) :=
    (hA.inter hB).preimage continuous_subtype_val
  have hcl₂ : IsClosed ((Subtype.val : ↥(A ∪ B) → Z) ⁻¹' A) :=
    hA.preimage continuous_subtype_val
  have hincl_bij : Set.BijOn incl
      ((Subtype.val : B → Z) ⁻¹' (A ∩ B))ᶜ
      ((Subtype.val : ↥(A ∪ B) → Z) ⁻¹' A)ᶜ := by
    refine ⟨?_, ?_, ?_⟩
    · intro b hb hbA; exact hb ⟨hbA, b.2⟩
    · intro b₁ _ b₂ _ h; exact Subtype.ext (congrArg (Subtype.val : ↥(A ∪ B) → Z) h)
    · rintro ⟨u, huAB⟩ huA
      have huB : u ∈ B := huAB.resolve_left huA
      exact ⟨⟨u, huB⟩, fun h => huA h.1, rfl⟩
  have he_bij := AS_strong_excision hcl₁ hcl₂ incl hincl_cont hincl_maps hincl_bij k
  -- Pull S₂.p (w) back along excision e to H^k(A ∪ B, A)
  obtain ⟨u, hu⟩ := he_bij.2 (S₂.p.mapCohomology k w)
  have hconnu : S₁.connecting k u = 0 := Subsingleton.elim _ _
  obtain ⟨x, hx⟩ := (S₁.exact_p_connecting k u).mp hconnu
  have hcomm_p :
      AS_RelMap incl hincl_cont hincl_maps k (S₁.p.mapCohomology k x) =
        S₂.p.mapCohomology k
          (AS_RelMap (id : Z → Z) continuous_id (by simp) k x) := by
    induction x using Submodule.Quotient.induction_on with | H x =>
    rcases x with ⟨⟨c, hc⟩, hc'⟩
    induction c using Submodule.Quotient.induction_on with | H φ =>
    rfl
  let x' := AS_RelMap (A := A ∩ B) (id : Z → Z) continuous_id (by simp) k x
  have hdiff_p : S₂.p.mapCohomology k (w - x') = 0 := by
    rw [map_sub, ← hcomm_p, hx, hu, sub_self]
  obtain ⟨y, hy⟩ := (S₂.exact_i_p k (w - x')).mp hdiff_p
  refine ⟨x, y, ?_⟩
  change x' + S₂.i.mapCohomology k y = w
  rw [hy, add_sub_cancel]

end TripleAndMayerVietoris

/-! ### Section 2: Compact Homotopy Invariance, Contractibility, and `H^0` -/

section HomotopyAndBasicCohomology

/-- Simplicial prism tuple `(f(x₀), ..., f(x_p), g(x_p), ..., g(x_k))`. -/
def mvPrismTuple {X Y : Type*} (f g : X → Y) {k : ℕ}
    (x : Fin (k + 1) → X) (p : Fin (k + 1)) : Fin (k + 2) → Y :=
  fun i => if h : i.val ≤ p.val then f (x ⟨i.val, by omega⟩) else g (x ⟨i.val - 1, by omega⟩)

/-- Simplicial prism homotopy operator on Alexander–Spanier functions. -/
def mvPrism {X Y : Type*} (f g : X → Y) (k : ℕ) (φ : AS_Func Y (k + 1)) : AS_Func X k :=
  fun x => ∑ p : Fin (k + 1), φ (mvPrismTuple f g x p)

lemma val_succAbove_mv {n : ℕ} (p : Fin (n + 1)) (m : Fin n) :
    (p.succAbove m).val = if m.val < p.val then m.val else m.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

lemma mvPrism_identity {X Y : Type*} (f g : X → Y) (k : ℕ)
    (φ : AS_Func Y (k + 1)) (x : Fin (k + 2) → X) :
    AS_Coboundary X k (mvPrism f g k φ) x +
      mvPrism f g (k + 1) (AS_Coboundary Y (k + 1) φ) x =
      φ (f ∘ x) + φ (g ∘ x) := by
  classical
  simp only [AS_Coboundary_apply, mvPrism]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let M : Finset (Fin (k + 2) × Fin (k + 3)) :=
    Finset.univ.filter (fun p => p.2.val < p.1.val ∨ p.1.val + 1 < p.2.val)
  rw [show ∑ p : Fin (k + 2) × Fin (k + 3), φ (mvPrismTuple f g x p.1 ∘ p.2.succAbove) =
        (∑ p ∈ M, φ (mvPrismTuple f g x p.1 ∘ p.2.succAbove)) +
        (∑ p ∈ Mᶜ, φ (mvPrismTuple f g x p.1 ∘ p.2.succAbove)) from
      (Finset.sum_add_sum_compl M _).symm]
  have hM :
      ∑ p ∈ M, φ (mvPrismTuple f g x p.1 ∘ p.2.succAbove) =
        ∑ p : Fin (k + 2) × Fin (k + 1), φ (mvPrismTuple f g (x ∘ p.1.succAbove) p.2) := by
    symm
    refine Finset.sum_bij
      (fun (p : Fin (k + 2) × Fin (k + 1)) _ =>
        if h : p.1.val ≤ p.2.val then
          ((⟨p.2.val + 1, by omega⟩ : Fin (k + 2)), (⟨p.1.val, by omega⟩ : Fin (k + 3)))
        else
          ((⟨p.2.val, by omega⟩ : Fin (k + 2)), (⟨p.1.val + 1, by omega⟩ : Fin (k + 3))))
      ?_ ?_ ?_ ?_
    · intro p _
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp <;> omega
    · intro p₁ _ p₂ _ h
      split_ifs at h with h1 h2 h2
      · have hv1 : p₁.1.val = p₂.1.val := congrArg (Fin.val : Fin (k + 3) → ℕ) (Prod.mk.inj h).2
        have hv2 : p₁.2.val + 1 = p₂.2.val + 1 := congrArg (Fin.val : Fin (k + 2) → ℕ) (Prod.mk.inj h).1
        exact Prod.ext (Fin.ext hv1) (Fin.ext (by omega))
      · have hv1 : p₁.2.val + 1 = p₂.2.val := congrArg (Fin.val : Fin (k + 2) → ℕ) (Prod.mk.inj h).1
        have hv2 : p₁.1.val = p₂.1.val + 1 := congrArg (Fin.val : Fin (k + 3) → ℕ) (Prod.mk.inj h).2
        omega
      · have hv1 : p₁.2.val = p₂.2.val + 1 := congrArg (Fin.val : Fin (k + 2) → ℕ) (Prod.mk.inj h).1
        have hv2 : p₁.1.val + 1 = p₂.1.val := congrArg (Fin.val : Fin (k + 3) → ℕ) (Prod.mk.inj h).2
        omega
      · have hv1 : p₁.1.val + 1 = p₂.1.val + 1 := congrArg (Fin.val : Fin (k + 3) → ℕ) (Prod.mk.inj h).2
        have hv2 : p₁.2.val = p₂.2.val := congrArg (Fin.val : Fin (k + 2) → ℕ) (Prod.mk.inj h).1
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext hv2)
    · intro q hq
      have hq' : q.2.val < q.1.val ∨ q.1.val + 1 < q.2.val := by
        simpa only [M, Finset.mem_filter, Finset.mem_univ, true_and] using hq
      rcases hq' with hlt | hgt
      · refine ⟨(⟨q.2.val, by omega⟩, ⟨q.1.val - 1, by omega⟩), Finset.mem_univ _, ?_⟩
        have hle : q.2.val ≤ q.1.val - 1 := by omega
        simp only [hle, dite_true]
        ext
        · simp; omega
        · simp
      · refine ⟨(⟨q.2.val - 1, by omega⟩, ⟨q.1.val, by omega⟩), Finset.mem_univ _, ?_⟩
        have hnle : ¬ (q.2.val - 1 ≤ q.1.val) := by omega
        simp only [hnle, dite_false]
        ext
        · simp
        · simp; omega
    · intro p _
      split_ifs with hle
      · congr 1
        ext m
        simp only [mvPrismTuple, Function.comp_apply, val_succAbove_mv]
        split_ifs <;>
          first
          | (congr 1; congr 1; ext; simp only [val_succAbove_mv]; split_ifs <;> omega)
          | omega
      · congr 1
        ext m
        simp only [mvPrismTuple, Function.comp_apply, val_succAbove_mv]
        split_ifs <;>
          first
          | (congr 1; congr 1; ext; simp only [val_succAbove_mv]; split_ifs <;> omega)
          | omega
  let T : Fin (k + 3) → (Fin (k + 2) → Y) :=
    fun r m => if m.val < r.val then f (x m) else g (x m)
  let C_set : Finset (Fin (k + 2) × Fin (k + 3)) :=
    Finset.univ.filter (fun p => p.2.val = p.1.val)
  let D_set : Finset (Fin (k + 2) × Fin (k + 3)) :=
    Finset.univ.filter (fun p => p.2.val = p.1.val + 1)
  have hMc : Mᶜ = C_set ∪ D_set := by
    ext p
    simp only [M, C_set, D_set, Finset.mem_compl, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    omega
  have hdisj : Disjoint C_set D_set := by
    rw [Finset.disjoint_left]
    intro p hpC hpD
    simp only [C_set, D_set, Finset.mem_filter, Finset.mem_univ, true_and] at hpC hpD
    omega
  have hC :
      ∑ p ∈ C_set, φ (mvPrismTuple f g x p.1 ∘ p.2.succAbove) =
        ∑ q : Fin (k + 2), φ (T q.castSucc) := by
    symm
    refine Finset.sum_bij (fun q _ => (q, q.castSucc)) ?_ ?_ ?_ ?_
    · intro q _; simp [C_set]
    · intro q₁ _ q₂ _ h; exact (Prod.mk.inj h).1
    · intro p hp
      simp only [C_set, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Fin.ext hp.symm)⟩
    · intro q _
      congr 1; ext m
      simp only [T, mvPrismTuple, Function.comp_apply, val_succAbove_mv, Fin.val_castSucc]
      split_ifs <;> first | rfl | omega
  have hD :
      ∑ p ∈ D_set, φ (mvPrismTuple f g x p.1 ∘ p.2.succAbove) =
        ∑ q : Fin (k + 2), φ (T q.succ) := by
    symm
    refine Finset.sum_bij (fun q _ => (q, q.succ)) ?_ ?_ ?_ ?_
    · intro q _; simp [D_set]
    · intro q₁ _ q₂ _ h; exact (Prod.mk.inj h).1
    · intro p hp
      simp only [D_set, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Fin.ext hp.symm)⟩
    · intro q _
      congr 1; ext m
      simp only [T, mvPrismTuple, Function.comp_apply, val_succAbove_mv, Fin.val_succ]
      split_ifs <;> first | rfl | omega
  have htel :
      (∑ q : Fin (k + 2), φ (T q.castSucc)) + (∑ q : Fin (k + 2), φ (T q.succ)) =
        φ (f ∘ x) + φ (g ∘ x) := by
    rw [Fin.sum_univ_succ (fun q : Fin (k + 2) => φ (T q.castSucc)),
        Fin.sum_univ_castSucc (fun q : Fin (k + 2) => φ (T q.succ))]
    have hmid :
        (∑ i : Fin (k + 1), φ (T i.succ.castSucc)) =
          ∑ i : Fin (k + 1), φ (T i.castSucc.succ) := by
      refine Finset.sum_congr rfl (fun i _ => ?_); congr 2
    have hT0 : T (0 : Fin (k + 2)).castSucc = g ∘ x := by ext m; simp [T]
    have hTlast : T (Fin.last (k + 1)).succ = f ∘ x := by
      ext m
      have hm : m.val < (Fin.last (k + 1)).succ.val := by simp; omega
      simp only [T, Function.comp_apply]
      split_ifs
      · rfl
      · omega
    rw [hmid, hT0, hTlast]
    set S_mid := ∑ i : Fin (k + 1), φ (T i.castSucc.succ)
    calc
      (φ (g ∘ x) + S_mid) + (S_mid + φ (f ∘ x))
          = (φ (g ∘ x) + φ (f ∘ x)) + (S_mid + S_mid) := by
            simp only [add_assoc, add_comm, add_left_comm]
      _ = φ (g ∘ x) + φ (f ∘ x) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = φ (f ∘ x) + φ (g ∘ x) := add_comm _ _
  rw [hM, hMc, Finset.sum_union hdisj, hC, hD, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  exact htel

/-- **Compact Homotopy Invariance (cylinder form)**: For any compact space `X`, the two inclusions
`x ↦ (x, 0)` and `x ↦ (x, 1)` into `X × I` induce the same map on Alexander–Spanier cohomology. -/
theorem AS_homotopy_cylinder
    {X : Type*} [TopologicalSpace X] [CompactSpace X] (k : ℕ) :
    AS_Map (fun x : X => (x, (0 : I))) (continuous_id.prodMk continuous_const) k =
    AS_Map (fun x : X => (x, (1 : I))) (continuous_id.prodMk continuous_const) k := by
  classical
  apply LinearMap.ext
  intro c
  induction c using Submodule.Quotient.induction_on with | H c =>
  rcases c with ⟨c, hc⟩
  induction c using Submodule.Quotient.induction_on with | H φ =>
  have hdφ : IsLocallyZero (X × I) (k + 1) (AS_Coboundary (X × I) k φ) :=
    (Submodule.Quotient.mk_eq_zero _).mp hc
  rcases hdφ with ⟨𝒰, h𝒰_open, h𝒰_cov, h𝒰_zero⟩
  -- For each x ∈ X, cover {x} × I by finitely many product neighborhoods V × O ⊆ U ∈ 𝒰
  -- and get a uniform Lebesgue number δ > 0 on I by compactness of X and I.
  have htube : ∀ x : X, ∃ (V : Set X) (_ : IsOpen V) (_ : x ∈ V) (δ : ℝ) (_ : 0 < δ),
      ∀ (s t : I), |((s : ℝ) - (t : ℝ))| ≤ δ →
        ∃ U ∈ 𝒰, ∀ y ∈ V, (y, s) ∈ U ∧ (y, t) ∈ U := by
    intro x
    have hpt : ∀ t : I, ∃ (V : Set X) (O : Set I) (U : Set (X × I)),
        IsOpen V ∧ x ∈ V ∧ IsOpen O ∧ t ∈ O ∧ U ∈ 𝒰 ∧ V ×ˢ O ⊆ U := by
      intro t
      have hmem : (x, t) ∈ ⋃₀ 𝒰 := by rw [h𝒰_cov]; trivial
      rcases hmem with ⟨U, hU, hxt⟩
      rcases isOpen_prod_iff.mp (h𝒰_open U hU) x t hxt with
        ⟨V, O, hV_open, hO_open, hxV, htO, hsub⟩
      exact ⟨V, O, U, hV_open, hxV, hO_open, htO, hU, hsub⟩
    choose V_of O_of U_of hV_open hxV hO_open htO hU_mem hsub using hpt
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover O_of hO_open
      (fun t _ => Set.mem_iUnion.mpr ⟨t, htO t⟩)
    let V : Set X := ⋂ t ∈ F, V_of t
    have hV_open' : IsOpen V := isOpen_biInter_finset (fun t _ => hV_open t)
    have hxV' : x ∈ V := Set.mem_iInter₂.mpr (fun t _ => hxV t)
    -- Lebesgue number for the finite open cover {O_of t | t ∈ F} of compact metric space I
    obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := I))
      (fun t : F => hO_open t.1) (fun t _ => by
        obtain ⟨s, hsF, hts⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ t))
        exact Set.mem_iUnion.mpr ⟨⟨s, hsF⟩, hts⟩)
    refine ⟨V, hV_open', hxV', δ / 2, half_pos hδ_pos, ?_⟩
    intro s t hst
    obtain ⟨⟨r, hrF⟩, hrsub⟩ := hleb s (Set.mem_univ s)
    refine ⟨U_of r, hU_mem r, fun y hy => ?_⟩
    have hyVr : y ∈ V_of r := Set.mem_iInter₂.mp hy r hrF
    have hsO : s ∈ O_of r := hrsub (Metric.mem_ball_self hδ_pos)
    have htO' : t ∈ O_of r := hrsub (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
      linarith)
    exact ⟨hsub r ⟨hyVr, hsO⟩, hsub r ⟨hyVr, htO'⟩⟩
  choose V_of hV_open hxV δ_of hδ_pos hstrip using htube
  obtain ⟨FX, hFX⟩ := isCompact_univ.elim_finite_subcover V_of hV_open
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxV x⟩)
  -- Pick a single N : ℕ with 1 / (N + 1) ≤ min_{x ∈ FX} δ_of x
  have hN_ex : ∃ N : ℕ, ∀ x ∈ FX, (1 : ℝ) / ((N : ℝ) + 1) ≤ δ_of x := by
    by_cases hne : FX.Nonempty
    · let δ_min := FX.inf' hne δ_of
      have hδmin_pos : 0 < δ_min := by
        rw [Finset.lt_inf'_iff]
        exact fun x _ => hδ_pos x
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ_min)
      refine ⟨N, fun x hx => ?_⟩
      have hle : δ_min ≤ δ_of x := Finset.inf'_le δ_of hx
      have hN1 : 1 / δ_min < (N : ℝ) + 1 := by linarith
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have : 1 / ((N : ℝ) + 1) < δ_min := by
        rw [div_lt_iff₀ hpos]
        have := (div_lt_iff₀ hδmin_pos).mp hN1
        linarith
      linarith
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hne⟩
  obtain ⟨N, hN⟩ := hN_ex
  let pts : Fin (N + 2) → I := fun j =>
    ⟨(j.val : ℝ) / ((N : ℝ) + 1), by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]
        have hj : j.val ≤ N + 1 := by omega
        exact_mod_cast hj⟩
  let s : Fin (N + 2) → X → X × I := fun j x => (x, pts j)
  have hs0 : s 0 = fun x : X => (x, (0 : I)) := by
    ext x
    · rfl
    · simp [s, pts]
  have hsLast : s (Fin.last (N + 1)) = fun x : X => (x, (1 : I)) := by
    ext x
    · rfl
    · simp only [s, pts, Fin.val_last]
      simp only [Nat.cast_add, Nat.cast_one, Set.Icc.coe_one]
      exact div_self (by positivity)
  cases k with
  | zero =>
    -- Degree 0: φ(x, 0) = φ(x, 1) pointwise
    have hfun : AS_FuncPullback (fun x : X => (x, (0 : I))) 0 φ =
        AS_FuncPullback (fun x : X => (x, (1 : I))) 0 φ := by
      ext x
      simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk, ← hs0, ← hsLast]
      have hstep : ∀ j : Fin (N + 1), φ (s j.castSucc ∘ x) = φ (s j.succ ∘ x) := by
        intro j
        obtain ⟨x₀, hx₀F, hxV₀⟩ := Set.mem_iUnion₂.mp (hFX (Set.mem_univ (x 0)))
        have hdist : |((pts j.castSucc : ℝ) - (pts j.succ : ℝ))| ≤ δ_of x₀ := by
          have hval : (pts j.castSucc : ℝ) - (pts j.succ : ℝ) = - (1 / ((N : ℝ) + 1)) := by
            simp only [pts, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
            ring
          rw [hval, abs_neg, abs_of_pos (by positivity)]
          exact hN x₀ hx₀F
        obtain ⟨U, hU, hUV⟩ := hstrip x₀ (pts j.castSucc) (pts j.succ) hdist
        let pair : Fin 2 → X × I := ![s j.castSucc (x 0), s j.succ (x 0)]
        have hpair : ∀ m : Fin 2, pair m ∈ U := by
          intro m
          fin_cases m
          · exact (hUV (x 0) hxV₀).1
          · exact (hUV (x 0) hxV₀).2
        have hδ := h𝒰_zero U hU pair hpair
        rw [AS_Coboundary_apply, Fin.sum_univ_two] at hδ
        have h0t : φ (pair ∘ (0 : Fin 2).succAbove) = φ (s j.succ ∘ x) := by
          congr 1; funext m; fin_cases m; rfl
        have h1t : φ (pair ∘ (1 : Fin 2).succAbove) = φ (s j.castSucc ∘ x) := by
          congr 1; funext m; fin_cases m; rfl
        rw [h0t, h1t] at hδ
        calc
          φ (s j.castSucc ∘ x) = φ (s j.castSucc ∘ x) + (φ (s j.succ ∘ x) + φ (s j.castSucc ∘ x)) := by
            rw [hδ, add_zero]
          _ = φ (s j.succ ∘ x) + (φ (s j.castSucc ∘ x) + φ (s j.castSucc ∘ x)) := by
            abel
          _ = φ (s j.succ ∘ x) := by rw [CharTwo.add_self_eq_zero, add_zero]
      -- Induct along j = 0 .. N+1
      have hall : ∀ (m : ℕ) (hm : m < N + 2), φ (s 0 ∘ x) = φ (s ⟨m, hm⟩ ∘ x) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          rw [ih (by omega)]
          exact hstep ⟨m, by omega⟩
      exact hall (N + 1) (by omega)
    change (Submodule.Quotient.mk ⟨Submodule.Quotient.mk (AS_FuncPullback (fun x : X => (x, (0 : I))) 0 φ), _⟩ :
        AS_Cohom X 0) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk (AS_FuncPullback (fun x : X => (x, (1 : I))) 0 φ), _⟩
    simp only [hfun]
  | succ n =>
    -- Degree n + 1: sum the prism homotopies over j : Fin (N + 1)
    let H_func : AS_Func X n := ∑ j : Fin (N + 1), mvPrism (s j.castSucc) (s j.succ) n φ
    change (Submodule.Quotient.mk ⟨Submodule.Quotient.mk (AS_FuncPullback _ (n + 1) φ), _⟩ :
        AS_Cohom X (n + 1)) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk (AS_FuncPullback _ (n + 1) φ), _⟩
    rw [Submodule.Quotient.eq]
    refine ⟨Submodule.Quotient.mk H_func, ?_⟩
    change Submodule.Quotient.mk (AS_Coboundary X n H_func) =
      Submodule.Quotient.mk (AS_FuncPullback _ (n + 1) φ - AS_FuncPullback _ (n + 1) φ)
    rw [Submodule.Quotient.eq]
    change IsLocallyZero X (n + 1)
      (AS_Coboundary X n H_func -
        (AS_FuncPullback (fun x : X => (x, (0 : I))) (n + 1) φ -
         AS_FuncPullback (fun x : X => (x, (1 : I))) (n + 1) φ))
    refine ⟨V_of '' (FX : Set X), ?_, ?_, ?_⟩
    · rintro _ ⟨x₀, _, rfl⟩; exact hV_open x₀
    · ext x
      simp only [Set.mem_sUnion, Set.mem_image, Finset.mem_coe, Set.mem_univ, iff_true]
      obtain ⟨x₀, hx₀F, hxV₀⟩ := Set.mem_iUnion₂.mp (hFX (Set.mem_univ x))
      exact ⟨V_of x₀, ⟨x₀, hx₀F, rfl⟩, hxV₀⟩
    · rintro _ ⟨x₀, hx₀F, rfl⟩ x hx
      have hterm : ∀ j : Fin (N + 1),
          AS_Coboundary X n (mvPrism (s j.castSucc) (s j.succ) n φ) x =
            φ (s j.castSucc ∘ x) + φ (s j.succ ∘ x) := by
        intro j
        have hdist : |((pts j.castSucc : ℝ) - (pts j.succ : ℝ))| ≤ δ_of x₀ := by
          have hval : (pts j.castSucc : ℝ) - (pts j.succ : ℝ) = - (1 / ((N : ℝ) + 1)) := by
            simp only [pts, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
            ring
          rw [hval, abs_neg, abs_of_pos (by positivity)]
          exact hN x₀ hx₀F
        obtain ⟨U, hU, hUV⟩ := hstrip x₀ (pts j.castSucc) (pts j.succ) hdist
        have hPδ : mvPrism (s j.castSucc) (s j.succ) (n + 1) (AS_Coboundary (X × I) (n + 1) φ) x = 0 := by
          simp only [mvPrism]
          refine Finset.sum_eq_zero (fun p _ => ?_)
          refine h𝒰_zero U hU (mvPrismTuple (s j.castSucc) (s j.succ) x p) (fun i => ?_)
          simp only [mvPrismTuple]
          split_ifs
          · exact (hUV (x ⟨i.val, by omega⟩) (hx _)).1
          · exact (hUV (x ⟨i.val - 1, by omega⟩) (hx _)).2
        have hid := mvPrism_identity (s j.castSucc) (s j.succ) n φ x
        rw [hPδ, add_zero] at hid
        exact hid
      have hsum : AS_Coboundary X n H_func x =
          φ (s 0 ∘ x) + φ (s (Fin.last (N + 1)) ∘ x) := by
        have hlin : AS_Coboundary X n H_func x =
            ∑ j : Fin (N + 1), AS_Coboundary X n (mvPrism (s j.castSucc) (s j.succ) n φ) x := by
          simp only [H_func, map_sum, Finset.sum_apply]
        rw [hlin]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib,
            Fin.sum_univ_succ (fun j : Fin (N + 1) => φ (s j.castSucc ∘ x)),
            Fin.sum_univ_castSucc (fun j : Fin (N + 1) => φ (s j.succ ∘ x))]
        have hmid :
            (∑ i : Fin N, φ (s i.succ.castSucc ∘ x)) =
              ∑ i : Fin N, φ (s i.castSucc.succ ∘ x) := by
          refine Finset.sum_congr rfl (fun i _ => ?_); congr 3
        rw [hmid]
        set S_mid := ∑ i : Fin N, φ (s i.castSucc.succ ∘ x)
        calc
          (φ (s (0 : Fin (N + 1)).castSucc ∘ x) + S_mid) +
              (S_mid + φ (s (Fin.last N).succ ∘ x))
              = (φ (s 0 ∘ x) + φ (s (Fin.last (N + 1)) ∘ x)) + (S_mid + S_mid) := by
                have h0' : (0 : Fin (N + 1)).castSucc = (0 : Fin (N + 2)) := rfl
                have hL' : (Fin.last N).succ = Fin.last (N + 1) := rfl
                rw [h0', hL']
                abel
          _ = φ (s 0 ∘ x) + φ (s (Fin.last (N + 1)) ∘ x) := by
                rw [CharTwo.add_self_eq_zero, add_zero]
      simp only [Pi.sub_apply, AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk, ← hs0, ← hsLast]
      rw [hsum]
      calc
        (φ (s 0 ∘ x) + φ (s (Fin.last (N + 1)) ∘ x)) -
            (φ (s 0 ∘ x) - φ (s (Fin.last (N + 1)) ∘ x))
            = (φ (s 0 ∘ x) + φ (s (Fin.last (N + 1)) ∘ x)) +
              (φ (s 0 ∘ x) + φ (s (Fin.last (N + 1)) ∘ x)) := by
              simp only [sub_eq_add_neg, CharTwo.neg_eq]
        _ = 0 := CharTwo.add_self_eq_zero _

/-- **Homotopy Invariance for Compact Spaces**: Homotopic continuous maps `f, g : X → Y` from a
compact space `X` induce the same map on Alexander–Spanier cohomology. -/
theorem AS_homotopy_invariant
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    {f g : X → Y} (hf : Continuous f) (hg : Continuous g)
    (H : X × I → Y) (hH : Continuous H)
    (h0 : ∀ x, H (x, 0) = f x) (h1 : ∀ x, H (x, 1) = g x) (k : ℕ) :
    AS_Map f hf k = AS_Map g hg k := by
  have hf_eq : f = H ∘ (fun x : X => (x, (0 : I))) := funext (fun x => (h0 x).symm)
  have hg_eq : g = H ∘ (fun x : X => (x, (1 : I))) := funext (fun x => (h1 x).symm)
  subst hf_eq; subst hg_eq
  rw [AS_Map_comp H hH (fun x : X => (x, (0 : I))) (continuous_id.prodMk continuous_const), AS_Map_comp H hH (fun x : X => (x, (1 : I))) (continuous_id.prodMk continuous_const), AS_homotopy_cylinder k]

/-- A compact contractible space has vanishing positive-degree Alexander–Spanier cohomology. -/
theorem AS_cohom_zero_of_contractible
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (x₀ : X) (H : X × I → X) (hH : Continuous H)
    (h0 : ∀ x, H (x, 0) = x) (h1 : ∀ x, H (x, 1) = x₀)
    (k : ℕ) (hk : 1 ≤ k) :
    Subsingleton (AS_Cohom X k) := by
  have hid : AS_Map (id : X → X) continuous_id k =
      AS_Map (fun _ : X => x₀) continuous_const k :=
    AS_homotopy_invariant continuous_id continuous_const H hH h0 h1 k
  -- Factor `fun _ => x₀` through `Unit`
  have hfac : AS_Map (fun _ : X => x₀) continuous_const k =
      (AS_Map (fun _ : X => ()) continuous_const k).comp
        (AS_Map (fun _ : Unit => x₀) continuous_const k) := by
    rw [← AS_Map_comp]
    rfl
  have hpunit : Subsingleton (AS_Cohom Unit k) := by
    refine AS_cohom_zero_of_zero_dim Unit ?_ k hk
    intro 𝒰 _ hcov
    have hu : () ∈ ⋃₀ 𝒰 := by rw [hcov]; trivial
    rcases hu with ⟨U, hU, huU⟩
    refine ⟨{Set.univ}, by simp, by simp, by simp, ?_⟩
    intro C hC
    rw [Finset.mem_singleton.mp hC]
    exact ⟨U, hU, fun _ _ => huU⟩
  rw [subsingleton_iff]
  intro a b
  have ha : a = 0 := by
    calc a = AS_Map (id : X → X) continuous_id k a := by rw [AS_Map_id]; rfl
    _ = AS_Map (fun _ : X => x₀) continuous_const k a := by rw [hid]
    _ = AS_Map (fun _ : X => ()) continuous_const k
          (AS_Map (fun _ : Unit => x₀) continuous_const k a) := by rw [hfac]; rfl
    _ = AS_Map (fun _ : X => ()) continuous_const k 0 := by
          congr 1; exact Subsingleton.elim _ _
    _ = 0 := map_zero _
  have hb : b = 0 := by
    calc b = AS_Map (id : X → X) continuous_id k b := by rw [AS_Map_id]; rfl
    _ = AS_Map (fun _ : X => x₀) continuous_const k b := by rw [hid]
    _ = AS_Map (fun _ : X => ()) continuous_const k
          (AS_Map (fun _ : Unit => x₀) continuous_const k b) := by rw [hfac]; rfl
    _ = AS_Map (fun _ : X => ()) continuous_const k 0 := by
          congr 1; exact Subsingleton.elim _ _
    _ = 0 := map_zero _
  rw [ha, hb]

/-- For a connected nonempty space `X`, `H̄^0(X; ZMod 2) ≃ₗ[ZMod 2] ZMod 2` via evaluation at any
point `x₀ : X`. -/
noncomputable def AS_cohom_zero_equiv_of_connected
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] (x₀ : X) :
    AS_Cohom X 0 ≃ₗ[ZMod 2] ZMod 2 := by
  -- Define the evaluation linear map AS_Cohom X 0 →ₗ[ZMod 2] ZMod 2
  let evalFunc : AS_Func X 0 →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun f => f (fun _ => x₀)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have heval_lz : ∀ f ∈ LocallyZeroSubmodule X 0, evalFunc f = 0 := by
    rintro f ⟨𝒰, _, hcov, hzero⟩
    have hx : x₀ ∈ ⋃₀ 𝒰 := by rw [hcov]; trivial
    rcases hx with ⟨U, hU, hxU⟩
    exact hzero U hU (fun _ => x₀) (fun _ => hxU)
  let evalCochain : AS_Cochain X 0 →ₗ[ZMod 2] ZMod 2 :=
    Submodule.liftQ (LocallyZeroSubmodule X 0) evalFunc heval_lz
  let evalCohom : AS_Cohom X 0 →ₗ[ZMod 2] ZMod 2 :=
    Submodule.liftQ ((AS_Complex X).coboundaries 0)
      (evalCochain.comp ((AS_Complex X).cocycles 0).subtype) (by
        intro c hc
        simp only [CochainComplexZ2.coboundaries, Submodule.mem_bot] at hc
        simp [hc])
  -- Constant cocycle map ZMod 2 →ₗ[ZMod 2] AS_Cohom X 0
  let constFunc : ZMod 2 →ₗ[ZMod 2] AS_Func X 0 :=
    { toFun := fun r _ => r
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hconst_coc : ∀ r : ZMod 2,
      (AS_Complex X).d 0 (Submodule.Quotient.mk (constFunc r)) = 0 := by
    intro r
    change Submodule.Quotient.mk (AS_Coboundary X 0 (constFunc r)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨{Set.univ}, by simp, by simp, fun _ _ x _ => ?_⟩
    rw [AS_Coboundary_apply, Fin.sum_univ_two]
    exact CharTwo.add_self_eq_zero r
  let constCohom : ZMod 2 →ₗ[ZMod 2] AS_Cohom X 0 :=
    { toFun := fun r => (AS_Complex X).mkClass 0 (Submodule.Quotient.mk (constFunc r)) (hconst_coc r)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofLinearMap evalCohom constCohom ?_ ?_
  · ext
    rfl
  · apply LinearMap.ext
    intro c
    induction c using Submodule.Quotient.induction_on with | H c =>
    rcases c with ⟨c, hc⟩
    induction c using Submodule.Quotient.induction_on with | H f =>
    have hdf : IsLocallyZero X 1 (AS_Coboundary X 0 f) :=
      (Submodule.Quotient.mk_eq_zero _).mp hc
    rcases hdf with ⟨𝒰, h𝒰_open, h𝒰_cov, h𝒰_zero⟩
    -- Show f(x) = f(x₀) for all x ∈ X by connectedness
    let S : Set X := {x | f (fun _ => x) = f (fun _ => x₀)}
    have hS_open : IsOpen S := by
      rw [isOpen_iff_forall_mem_open]
      intro x hxS
      have hxU : x ∈ ⋃₀ 𝒰 := by rw [h𝒰_cov]; trivial
      rcases hxU with ⟨U, hU, hxU⟩
      refine ⟨U, ?_, h𝒰_open U hU, hxU⟩
      intro y hyU
      have hδ := h𝒰_zero U hU ![x, y] (fun j => by fin_cases j <;> assumption)
      rw [AS_Coboundary_apply, Fin.sum_univ_two] at hδ
      have h0t : f (![x, y] ∘ (0 : Fin 2).succAbove) = f (fun _ => y) := by
        congr 1; ext j; fin_cases j; rfl
      have h1t : f (![x, y] ∘ (1 : Fin 2).succAbove) = f (fun _ => x) := by
        congr 1; ext j; fin_cases j; rfl
      rw [h0t, h1t] at hδ
      calc
        f (fun _ => y) = f (fun _ => y) + (f (fun _ => x) + f (fun _ => x)) := by
          rw [CharTwo.add_self_eq_zero, add_zero]
        _ = (f (fun _ => y) + f (fun _ => x)) + f (fun _ => x) := by rw [add_assoc]
        _ = f (fun _ => x) := by rw [hδ, zero_add]
        _ = f (fun _ => x₀) := hxS
    have hS_closed : IsClosed S := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro x hxS
      have hxU : x ∈ ⋃₀ 𝒰 := by rw [h𝒰_cov]; trivial
      rcases hxU with ⟨U, hU, hxU⟩
      refine ⟨U, ?_, h𝒰_open U hU, hxU⟩
      intro y hyU hyS
      have hδ := h𝒰_zero U hU ![x, y] (fun j => by fin_cases j <;> assumption)
      rw [AS_Coboundary_apply, Fin.sum_univ_two] at hδ
      have h0t : f (![x, y] ∘ (0 : Fin 2).succAbove) = f (fun _ => y) := by
        congr 1; ext j; fin_cases j; rfl
      have h1t : f (![x, y] ∘ (1 : Fin 2).succAbove) = f (fun _ => x) := by
        congr 1; ext j; fin_cases j; rfl
      rw [h0t, h1t] at hδ
      apply hxS
      calc
        f (fun _ => x) = (f (fun _ => y) + f (fun _ => y)) + f (fun _ => x) := by
          rw [CharTwo.add_self_eq_zero]
          exact (zero_add _).symm
        _ = f (fun _ => y) + (f (fun _ => y) + f (fun _ => x)) := by rw [add_assoc]
        _ = f (fun _ => y) := by rw [hδ, add_zero]
        _ = f (fun _ => x₀) := hyS
    have hS_univ : S = Set.univ :=
      IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨x₀, rfl⟩
    have hf_const : f = constFunc (f (fun _ => x₀)) := by
      ext t
      have ht : t = fun _ => t 0 := by ext j; fin_cases j; rfl
      rw [ht]
      have hmem : t 0 ∈ S := by rw [hS_univ]; trivial
      exact hmem
    change (AS_Complex X).mkClass 0 (Submodule.Quotient.mk (constFunc (f (fun _ => x₀)))) _ =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk f, hc⟩
    simp only [CochainComplexZ2.mkClass, ← hf_const]

/-- Any continuous map `f : X → Y` between nonempty connected spaces induces an isomorphism on
`H̄^0`. -/
lemma AS_map_zero_bijective_of_connected
    {X Y : Type*} [TopologicalSpace X] [ConnectedSpace X]
    [TopologicalSpace Y] [ConnectedSpace Y]
    (f : X → Y) (hf : Continuous f) :
    Function.Bijective (AS_Map f hf 0) := by
  obtain ⟨x₀⟩ := ‹ConnectedSpace X›.toNonempty
  have hcomm :
      (AS_cohom_zero_equiv_of_connected x₀).toLinearMap.comp (AS_Map f hf 0) =
        (AS_cohom_zero_equiv_of_connected (f x₀)).toLinearMap := by
    apply LinearMap.ext
    intro c
    induction c using Submodule.Quotient.induction_on with | H c =>
    rcases c with ⟨c, hc⟩
    induction c using Submodule.Quotient.induction_on with | H φ =>
    rfl
  have hcomp_bij : Function.Bijective
      ((AS_cohom_zero_equiv_of_connected x₀).toLinearMap.comp (AS_Map f hf 0)) := by
    rw [hcomm]
    exact (AS_cohom_zero_equiv_of_connected (f x₀)).bijective
  exact (Function.Bijective.of_comp_iff' (AS_cohom_zero_equiv_of_connected x₀).bijective _).mp
    hcomp_bij

end HomotopyAndBasicCohomology


end ScottishBook166
