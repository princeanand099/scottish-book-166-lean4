import ScottishBook166.ManifoldCohomology.Part02

open scoped unitInterval

namespace ScottishBook166

/-! ### Section 5: Compactly Supported Cohomology, Open Boxes, and the `ZMod 2`-Trace Functional -/

section CompactlySupportedCohomology

lemma zmod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
  _ = ((1 : ZMod 2) + 1) • x := (add_smul _ _ _).symm
  _ = (0 : ZMod 2) • x := by rw [CharTwo.add_self_eq_zero]
  _ = 0 := zero_smul _ _

/-- Compactly supported Alexander–Spanier cohomology `H_c^k(U; ZMod 2) := H̄^k(U⁺, {∞}; ZMod 2)`. -/
abbrev AS_CompactCohom (U : Type*) [TopologicalSpace U] (k : ℕ) :=
  AS_RelCohom (OnePoint U) ({OnePoint.infty} : Set (OnePoint U)) k

/-- Collapse map `V⁺ → U⁺` for an open subset `U ⊆ V`, sending `V \ U` and `∞` to `∞`. -/
noncomputable def onePointCollapse {X : Type*} {U V : Set X} (_hUV : U ⊆ V) :
    OnePoint ↥V → OnePoint ↥U := by
  classical
  exact fun x =>
    match x with
    | OnePoint.infty => OnePoint.infty
    | OnePoint.some v => if hv : v.1 ∈ U then OnePoint.some ⟨v.1, hv⟩ else OnePoint.infty

lemma continuous_onePointCollapse {X : Type*} [TopologicalSpace X] [T2Space X]
    {U V : Set X} (hU : IsOpen U) (hUV : U ⊆ V) :
    Continuous (onePointCollapse hUV) := by
  classical
  rw [continuous_def]
  intro O hO
  by_cases hinf : OnePoint.infty ∈ O
  · have hinf' : OnePoint.infty ∈ onePointCollapse hUV ⁻¹' O := hinf
    rw [OnePoint.isOpen_iff_of_mem hinf] at hO
    rw [OnePoint.isOpen_iff_of_mem hinf']
    have hcompl : ((OnePoint.some : ↥V → OnePoint ↥V) ⁻¹' (onePointCollapse hUV ⁻¹' O))ᶜ =
        Set.inclusion hUV '' ((OnePoint.some : ↥U → OnePoint ↥U) ⁻¹' O)ᶜ := by
      ext v
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_image, onePointCollapse]
      constructor
      · intro hv
        by_cases hvU : v.1 ∈ U
        · simp only [hvU, ↓reduceDIte] at hv; exact ⟨⟨v.1, hvU⟩, hv, rfl⟩
        · simp only [hvU, ↓reduceDIte] at hv; exact absurd hinf hv
      · rintro ⟨u, hu, rfl⟩
        simp only [u.2, ↓reduceDIte]; exact hu
    rw [hcompl]
    have hcompV := hO.2.image (continuous_inclusion hUV)
    exact ⟨hcompV.isClosed, hcompV⟩
  · have hinf' : OnePoint.infty ∉ onePointCollapse hUV ⁻¹' O := hinf
    rw [OnePoint.isOpen_iff_of_notMem hinf] at hO
    rw [OnePoint.isOpen_iff_of_notMem hinf']
    have hpre : (OnePoint.some : ↥V → OnePoint ↥V) ⁻¹' (onePointCollapse hUV ⁻¹' O) =
        Set.inclusion hUV '' ((OnePoint.some : ↥U → OnePoint ↥U) ⁻¹' O) := by
      ext v
      simp only [Set.mem_preimage, Set.mem_image, onePointCollapse]
      constructor
      · intro hv
        by_cases hvU : v.1 ∈ U
        · simp only [hvU, ↓reduceDIte] at hv; exact ⟨⟨v.1, hvU⟩, hv, rfl⟩
        · simp only [hvU, ↓reduceDIte] at hv; exact absurd hv hinf
      · rintro ⟨u, hu, rfl⟩
        simp only [u.2, ↓reduceDIte]; exact hu
    rw [hpre]
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hO
    have heq : Set.inclusion hUV '' ((OnePoint.some : ↥U → OnePoint ↥U) ⁻¹' O) =
        (Subtype.val : ↥V → X) ⁻¹' (W ∩ U) := by
      ext v
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have huW : u.1 ∈ W := by
          have : u ∈ (Subtype.val : ↥U → X) ⁻¹' W := by rw [hW_eq]; exact hu
          exact this
        exact ⟨huW, u.2⟩
      · rintro ⟨hvW, hvU⟩
        refine ⟨⟨v.1, hvU⟩, ?_, rfl⟩
        change (⟨v.1, hvU⟩ : ↥U) ∈ (OnePoint.some : ↥U → OnePoint ↥U) ⁻¹' O
        rw [← hW_eq]; exact hvW
    rw [heq]
    exact (hW_open.inter hU).preimage continuous_subtype_val

/-- Covariant extension-by-zero map `H_c^k(U) →ₗ[ZMod 2] H_c^k(V)` for open `U ⊆ V`. -/
noncomputable def AS_extZero {X : Type*} [TopologicalSpace X] [T2Space X]
    {U V : Set X} (hU : IsOpen U) (hUV : U ⊆ V) (k : ℕ) :
    AS_CompactCohom ↥U k →ₗ[ZMod 2] AS_CompactCohom ↥V k :=
  AS_RelMap (onePointCollapse hUV) (continuous_onePointCollapse hU hUV) (by simp [onePointCollapse]) k

lemma AS_extZero_id {X : Type*} [TopologicalSpace X] [T2Space X]
    {U : Set X} (hU : IsOpen U) (k : ℕ) :
    AS_extZero hU Set.Subset.rfl k = LinearMap.id := by
  have heq : onePointCollapse (Set.Subset.rfl : U ⊆ U) = id := by
    ext x
    cases x with
    | infty => rfl
    | coe u => simp [onePointCollapse, u.2]
  apply LinearMap.ext; intro c
  induction c using Submodule.Quotient.induction_on with | H c =>
  rcases c with ⟨⟨c, hc'⟩, hc⟩
  induction c using Submodule.Quotient.induction_on with | H φ =>
  change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk
    (AS_FuncPullback (onePointCollapse (Set.Subset.rfl : U ⊆ U)) k φ), _⟩, _⟩ :
    AS_CompactCohom ↥U k) = _
  simp only [heq]; rfl

lemma AS_extZero_comp {X : Type*} [TopologicalSpace X] [T2Space X]
    {U V W : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (hVW : V ⊆ W) (k : ℕ) :
    (AS_extZero hV hVW k).comp (AS_extZero hU hUV k) = AS_extZero hU (hUV.trans hVW) k := by
  have heq : onePointCollapse hUV ∘ onePointCollapse hVW = onePointCollapse (hUV.trans hVW) := by
    ext x
    cases x with
    | infty => rfl
    | coe w =>
      simp only [Function.comp_apply, onePointCollapse]
      by_cases hwV : w.1 ∈ V
      · simp only [hwV, ↓reduceDIte]
      · have hwU : w.1 ∉ U := fun h => hwV (hUV h)
        simp only [hwV, hwU, ↓reduceDIte]
  rw [AS_extZero, AS_extZero, AS_extZero, ← AS_RelMap_comp]
  apply LinearMap.ext; intro c
  induction c using Submodule.Quotient.induction_on with | H c =>
  rcases c with ⟨⟨c, hc'⟩, hc⟩
  induction c using Submodule.Quotient.induction_on with | H φ =>
  change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk
    (AS_FuncPullback (onePointCollapse hUV ∘ onePointCollapse hVW) k φ), _⟩, _⟩ :
    AS_CompactCohom ↥W k) = _
  simp only [heq]; rfl

/-- Collapse map `X⁺ → U⁺` for an open subset `U ⊆ X`. -/
noncomputable def onePointCollapseFull {X : Type*} (U : Set X) : OnePoint X → OnePoint ↥U := by
  classical
  exact fun x =>
    match x with
    | OnePoint.infty => OnePoint.infty
    | OnePoint.some a => if ha : a ∈ U then OnePoint.some ⟨a, ha⟩ else OnePoint.infty

lemma continuous_onePointCollapseFull {X : Type*} [TopologicalSpace X] [T2Space X]
    {U : Set X} (hU : IsOpen U) : Continuous (onePointCollapseFull U) := by
  classical
  rw [continuous_def]
  intro O hO
  by_cases hinf : OnePoint.infty ∈ O
  · have hinf' : OnePoint.infty ∈ onePointCollapseFull U ⁻¹' O := hinf
    rw [OnePoint.isOpen_iff_of_mem hinf] at hO
    rw [OnePoint.isOpen_iff_of_mem hinf']
    have hcompl : ((OnePoint.some : X → OnePoint X) ⁻¹' (onePointCollapseFull U ⁻¹' O))ᶜ =
        Subtype.val '' ((OnePoint.some : ↥U → OnePoint ↥U) ⁻¹' O)ᶜ := by
      ext a
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_image, onePointCollapseFull]
      constructor
      · intro ha
        by_cases haU : a ∈ U
        · simp only [haU, ↓reduceDIte] at ha; exact ⟨⟨a, haU⟩, ha, rfl⟩
        · simp only [haU, ↓reduceDIte] at ha; exact absurd hinf ha
      · rintro ⟨u, hu, rfl⟩
        simp only [u.2, ↓reduceDIte]; exact hu
    rw [hcompl]
    have hcompX := hO.2.image continuous_subtype_val
    exact ⟨hcompX.isClosed, hcompX⟩
  · have hinf' : OnePoint.infty ∉ onePointCollapseFull U ⁻¹' O := hinf
    rw [OnePoint.isOpen_iff_of_notMem hinf] at hO
    rw [OnePoint.isOpen_iff_of_notMem hinf']
    have hpre : (OnePoint.some : X → OnePoint X) ⁻¹' (onePointCollapseFull U ⁻¹' O) =
        Subtype.val '' ((OnePoint.some : ↥U → OnePoint ↥U) ⁻¹' O) := by
      ext a
      simp only [Set.mem_preimage, Set.mem_image, onePointCollapseFull]
      constructor
      · intro ha
        by_cases haU : a ∈ U
        · simp only [haU, ↓reduceDIte] at ha; exact ⟨⟨a, haU⟩, ha, rfl⟩
        · simp only [haU, ↓reduceDIte] at ha; exact absurd ha hinf
      · rintro ⟨u, hu, rfl⟩
        simp only [u.2, ↓reduceDIte]; exact hu
    rw [hpre]
    exact hU.isOpenMap_subtype_val _ hO

/-- Excision isomorphism `H_c^k(U) ≃ₗ[ZMod 2] H̄^k(X⁺, (some '' U)ᶜ)` for open `U ⊆ X`. -/
lemma AS_compactCohom_excision_bijective
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {U : Set X} (hU : IsOpen U) (k : ℕ) :
    Function.Bijective
      (AS_RelMap (A := ((OnePoint.some : X → OnePoint X) '' U)ᶜ)
        (B := ({OnePoint.infty} : Set (OnePoint ↥U)))
        (onePointCollapseFull U) (continuous_onePointCollapseFull hU)
        (by
          rintro _ ⟨x, hx, rfl⟩
          cases x with
          | infty => rfl
          | coe a =>
            have haU : a ∉ U := fun h => hx ⟨a, h, rfl⟩
            simp [onePointCollapseFull, haU]) k) := by
  have hU_lc : LocallyCompactSpace ↥U := hU.locallyCompactSpace
  have hclA : IsClosed ((OnePoint.some : X → OnePoint X) '' U)ᶜ :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap U hU).isClosed_compl
  have hclB : IsClosed ({OnePoint.infty} : Set (OnePoint ↥U)) := isClosed_singleton
  have hbij : Set.BijOn (onePointCollapseFull U)
      (((OnePoint.some : X → OnePoint X) '' U)ᶜ)ᶜ
      ({OnePoint.infty} : Set (OnePoint ↥U))ᶜ := by
    rw [compl_compl]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨a, haU, rfl⟩
      simp [onePointCollapseFull, haU]
    · rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ h
      simp only [onePointCollapseFull, ha₁, ha₂, ↓reduceDIte] at h
      have hsub : (⟨a₁, ha₁⟩ : ↥U) = ⟨a₂, ha₂⟩ := Option.some.inj h
      exact congrArg (OnePoint.some ∘ Subtype.val) hsub
    · intro y hy
      cases y with
      | infty => exact absurd rfl hy
      | coe u =>
        refine ⟨OnePoint.some u.1, ⟨u.1, u.2, rfl⟩, ?_⟩
        simp [onePointCollapseFull, u.2]
  exact AS_strong_excision hclA hclB (onePointCollapseFull U)
    (continuous_onePointCollapseFull hU) _ hbij k

/-- Covariant Mayer–Vietoris surjectivity for `AS_CompactCohom` on open `U, V ⊆ X`. -/
lemma AS_compactCohom_mv_surj
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (k : ℕ)
    (hvanish : Subsingleton (AS_CompactCohom ↥(U ∩ V) (k + 1)))
    (w : AS_CompactCohom ↥(U ∪ V) k) :
    ∃ (x : AS_CompactCohom ↥U k) (y : AS_CompactCohom ↥V k),
      AS_extZero hU Set.subset_union_left k x + AS_extZero hV Set.subset_union_right k y = w := by
  have hUV_lc : LocallyCompactSpace ↥(U ∪ V) := (hU.union hV).locallyCompactSpace
  let U' : Set ↥(U ∪ V) := (Subtype.val : ↥(U ∪ V) → X) ⁻¹' U
  let V' : Set ↥(U ∪ V) := (Subtype.val : ↥(U ∪ V) → X) ⁻¹' V
  have hU'_open : IsOpen U' := hU.preimage continuous_subtype_val
  have hV'_open : IsOpen V' := hV.preimage continuous_subtype_val
  let A : Set (OnePoint ↥(U ∪ V)) := (OnePoint.some '' U')ᶜ
  let B : Set (OnePoint ↥(U ∪ V)) := (OnePoint.some '' V')ᶜ
  have hA_closed : IsClosed A := (OnePoint.isOpenEmbedding_coe.isOpenMap U' hU'_open).isClosed_compl
  have hB_closed : IsClosed B := (OnePoint.isOpenEmbedding_coe.isOpenMap V' hV'_open).isClosed_compl
  have hAB_inter : A ∩ B = {OnePoint.infty} := by
    ext z
    cases z with
    | infty => simp [A, B]
    | coe x =>
      simp only [A, B, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_image, Set.mem_singleton_iff,
        OnePoint.coe_ne_infty, iff_false, not_and, not_not]
      intro hnotU
      rcases x.2 with hxU | hxV
      · exact absurd ⟨x, hxU, rfl⟩ hnotU
      · exact ⟨x, hxV, rfl⟩
  have hAB_union : A ∪ B = (OnePoint.some '' (U' ∩ V'))ᶜ := by
    ext z
    cases z with
    | infty => simp [A, B]
    | coe x =>
      simp only [A, B, Set.mem_union, Set.mem_compl_iff, Set.mem_image, Set.mem_inter_iff]
      constructor
      · rintro (h | h) ⟨y, ⟨hyU, hyV⟩, hEq⟩
        · exact h ⟨y, hyU, hEq⟩
        · exact h ⟨y, hyV, hEq⟩
      · intro h
        by_cases hxU : x ∈ U'
        · right; rintro ⟨y, hyV, hEq⟩
          have hyx : y = x := Option.some.inj hEq
          exact h ⟨x, ⟨hxU, hyx ▸ hyV⟩, rfl⟩
        · left; rintro ⟨y, hyU, hEq⟩
          have hyx : y = x := Option.some.inj hEq
          exact hxU (hyx ▸ hyU)
  -- Excision homeomorphisms identifying U', V', U' ∩ V' with U, V, U ∩ V
  let eU : ↥U ≃ₜ ↥U' :=
    { toFun := fun u => ⟨⟨u.1, Or.inl u.2⟩, u.2⟩
      invFun := fun u => ⟨u.1.1, u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
  let eV : ↥V ≃ₜ ↥V' :=
    { toFun := fun v => ⟨⟨v.1, Or.inr v.2⟩, v.2⟩
      invFun := fun v => ⟨v.1.1, v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
  let eUV : ↥(U ∩ V) ≃ₜ ↥(U' ∩ V') :=
    { toFun := fun z => ⟨⟨z.1, Or.inl z.2.1⟩, z.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
  -- Show Subsingleton (AS_RelCohom (OnePoint (U ∪ V)) (A ∪ B) (k + 1))
  have hvanish_AB : Subsingleton (AS_RelCohom (OnePoint ↥(U ∪ V)) (A ∪ B) (k + 1)) := by
    rw [hAB_union]
    have hbij1 := AS_compactCohom_excision_bijective (hU'_open.inter hV'_open) (k + 1)
    let eOne := Homeomorph.onePointCongr eUV
    have hbij2 := (AS_RelMap_homeomorph (A := {OnePoint.infty}) (B := {OnePoint.infty}) eOne (by ext z; cases z <;> simp [eOne]) (k + 1)).bijective
    have : Subsingleton (AS_CompactCohom ↥(U' ∩ V') (k + 1)) :=
      (LinearEquiv.ofBijective _ hbij2).toEquiv.subsingleton
    exact (LinearEquiv.ofBijective _ hbij1).symm.toEquiv.subsingleton
  -- Apply AS_mayerVietoris_surj
  let hw' : AS_RelCohom (OnePoint ↥(U ∪ V)) (A ∩ B) k :=
    AS_RelMap (A := A ∩ B) (B := {OnePoint.infty}) (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V))
      continuous_id (by rw [hAB_inter]; simp) k w
  obtain ⟨xA, yB, hxy⟩ := AS_mayerVietoris_surj hA_closed hB_closed k hvanish_AB hw'
  -- Lift xA ∈ H^k(Z, A) to x ∈ H_c^k(U) and yB ∈ H^k(Z, B) to y ∈ H_c^k(V)
  have hbijU := AS_compactCohom_excision_bijective hU'_open k
  have hbijV := AS_compactCohom_excision_bijective hV'_open k
  obtain ⟨x', hx'⟩ := hbijU.2 xA
  obtain ⟨y', hy'⟩ := hbijV.2 yB
  let eOneU := Homeomorph.onePointCongr eU
  let eOneV := Homeomorph.onePointCongr eV
  let x : AS_CompactCohom ↥U k := AS_RelMap eOneU eOneU.continuous (by simp [eOneU]) k x'
  let y : AS_CompactCohom ↥V k := AS_RelMap eOneV eOneV.continuous (by simp [eOneV]) k y'
  refine ⟨x, y, ?_⟩
  have hcommU : AS_extZero hU Set.subset_union_left k x =
      AS_RelMap (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V)) continuous_id (by rw [← hAB_inter]; simp) k xA := by
    rw [← hx']
    induction x' using Submodule.Quotient.induction_on with | H x' =>
    rcases x' with ⟨⟨c, hc'⟩, hc⟩
    induction c using Submodule.Quotient.induction_on with | H φ =>
    change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩ : AS_CompactCohom ↥(U ∪ V) k) =
      Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩
    have hfun : ∀ z : OnePoint ↥(U ∪ V),
        eOneU (onePointCollapse (Set.subset_union_left : U ⊆ U ∪ V) z) =
        onePointCollapseFull U' z := by
      intro z
      cases z with
      | infty => rfl
      | coe w =>
        simp only [onePointCollapse, onePointCollapseFull, eOneU, eU, U', Set.mem_preimage]
        by_cases hwU : w.1 ∈ U <;> simp [hwU]
    have hpf : AS_FuncPullback (onePointCollapse (Set.subset_union_left : U ⊆ U ∪ V)) k
        (AS_FuncPullback eOneU k φ) = AS_FuncPullback (onePointCollapseFull U') k φ := by
      ext t; simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; ext j; exact hfun (t j)
    simp only [hpf]
    rfl
  have hcommV : AS_extZero hV Set.subset_union_right k y =
      AS_RelMap (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V)) continuous_id (by rw [← hAB_inter]; simp) k yB := by
    rw [← hy']
    induction y' using Submodule.Quotient.induction_on with | H y' =>
    rcases y' with ⟨⟨c, hc'⟩, hc⟩
    induction c using Submodule.Quotient.induction_on with | H φ =>
    change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩ : AS_CompactCohom ↥(U ∪ V) k) =
      Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩
    have hfun : ∀ z : OnePoint ↥(U ∪ V),
        eOneV (onePointCollapse (Set.subset_union_right : V ⊆ U ∪ V) z) =
        onePointCollapseFull V' z := by
      intro z
      cases z with
      | infty => rfl
      | coe w =>
        simp only [onePointCollapse, onePointCollapseFull, eOneV, eV, V', Set.mem_preimage]
        by_cases hwV : w.1 ∈ V <;> simp [hwV]
    have hpf : AS_FuncPullback (onePointCollapse (Set.subset_union_right : V ⊆ U ∪ V)) k
        (AS_FuncPullback eOneV k φ) = AS_FuncPullback (onePointCollapseFull V') k φ := by
      ext t; simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; ext j; exact hfun (t j)
    simp only [hpf]
    rfl
  rw [hcommU, hcommV]
  have hpush := congrArg (AS_RelMap (A := {OnePoint.infty}) (B := A ∩ B)
    (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V)) continuous_id (by rw [hAB_inter]; simp) k) hxy
  rw [map_add] at hpush
  have h1 : AS_RelMap (A := {OnePoint.infty}) (B := A ∩ B) (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V))
      continuous_id (by rw [hAB_inter]; simp) k
      (AS_RelMap (A := A ∩ B) (B := A) (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V)) continuous_id (by simp) k xA) =
      AS_RelMap (A := {OnePoint.infty}) (B := A) (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V))
      continuous_id (by rw [← hAB_inter]; simp) k xA := by
    induction xA using Submodule.Quotient.induction_on with | H u =>
    rcases u with ⟨⟨c, hc'⟩, hc⟩; induction c using Submodule.Quotient.induction_on with | H φ => rfl
  have h2 : AS_RelMap (A := {OnePoint.infty}) (B := A ∩ B) (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V))
      continuous_id (by rw [hAB_inter]; simp) k
      (AS_RelMap (A := A ∩ B) (B := B) (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V)) continuous_id (by simp) k yB) =
      AS_RelMap (A := {OnePoint.infty}) (B := B) (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V))
      continuous_id (by rw [← hAB_inter]; simp) k yB := by
    induction yB using Submodule.Quotient.induction_on with | H u =>
    rcases u with ⟨⟨c, hc'⟩, hc⟩; induction c using Submodule.Quotient.induction_on with | H φ => rfl
  have h3 : AS_RelMap (A := {OnePoint.infty}) (B := A ∩ B) (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V))
      continuous_id (by rw [hAB_inter]; simp) k hw' = w := by
    induction w using Submodule.Quotient.induction_on with | H u =>
    rcases u with ⟨⟨c, hc'⟩, hc⟩; induction c using Submodule.Quotient.induction_on with | H φ => rfl
  rw [h1, h2, h3] at hpush
  exact hpush

/-- Covariant Mayer–Vietoris exactness at `H_c^k(U) ⊕ H_c^k(V)` for open `U, V ⊆ X`. -/
lemma AS_compactCohom_mv_exact
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (k : ℕ)
    (x : AS_CompactCohom ↥U k) (y : AS_CompactCohom ↥V k)
    (hsum : AS_extZero hU Set.subset_union_left k x + AS_extZero hV Set.subset_union_right k y = 0) :
    ∃ z : AS_CompactCohom ↥(U ∩ V) k,
      AS_extZero (hU.inter hV) Set.inter_subset_left k z = x ∧
      AS_extZero (hU.inter hV) Set.inter_subset_right k z = y := by
  have hUV_lc : LocallyCompactSpace ↥(U ∪ V) := (hU.union hV).locallyCompactSpace
  let U' : Set ↥(U ∪ V) := (Subtype.val : ↥(U ∪ V) → X) ⁻¹' U
  let V' : Set ↥(U ∪ V) := (Subtype.val : ↥(U ∪ V) → X) ⁻¹' V
  have hU'_open : IsOpen U' := hU.preimage continuous_subtype_val
  have hV'_open : IsOpen V' := hV.preimage continuous_subtype_val
  let A : Set (OnePoint ↥(U ∪ V)) := (OnePoint.some '' U')ᶜ
  let B : Set (OnePoint ↥(U ∪ V)) := (OnePoint.some '' V')ᶜ
  have hA_closed : IsClosed A := (OnePoint.isOpenEmbedding_coe.isOpenMap U' hU'_open).isClosed_compl
  have hB_closed : IsClosed B := (OnePoint.isOpenEmbedding_coe.isOpenMap V' hV'_open).isClosed_compl
  have hAB_inter : A ∩ B = {OnePoint.infty} := by
    ext z
    cases z with
    | infty => simp [A, B]
    | coe w =>
      simp only [A, B, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_image, Set.mem_singleton_iff,
        OnePoint.coe_ne_infty, iff_false, not_and, not_not]
      intro hnotU
      rcases w.2 with hwU | hwV
      · exact absurd ⟨w, hwU, rfl⟩ hnotU
      · exact ⟨w, hwV, rfl⟩
  have hAB_union : A ∪ B = (OnePoint.some '' (U' ∩ V'))ᶜ := by
    ext z
    cases z with
    | infty => simp [A, B]
    | coe w =>
      simp only [A, B, Set.mem_union, Set.mem_compl_iff, Set.mem_image, Set.mem_inter_iff]
      constructor
      · rintro (h | h) ⟨y', ⟨hyU, hyV⟩, hEq⟩
        · exact h ⟨y', hyU, hEq⟩
        · exact h ⟨y', hyV, hEq⟩
      · intro h
        by_cases hwU : w ∈ U'
        · right; rintro ⟨y', hyV, hEq⟩
          have hyw : y' = w := Option.some.inj hEq
          exact h ⟨w, ⟨hwU, hyw ▸ hyV⟩, rfl⟩
        · left; rintro ⟨y', hyU, hEq⟩
          have hyw : y' = w := Option.some.inj hEq
          exact hwU (hyw ▸ hyU)
  let eU : ↥U ≃ₜ ↥U' :=
    { toFun := fun u => ⟨⟨u.1, Or.inl u.2⟩, u.2⟩
      invFun := fun u => ⟨u.1.1, u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
  let eV : ↥V ≃ₜ ↥V' :=
    { toFun := fun v => ⟨⟨v.1, Or.inr v.2⟩, v.2⟩
      invFun := fun v => ⟨v.1.1, v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
  let eUV : ↥(U ∩ V) ≃ₜ ↥(U' ∩ V') :=
    { toFun := fun z => ⟨⟨z.1, Or.inl z.2.1⟩, z.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
  let eOneU := Homeomorph.onePointCongr eU
  let eOneV := Homeomorph.onePointCongr eV
  let eOneUV := Homeomorph.onePointCongr eUV
  let x' : AS_CompactCohom ↥U' k := AS_RelMap eOneU.symm eOneU.symm.continuous (by simp [eOneU]) k x
  let y' : AS_CompactCohom ↥V' k := AS_RelMap eOneV.symm eOneV.symm.continuous (by simp [eOneV]) k y
  let xA : AS_RelCohom (OnePoint ↥(U ∪ V)) A k :=
    AS_RelMap (A := A) (B := {OnePoint.infty}) (onePointCollapseFull U')
      (continuous_onePointCollapseFull hU'_open) (by
        rintro _ ⟨w, hw, rfl⟩
        cases w with
        | infty => rfl
        | coe a =>
          have haU : a ∉ U' := fun h => hw ⟨a, h, rfl⟩
          simp [onePointCollapseFull, haU]) k x'
  let yB : AS_RelCohom (OnePoint ↥(U ∪ V)) B k :=
    AS_RelMap (A := B) (B := {OnePoint.infty}) (onePointCollapseFull V')
      (continuous_onePointCollapseFull hV'_open) (by
        rintro _ ⟨w, hw, rfl⟩
        cases w with
        | infty => rfl
        | coe a =>
          have haV : a ∉ V' := fun h => hw ⟨a, h, rfl⟩
          simp [onePointCollapseFull, haV]) k y'
  have hxA_eq : AS_RelMap (A := {OnePoint.infty}) (B := A)
      (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V)) continuous_id (by rw [← hAB_inter]; simp) k xA =
      AS_extZero hU Set.subset_union_left k x := by
    induction x using Submodule.Quotient.induction_on with | H x =>
    rcases x with ⟨⟨c, hc'⟩, hc⟩
    induction c using Submodule.Quotient.induction_on with | H φ =>
    change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩ : AS_CompactCohom ↥(U ∪ V) k) =
      Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩
    have hfun : ∀ z : OnePoint ↥(U ∪ V),
        eOneU.symm (onePointCollapseFull U' z) =
        onePointCollapse (Set.subset_union_left : U ⊆ U ∪ V) z := by
      intro z
      cases z with
      | infty => rfl
      | coe w =>
        simp only [onePointCollapse, onePointCollapseFull, eOneU, eU, U', Set.mem_preimage]
        by_cases hwU : w.1 ∈ U <;> simp [hwU]
    have hpf : AS_FuncPullback (onePointCollapseFull U') k (AS_FuncPullback eOneU.symm k φ) =
        AS_FuncPullback (onePointCollapse (Set.subset_union_left : U ⊆ U ∪ V)) k φ := by
      ext t; simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; ext j; exact hfun (t j)
    simp only [hpf]; rfl
  have hyB_eq : AS_RelMap (A := {OnePoint.infty}) (B := B)
      (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V)) continuous_id (by rw [← hAB_inter]; simp) k yB =
      AS_extZero hV Set.subset_union_right k y := by
    induction y using Submodule.Quotient.induction_on with | H y =>
    rcases y with ⟨⟨c, hc'⟩, hc⟩
    induction c using Submodule.Quotient.induction_on with | H φ =>
    change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩ : AS_CompactCohom ↥(U ∪ V) k) =
      Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩
    have hfun : ∀ z : OnePoint ↥(U ∪ V),
        eOneV.symm (onePointCollapseFull V' z) =
        onePointCollapse (Set.subset_union_right : V ⊆ U ∪ V) z := by
      intro z
      cases z with
      | infty => rfl
      | coe w =>
        simp only [onePointCollapse, onePointCollapseFull, eOneV, eV, V', Set.mem_preimage]
        by_cases hwV : w.1 ∈ V <;> simp [hwV]
    have hpf : AS_FuncPullback (onePointCollapseFull V') k (AS_FuncPullback eOneV.symm k φ) =
        AS_FuncPullback (onePointCollapse (Set.subset_union_right : V ⊆ U ∪ V)) k φ := by
      ext t; simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; ext j; exact hfun (t j)
    simp only [hpf]; rfl
  -- In ZMod 2, a + b = 0 ↔ a = b
  have hEq_inf : AS_RelMap (A := {OnePoint.infty}) (B := A)
      (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V)) continuous_id (by rw [← hAB_inter]; simp) k xA =
      AS_RelMap (A := {OnePoint.infty}) (B := B)
      (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V)) continuous_id (by rw [← hAB_inter]; simp) k yB := by
    rw [hxA_eq, hyB_eq]
    calc
      AS_extZero hU Set.subset_union_left k x
          = AS_extZero hU Set.subset_union_left k x +
            (AS_extZero hV Set.subset_union_right k y + AS_extZero hV Set.subset_union_right k y) := by
              rw [zmod2_add_self (AS_extZero hV Set.subset_union_right k y), add_zero]
      _ = (AS_extZero hU Set.subset_union_left k x + AS_extZero hV Set.subset_union_right k y) +
            AS_extZero hV Set.subset_union_right k y := by rw [add_assoc]
      _ = AS_extZero hV Set.subset_union_right k y := by rw [hsum, zero_add]
  -- Apply AS_mayerVietoris_exact_mid
  have hEq_AB : AS_RelMap (A := A ∩ B) (B := A) (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V))
      continuous_id (by simp) k xA =
      AS_RelMap (A := A ∩ B) (B := B) (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V))
      continuous_id (by simp) k yB := by
    have hpush := congrArg (AS_RelMap (A := A ∩ B) (B := {OnePoint.infty})
      (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V)) continuous_id (by rw [hAB_inter]; simp) k) hEq_inf
    have h1 : AS_RelMap (A := A ∩ B) (B := {OnePoint.infty}) (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V))
        continuous_id (by rw [hAB_inter]; simp) k
        (AS_RelMap (A := {OnePoint.infty}) (B := A) (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V))
          continuous_id (by rw [← hAB_inter]; simp) k xA) =
        AS_RelMap (A := A ∩ B) (B := A) (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V)) continuous_id (by simp) k xA := by
      induction xA using Submodule.Quotient.induction_on with | H u =>
      rcases u with ⟨⟨c, hc'⟩, hc⟩; induction c using Submodule.Quotient.induction_on with | H φ => rfl
    have h2 : AS_RelMap (A := A ∩ B) (B := {OnePoint.infty}) (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V))
        continuous_id (by rw [hAB_inter]; simp) k
        (AS_RelMap (A := {OnePoint.infty}) (B := B) (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V))
          continuous_id (by rw [← hAB_inter]; simp) k yB) =
        AS_RelMap (A := A ∩ B) (B := B) (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V)) continuous_id (by simp) k yB := by
      induction yB using Submodule.Quotient.induction_on with | H u =>
      rcases u with ⟨⟨c, hc'⟩, hc⟩; induction c using Submodule.Quotient.induction_on with | H φ => rfl
    rw [h1, h2] at hpush
    exact hpush
  obtain ⟨zAB, hzA, hzB⟩ := AS_mayerVietoris_exact_mid hA_closed hB_closed k xA yB hEq_AB
  have hbijUV := AS_compactCohom_excision_bijective (hU'_open.inter hV'_open) k
  let hzAB' : AS_RelCohom (OnePoint ↥(U ∪ V)) (OnePoint.some '' (U' ∩ V'))ᶜ k :=
    AS_RelMap (A := (OnePoint.some '' (U' ∩ V'))ᶜ) (B := A ∪ B)
      (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V)) continuous_id (by rw [hAB_union]; simp) k zAB
  obtain ⟨z', hz'⟩ := hbijUV.2 hzAB'
  let z : AS_CompactCohom ↥(U ∩ V) k := AS_RelMap eOneUV eOneUV.continuous (by simp [eOneUV]) k z'
  refine ⟨z, ?_, ?_⟩
  · -- Check AS_extZero (U ∩ V) U z = x via injectivity of excision U' → Z
    have hbijU := AS_compactCohom_excision_bijective hU'_open k
    apply (AS_RelMap_homeomorph (A := {OnePoint.infty}) (B := {OnePoint.infty}) eOneU.symm (by ext w; cases w <;> simp [eOneU]) k).injective
    apply hbijU.1
    change AS_RelMap (A := A) (B := {OnePoint.infty}) (onePointCollapseFull U')
      (continuous_onePointCollapseFull hU'_open) _ k
      (AS_RelMap eOneU.symm eOneU.symm.continuous _ k (AS_extZero (hU.inter hV) Set.inter_subset_left k z)) = xA
    rw [← hzA]
    have hz'_eq : AS_RelMap (A := A) (B := (OnePoint.some '' (U' ∩ V'))ᶜ)
        (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V)) continuous_id (by rw [← hAB_union]; simp) k
        (AS_RelMap (A := (OnePoint.some '' (U' ∩ V'))ᶜ) (B := {OnePoint.infty})
          (onePointCollapseFull (U' ∩ V')) (continuous_onePointCollapseFull (hU'_open.inter hV'_open))
          (by rintro _ ⟨w, hw, rfl⟩; cases w with | infty => rfl | coe a =>
            have ha : a ∉ U' ∩ V' := fun h => hw ⟨a, h, rfl⟩
            simp [onePointCollapseFull, ha]) k z') =
        AS_RelMap (A := A) (B := A ∪ B) (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V))
          continuous_id (by simp) k zAB := by
      rw [hz']
      induction zAB using Submodule.Quotient.induction_on with | H u =>
      rcases u with ⟨⟨c, hc'⟩, hc⟩; induction c using Submodule.Quotient.induction_on with | H φ => rfl
    rw [← hz'_eq]
    induction z' using Submodule.Quotient.induction_on with | H z' =>
    rcases z' with ⟨⟨c, hc'⟩, hc⟩
    induction c using Submodule.Quotient.induction_on with | H φ =>
    change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩ : AS_RelCohom (OnePoint ↥(U ∪ V)) A k) =
      Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩
    have hfun : ∀ w : OnePoint ↥(U ∪ V),
        eOneUV (onePointCollapse (Set.inter_subset_left : U ∩ V ⊆ U)
          (eOneU.symm (onePointCollapseFull U' w))) = onePointCollapseFull (U' ∩ V') w := by
      intro w
      cases w with
      | infty => rfl
      | coe a =>
        simp only [onePointCollapse, onePointCollapseFull, eOneUV, eOneU, eUV, eU, U', V',
          Set.mem_preimage, Set.mem_inter_iff]
        by_cases haU : a.1 ∈ U
        · by_cases haV : a.1 ∈ V <;> simp [haU, haV]
        · simp [haU]
    have hpf : AS_FuncPullback (onePointCollapseFull U') k
        (AS_FuncPullback eOneU.symm k
          (AS_FuncPullback (onePointCollapse (Set.inter_subset_left : U ∩ V ⊆ U)) k
            (AS_FuncPullback eOneUV k φ))) =
        AS_FuncPullback (onePointCollapseFull (U' ∩ V')) k φ := by
      ext t; simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; ext j; exact hfun (t j)
    simp only [hpf]; rfl
  · -- Symmetric for V
    have hbijV := AS_compactCohom_excision_bijective hV'_open k
    apply (AS_RelMap_homeomorph (A := {OnePoint.infty}) (B := {OnePoint.infty}) eOneV.symm (by ext w; cases w <;> simp [eOneV]) k).injective
    apply hbijV.1
    change AS_RelMap (A := B) (B := {OnePoint.infty}) (onePointCollapseFull V')
      (continuous_onePointCollapseFull hV'_open) _ k
      (AS_RelMap eOneV.symm eOneV.symm.continuous _ k (AS_extZero (hU.inter hV) Set.inter_subset_right k z)) = yB
    rw [← hzB]
    have hz'_eq : AS_RelMap (A := B) (B := (OnePoint.some '' (U' ∩ V'))ᶜ)
        (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V)) continuous_id (by rw [← hAB_union]; simp) k
        (AS_RelMap (A := (OnePoint.some '' (U' ∩ V'))ᶜ) (B := {OnePoint.infty})
          (onePointCollapseFull (U' ∩ V')) (continuous_onePointCollapseFull (hU'_open.inter hV'_open))
          (by rintro _ ⟨w, hw, rfl⟩; cases w with | infty => rfl | coe a =>
            have ha : a ∉ U' ∩ V' := fun h => hw ⟨a, h, rfl⟩
            simp [onePointCollapseFull, ha]) k z') =
        AS_RelMap (A := B) (B := A ∪ B) (id : OnePoint ↥(U ∪ V) → OnePoint ↥(U ∪ V))
          continuous_id (by simp) k zAB := by
      rw [hz']
      induction zAB using Submodule.Quotient.induction_on with | H u =>
      rcases u with ⟨⟨c, hc'⟩, hc⟩; induction c using Submodule.Quotient.induction_on with | H φ => rfl
    rw [← hz'_eq]
    induction z' using Submodule.Quotient.induction_on with | H z' =>
    rcases z' with ⟨⟨c, hc'⟩, hc⟩
    induction c using Submodule.Quotient.induction_on with | H φ =>
    change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩ : AS_RelCohom (OnePoint ↥(U ∪ V)) B k) =
      Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk _, _⟩, _⟩
    have hfun : ∀ w : OnePoint ↥(U ∪ V),
        eOneUV (onePointCollapse (Set.inter_subset_right : U ∩ V ⊆ V)
          (eOneV.symm (onePointCollapseFull V' w))) = onePointCollapseFull (U' ∩ V') w := by
      intro w
      cases w with
      | infty => rfl
      | coe a =>
        simp only [onePointCollapse, onePointCollapseFull, eOneUV, eOneV, eUV, eV, U', V',
          Set.mem_preimage, Set.mem_inter_iff]
        by_cases haV : a.1 ∈ V
        · by_cases haU : a.1 ∈ U <;> simp [haU, haV]
        · simp [haV]
    have hpf : AS_FuncPullback (onePointCollapseFull V') k
        (AS_FuncPullback eOneV.symm k
          (AS_FuncPullback (onePointCollapse (Set.inter_subset_right : U ∩ V ⊆ V)) k
            (AS_FuncPullback eOneUV k φ))) =
        AS_FuncPullback (onePointCollapseFull (U' ∩ V')) k φ := by
      ext t; simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; ext j; exact hfun (t j)
    simp only [hpf]; rfl

/-- Singleton tautness (surjectivity) at `∞`: every class `α ∈ H_c^k(X)` lifts to
`H̄^k(X⁺, W)` for some open neighborhood `W` of `∞` in `X⁺`. -/
lemma AS_compactCohom_exists_nbhd_lift
    {X : Type*} [TopologicalSpace X] (k : ℕ) (α : AS_CompactCohom X k) :
    ∃ (W : Set (OnePoint X)) (_ : IsOpen W) (hinf : OnePoint.infty ∈ W)
      (α_W : AS_RelCohom (OnePoint X) W k),
      AS_RelMap (id : OnePoint X → OnePoint X) continuous_id
        (by simpa using Set.singleton_subset_iff.mpr hinf) k α_W = α := by
  classical
  induction α using Submodule.Quotient.induction_on with | H α =>
  rcases α with ⟨⟨c, hc_inf⟩, hc⟩
  induction c using Submodule.Quotient.induction_on with | H φ =>
  have hφ_inf : φ (fun _ => OnePoint.infty) = 0 := by
    have hloc : IsLocallyZero ↥({OnePoint.infty} : Set (OnePoint X)) k
        (AS_FuncPullback (Subtype.val : ↥({OnePoint.infty} : Set (OnePoint X)) → OnePoint X) k φ) :=
      (Submodule.Quotient.mk_eq_zero _).mp hc_inf
    rcases hloc with ⟨𝒰, _, hcov, hzero⟩
    have hmem : (⟨OnePoint.infty, rfl⟩ : ↥({OnePoint.infty} : Set (OnePoint X))) ∈ ⋃₀ 𝒰 := by
      rw [hcov]; trivial
    rcases hmem with ⟨U, hU, hmemU⟩
    exact hzero U hU (fun _ => ⟨OnePoint.infty, rfl⟩) (fun _ => hmemU)
  have hdφ : IsLocallyZero (OnePoint X) (k + 1) (AS_Coboundary (OnePoint X) k φ) :=
    (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val (show (AS_RelComplex (OnePoint X) {OnePoint.infty}).d k _ = 0 from hc))
  rcases hdφ with ⟨𝒰, h𝒰_open, h𝒰_cov, h𝒰_zero⟩
  have hinf_mem : (OnePoint.infty : OnePoint X) ∈ ⋃₀ 𝒰 := by rw [h𝒰_cov]; trivial
  rcases hinf_mem with ⟨W, hW_mem, hinfW⟩
  have hW_open : IsOpen W := h𝒰_open W hW_mem
  cases k with
  | zero =>
    have hφW : Submodule.Quotient.mk φ ∈ AS_RelCochain (OnePoint X) W 0 := by
      change Submodule.Quotient.mk (AS_FuncPullback (Subtype.val : ↥W → OnePoint X) 0 φ) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨{Set.univ}, by simp, by simp, fun _ _ x _ => ?_⟩
      let pair : Fin 2 → OnePoint X := ![OnePoint.infty, (x 0).1]
      have hδ := h𝒰_zero W hW_mem pair (fun j => by fin_cases j; exact hinfW; exact (x 0).2)
      rw [AS_Coboundary_apply, Fin.sum_univ_two] at hδ
      have h0t : φ (pair ∘ (0 : Fin 2).succAbove) = φ (Subtype.val ∘ x) := by
        congr 1; funext j; fin_cases j; rfl
      have h1t : φ (pair ∘ (1 : Fin 2).succAbove) = 0 := by
        have : pair ∘ (1 : Fin 2).succAbove = fun _ => OnePoint.infty := by funext j; fin_cases j; rfl
        rw [this]; exact hφ_inf
      rw [h0t, h1t, add_zero] at hδ
      exact hδ
    have hcW : (AS_RelComplex (OnePoint X) W).d 0 ⟨Submodule.Quotient.mk φ, hφW⟩ = 0 := by
      apply Subtype.ext
      exact congrArg (Subtype.val : AS_RelCochain (OnePoint X) {OnePoint.infty} 1 → AS_Cochain (OnePoint X) 1)
        (show (AS_RelComplex (OnePoint X) {OnePoint.infty}).d 0 _ = 0 from hc)
    refine ⟨W, hW_open, hinfW, (AS_RelComplex (OnePoint X) W).mkClass 0 ⟨Submodule.Quotient.mk φ, hφW⟩ hcW, rfl⟩
  | succ n =>
    let η : AS_Func (OnePoint X) n := fun x =>
      if ∀ j, x j ∈ W then φ (Fin.cons OnePoint.infty x) else 0
    have hη_inf : Submodule.Quotient.mk η ∈ AS_RelCochain (OnePoint X) {OnePoint.infty} n := by
      change Submodule.Quotient.mk (AS_FuncPullback (Subtype.val : ↥({OnePoint.infty} : Set (OnePoint X)) → OnePoint X) n η) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨{Set.univ}, by simp, by simp, fun _ _ x _ => ?_⟩
      simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk, η, Function.comp_apply]
      have hall : ∀ j, (x j).1 ∈ W := fun j => by rw [(x j).2]; exact hinfW
      rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
      have hcons : Fin.cons OnePoint.infty (Subtype.val ∘ x) = fun _ => OnePoint.infty := by
        ext j; refine Fin.cases rfl (fun i => (x i).2) j
      rw [hcons]; exact hφ_inf
    let φ' : AS_Func (OnePoint X) (n + 1) := φ - AS_Coboundary (OnePoint X) n η
    have hφ'W : Submodule.Quotient.mk φ' ∈ AS_RelCochain (OnePoint X) W (n + 1) := by
      change Submodule.Quotient.mk (AS_FuncPullback (Subtype.val : ↥W → OnePoint X) (n + 1) φ') = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨{Set.univ}, by simp, by simp, fun _ _ x _ => ?_⟩
      let y : Fin (n + 3) → OnePoint X := Fin.cons OnePoint.infty (Subtype.val ∘ x)
      have hyW : ∀ j : Fin (n + 3), y j ∈ W := by
        intro j; refine Fin.cases hinfW (fun i => (x i).2) j
      have hδ := h𝒰_zero W hW_mem y hyW
      rw [AS_Coboundary_apply, Fin.sum_univ_succ] at hδ
      have h0t : y ∘ (0 : Fin (n + 3)).succAbove = Subtype.val ∘ x := by
        ext i; simp [y, Fin.succAbove_zero]
      have hst : ∀ i : Fin (n + 2),
          φ (y ∘ i.succ.succAbove) = η ((Subtype.val ∘ x) ∘ i.succAbove) := by
        intro i
        have hall : ∀ j, ((Subtype.val ∘ x) ∘ i.succAbove) j ∈ W := fun j => (x (i.succAbove j)).2
        simp only [η]
        rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
        congr 1; ext m
        refine Fin.cases ?_ ?_ m
        · simp [y, Fin.succAbove_ne_zero_zero]
        · intro j; simp [y, Fin.succ_succAbove_succ]
      rw [h0t] at hδ
      simp only [hst] at hδ
      change φ (Subtype.val ∘ x) - AS_Coboundary (OnePoint X) n η (Subtype.val ∘ x) = 0
      rw [sub_eq_add_neg, CharTwo.neg_eq]
      exact hδ
    have hc'W : (AS_RelComplex (OnePoint X) W).d (n + 1) ⟨Submodule.Quotient.mk φ', hφ'W⟩ = 0 := by
      apply Subtype.ext
      change AS_Cochain_d (OnePoint X) (n + 1) (Submodule.Quotient.mk φ - AS_Cochain_d (OnePoint X) n (Submodule.Quotient.mk η)) = 0
      rw [map_sub, AS_Cochain_d_comp, sub_zero]
      exact congrArg (Subtype.val : AS_RelCochain (OnePoint X) {OnePoint.infty} (n + 2) → AS_Cochain (OnePoint X) (n + 2))
        (show (AS_RelComplex (OnePoint X) {OnePoint.infty}).d (n + 1) _ = 0 from hc)
    refine ⟨W, hW_open, hinfW, (AS_RelComplex (OnePoint X) W).mkClass (n + 1) ⟨Submodule.Quotient.mk φ', hφ'W⟩ hc'W, ?_⟩
    change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk φ', _⟩, _⟩ : AS_CompactCohom X (n + 1)) =
      Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk φ, hc_inf⟩, hc⟩
    rw [Submodule.Quotient.eq]
    refine ⟨⟨Submodule.Quotient.mk η, hη_inf⟩, ?_⟩
    apply Subtype.ext
    change Submodule.Quotient.mk (AS_Coboundary (OnePoint X) n η) =
      Submodule.Quotient.mk (φ - AS_Coboundary (OnePoint X) n η) - Submodule.Quotient.mk φ
    rw [← Submodule.Quotient.mk_sub]
    congr 1; ext t; simp only [Pi.sub_apply]
    calc
      AS_Coboundary (OnePoint X) n η t = - AS_Coboundary (OnePoint X) n η t := (CharTwo.neg_eq _).symm
      _ = (φ t - AS_Coboundary (OnePoint X) n η t) - φ t := by abel

/-- Singleton tautness (injectivity) at `∞`: if a class on an open neighborhood `W` of `∞`
restricts to `0` in `H_c^k(X)`, then it already vanishes on a smaller open neighborhood `W' ⊆ W` of `∞`. -/
lemma AS_compactCohom_exists_nbhd_vanish
    {X : Type*} [TopologicalSpace X] {W : Set (OnePoint X)} (hW : IsOpen W)
    (hinfW : OnePoint.infty ∈ W) (k : ℕ) (α_W : AS_RelCohom (OnePoint X) W k)
    (h0 : AS_RelMap (A := {OnePoint.infty}) (B := W) (id : OnePoint X → OnePoint X) continuous_id
      (by simpa using Set.singleton_subset_iff.mpr hinfW) k α_W = 0) :
    ∃ (W' : Set (OnePoint X)) (_ : IsOpen W') (_ : OnePoint.infty ∈ W') (hW'W : W' ⊆ W),
      AS_RelMap (id : OnePoint X → OnePoint X) continuous_id (by simpa using hW'W) k α_W = 0 := by
  classical
  induction α_W using Submodule.Quotient.induction_on with | H α_W =>
  rcases α_W with ⟨⟨c, hcW⟩, hc⟩
  induction c using Submodule.Quotient.induction_on with | H φ =>
  cases k with
  | zero =>
    refine ⟨W, hW, hinfW, Set.Subset.rfl, ?_⟩
    have h0' := ((AS_RelComplex (OnePoint X) {OnePoint.infty}).mkClass_eq_zero_iff_zero _ _).mp h0
    have hφ0 : (Submodule.Quotient.mk φ : AS_Cochain (OnePoint X) 0) = 0 := congrArg Subtype.val h0'
    rw [AS_RelMap_id, LinearMap.id_apply, Submodule.Quotient.mk_eq_zero]
    simp only [CochainComplexZ2.coboundaries, Submodule.mem_bot]
    exact Subtype.ext (Subtype.ext hφ0)
  | succ n =>
    have h0' : (AS_RelComplex (OnePoint X) {OnePoint.infty}).mkClass (n + 1)
        ⟨Submodule.Quotient.mk φ, by
          change (AS_RestrictCochain (OnePoint X) {OnePoint.infty}).f (n + 1) (Submodule.Quotient.mk φ) = 0
          have hsub : ({OnePoint.infty} : Set (OnePoint X)) ⊆ W := Set.singleton_subset_iff.mpr hinfW
          have hrel := ((AS_RelCochainMap (A := {OnePoint.infty}) (B := W)
            (id : OnePoint X → OnePoint X) continuous_id (by simpa using hsub)).f (n + 1)
            ⟨Submodule.Quotient.mk φ, hcW⟩).2
          exact hrel⟩
        (by
          apply Subtype.ext
          exact congrArg (Subtype.val : AS_RelCochain (OnePoint X) W (n + 2) → AS_Cochain (OnePoint X) (n + 2))
            (show (AS_RelComplex (OnePoint X) W).d (n + 1) ⟨Submodule.Quotient.mk φ, hcW⟩ = 0 from hc)) = 0 := h0
    obtain ⟨⟨cψ, hcψ_inf⟩, hcψ⟩ :=
      ((AS_RelComplex (OnePoint X) {OnePoint.infty}).mkClass_eq_zero_iff_succ n _ _).mp h0'
    induction cψ using Submodule.Quotient.induction_on with | H ψ =>
    have hψ_inf : ψ (fun _ => OnePoint.infty) = 0 := by
      have hloc : IsLocallyZero ↥({OnePoint.infty} : Set (OnePoint X)) n
          (AS_FuncPullback (Subtype.val : ↥({OnePoint.infty} : Set (OnePoint X)) → OnePoint X) n ψ) :=
        (Submodule.Quotient.mk_eq_zero _).mp hcψ_inf
      rcases hloc with ⟨𝒰, _, hcov, hzero⟩
      have hmem : (⟨OnePoint.infty, rfl⟩ : ↥({OnePoint.infty} : Set (OnePoint X))) ∈ ⋃₀ 𝒰 := by
        rw [hcov]; trivial
      rcases hmem with ⟨U, hU, hmemU⟩
      exact hzero U hU (fun _ => ⟨OnePoint.infty, rfl⟩) (fun _ => hmemU)
    have hdiff : IsLocallyZero (OnePoint X) (n + 1) (AS_Coboundary (OnePoint X) n ψ - φ) := by
      have h1 : Submodule.Quotient.mk (AS_Coboundary (OnePoint X) n ψ) = Submodule.Quotient.mk φ :=
        congrArg Subtype.val hcψ
      exact (Submodule.Quotient.eq _).mp h1
    have hφW : IsLocallyZero ↥W (n + 1) (AS_FuncPullback (Subtype.val : ↥W → OnePoint X) (n + 1) φ) :=
      (Submodule.Quotient.mk_eq_zero _).mp hcW
    rcases hdiff with ⟨𝒰₁, h𝒰₁_open, h𝒰₁_cov, h𝒰₁_zero⟩
    rcases hφW with ⟨𝒰₂, h𝒰₂_open, h𝒰₂_cov, h𝒰₂_zero⟩
    have hinf1 : (OnePoint.infty : OnePoint X) ∈ ⋃₀ 𝒰₁ := by rw [h𝒰₁_cov]; trivial
    have hinf2 : (⟨OnePoint.infty, hinfW⟩ : ↥W) ∈ ⋃₀ 𝒰₂ := by rw [h𝒰₂_cov]; trivial
    rcases hinf1 with ⟨U₁, hU₁, hinfU₁⟩
    rcases hinf2 with ⟨U₂, hU₂, hinfU₂⟩
    obtain ⟨U₂X, hU₂X_open, hU₂X_eq⟩ := isOpen_induced_iff.mp (h𝒰₂_open U₂ hU₂)
    let W' : Set (OnePoint X) := U₁ ∩ U₂X ∩ W
    have hW'_open : IsOpen W' := ((h𝒰₁_open U₁ hU₁).inter hU₂X_open).inter hW
    have hinfW' : OnePoint.infty ∈ W' := by
      refine ⟨⟨hinfU₁, ?_⟩, hinfW⟩
      have : (⟨OnePoint.infty, hinfW⟩ : ↥W) ∈ (Subtype.val : ↥W → OnePoint X) ⁻¹' U₂X := by
        rw [hU₂X_eq]; exact hinfU₂
      exact this
    have hW'W : W' ⊆ W := Set.inter_subset_right
    have hdψW' : ∀ x : Fin (n + 2) → OnePoint X, (∀ j, x j ∈ W') → AS_Coboundary (OnePoint X) n ψ x = 0 := by
      intro x hx
      have h1 := h𝒰₁_zero U₁ hU₁ x (fun j => (hx j).1.1)
      let xW : Fin (n + 2) → ↥W := fun j => ⟨x j, (hx j).2⟩
      have hxU₂ : ∀ j, xW j ∈ U₂ := fun j => by rw [← hU₂X_eq]; exact (hx j).1.2
      have h2 : φ x = 0 := h𝒰₂_zero U₂ hU₂ xW hxU₂
      simp only [Pi.sub_apply, h2, sub_zero] at h1
      exact h1
    cases n with
    | zero =>
      have hψW' : Submodule.Quotient.mk ψ ∈ AS_RelCochain (OnePoint X) W' 0 := by
        change Submodule.Quotient.mk (AS_FuncPullback (Subtype.val : ↥W' → OnePoint X) 0 ψ) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨{Set.univ}, by simp, by simp, fun _ _ x _ => ?_⟩
        let pair : Fin 2 → OnePoint X := ![OnePoint.infty, (x 0).1]
        have hδ := hdψW' pair (fun j => by fin_cases j; exact hinfW'; exact (x 0).2)
        rw [AS_Coboundary_apply, Fin.sum_univ_two] at hδ
        have h0t : ψ (pair ∘ (0 : Fin 2).succAbove) = ψ (Subtype.val ∘ x) := by
          congr 1; funext j; fin_cases j; rfl
        have h1t : ψ (pair ∘ (1 : Fin 2).succAbove) = 0 := by
          have : pair ∘ (1 : Fin 2).succAbove = fun _ => OnePoint.infty := by funext j; fin_cases j; rfl
          rw [this]; exact hψ_inf
        rw [h0t, h1t, add_zero] at hδ
        exact hδ
      refine ⟨W', hW'_open, hinfW', hW'W, ?_⟩
      change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk φ, _⟩, _⟩ : AS_RelCohom (OnePoint X) W' 1) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨⟨Submodule.Quotient.mk ψ, hψW'⟩, ?_⟩
      apply Subtype.ext
      exact congrArg (Subtype.val : AS_RelCochain (OnePoint X) {OnePoint.infty} _ → AS_Cochain (OnePoint X) _) hcψ
    | succ m =>
      let θ : AS_Func (OnePoint X) m := fun x =>
        if ∀ j, x j ∈ W' then ψ (Fin.cons OnePoint.infty x) else 0
      let ψ' : AS_Func (OnePoint X) (m + 1) := ψ - AS_Coboundary (OnePoint X) m θ
      have hψ'W' : Submodule.Quotient.mk ψ' ∈ AS_RelCochain (OnePoint X) W' (m + 1) := by
        change Submodule.Quotient.mk (AS_FuncPullback (Subtype.val : ↥W' → OnePoint X) (m + 1) ψ') = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨{Set.univ}, by simp, by simp, fun _ _ x _ => ?_⟩
        let y : Fin (m + 3) → OnePoint X := Fin.cons OnePoint.infty (Subtype.val ∘ x)
        have hyW' : ∀ j : Fin (m + 3), y j ∈ W' := by
          intro j; refine Fin.cases hinfW' (fun i => (x i).2) j
        have hδ := hdψW' y hyW'
        rw [AS_Coboundary_apply, Fin.sum_univ_succ] at hδ
        have h0t : y ∘ (0 : Fin (m + 3)).succAbove = Subtype.val ∘ x := by
          ext i; simp [y, Fin.succAbove_zero]
        have hst : ∀ i : Fin (m + 2),
            ψ (y ∘ i.succ.succAbove) = θ ((Subtype.val ∘ x) ∘ i.succAbove) := by
          intro i
          have hall : ∀ j, ((Subtype.val ∘ x) ∘ i.succAbove) j ∈ W' := fun j => (x (i.succAbove j)).2
          simp only [θ]
          rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
          congr 1; ext j
          refine Fin.cases ?_ ?_ j
          · simp [y, Fin.succAbove_ne_zero_zero]
          · intro l; simp [y, Fin.succ_succAbove_succ]
        rw [h0t] at hδ
        simp only [hst] at hδ
        change ψ (Subtype.val ∘ x) - AS_Coboundary (OnePoint X) m θ (Subtype.val ∘ x) = 0
        rw [sub_eq_add_neg, CharTwo.neg_eq]
        exact hδ
      refine ⟨W', hW'_open, hinfW', hW'W, ?_⟩
      change (Submodule.Quotient.mk ⟨⟨Submodule.Quotient.mk φ, _⟩, _⟩ : AS_RelCohom (OnePoint X) W' (m + 2)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨⟨Submodule.Quotient.mk ψ', hψ'W'⟩, ?_⟩
      apply Subtype.ext
      change AS_Cochain_d (OnePoint X) (m + 1) (Submodule.Quotient.mk ψ - AS_Cochain_d (OnePoint X) m (Submodule.Quotient.mk θ)) =
        Submodule.Quotient.mk φ
      rw [map_sub, AS_Cochain_d_comp, sub_zero]
      exact congrArg (Subtype.val : AS_RelCochain (OnePoint X) {OnePoint.infty} _ → AS_Cochain (OnePoint X) _) hcψ

end CompactlySupportedCohomology


end ScottishBook166
