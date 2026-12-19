import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Order.Zorn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Regular

/-!
# Rubin's Reconstruction Theorem

This file gives a self-contained formalization of **Rubin's Reconstruction Theorem**
following Belk–Elliott–Matucci (2025), *A short proof of Rubin's theorem*,
Israel J. Math. 267, Theorem 1.1.

## Main Definitions
* `ScottishBook166.IsLocallyDense`: locally dense (Rubin) subgroup `G ≤ Homeo(X)`.
* `ScottishBook166.rsupp`: regular support `interior (closure {x | g x ≠ x})`.
* `ScottishBook166.AlgDisjoint`: purely algebraic disjointness relation in a group `G`.
* `ScottishBook166.algRigidStab`: purely algebraic reconstruction of `G_{rsupp f}`.

## Main Results
* `ScottishBook166.algRigidStab_eq_rigidStab`: BEM Proposition 2.1 (`algRigidStab f = G_{rsupp f}`).
* `ScottishBook166.rubin_reconstruction`: Rubin's Reconstruction Theorem.
-/

namespace ScottishBook166

open Set Topology

/-! ### Section 1: Core Definitions -/

/-- A subgroup `G ≤ Homeo(X)` is *locally dense* if for every open set `U` and every `p ∈ U`,
the closure of the orbit of `p` under the rigid stabilizer `G_U` contains `p` in its interior. -/
def IsLocallyDense {X : Type*} [TopologicalSpace X] (G : Subgroup (X ≃ₜ X)) : Prop :=
  ∀ (U : Set X), IsOpen U → ∀ p ∈ U,
    p ∈ interior (closure {y : X | ∃ g ∈ G, (∀ x ∉ U, g x = x) ∧ g p = y})

/-- A set `U` is *regular open* if `interior (closure U) = U`. -/
def IsRegularOpen {X : Type*} [TopologicalSpace X] (U : Set X) : Prop :=
  interior (closure U) = U

/-- The open support of a homeomorphism `g : X ≃ₜ X`. -/
def supp {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X) : Set X :=
  {x : X | g x ≠ x}

/-- The regular support of a homeomorphism `g : X ≃ₜ X`. -/
def rsupp {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X) : Set X :=
  interior (closure (supp g))

/-- The rigid stabilizer `G_U` of a set `U ⊆ X` inside `G : Subgroup (X ≃ₜ X)`. -/
def rigidStab {X : Type*} [TopologicalSpace X] (G : Subgroup (X ≃ₜ X)) (U : Set X) :
    Subgroup G where
  carrier := {g : G | ∀ x ∉ U, (g : X ≃ₜ X) x = x}
  mul_mem' {a b} ha hb x hx := by
    change (a : X ≃ₜ X) ((b : X ≃ₜ X) x) = x
    rw [hb x hx, ha x hx]
  one_mem' x _ := rfl
  inv_mem' {a} ha x hx := by
    change (a : X ≃ₜ X).symm x = x
    have h := ha x hx
    exact (a : X ≃ₜ X).symm_apply_eq.mpr h.symm

/-- Purely algebraic disjointness relation in a group `G` (Belk–Elliott–Matucci 2025, Sec. 2):
`g` is algebraically disjoint from `f` if for every `h` not commuting with `f`, there exist
`f₁, f₂ ∈ C_G(g)` such that `[f₁, [f₂, h]] ∈ C_G(g) \ {1}`. -/
def AlgDisjoint {G : Type*} [Group G] (g f : G) : Prop :=
  ∀ h : G, f * h ≠ h * f →
    ∃ f₁ f₂ : G, f₁ * g = g * f₁ ∧ f₂ * g = g * f₂ ∧
      let k := f₁ * (f₂ * h * f₂⁻¹ * h⁻¹) * f₁⁻¹ * (f₂ * h * f₂⁻¹ * h⁻¹)⁻¹
      k * g = g * k ∧ k ≠ 1

/-- The purely algebraic subgroup reconstructing the rigid stabilizer `G_{rsupp f}`. -/
def algRigidStab {G : Type*} [Group G] (f : G) : Subgroup G :=
  Subgroup.centralizer {x : G | ∃ g : G, AlgDisjoint g f ∧ x = g ^ 12}

/-! ### Section 2: Basic Properties of Regular Open Sets, Supports, and Homeomorphisms -/

section BasicTopology

variable {X : Type*} [TopologicalSpace X]

lemma isRegularOpen_interior_closure (S : Set X) :
    IsRegularOpen (interior (closure S)) := by
  apply Subset.antisymm
  · exact interior_mono (closure_minimal interior_subset isClosed_closure)
  · exact interior_maximal subset_closure isOpen_interior

lemma IsRegularOpen.isOpen {U : Set X} (hU : IsRegularOpen U) : IsOpen U := by
  rw [← hU]
  exact isOpen_interior

lemma IsRegularOpen.inter {U V : Set X} (hU : IsRegularOpen U) (hV : IsRegularOpen V) :
    IsRegularOpen (U ∩ V) := by
  apply Subset.antisymm
  · intro x hx
    exact ⟨hU ▸ interior_mono (closure_mono inter_subset_left) hx,
           hV ▸ interior_mono (closure_mono inter_subset_right) hx⟩
  · exact interior_maximal subset_closure (hU.isOpen.inter hV.isOpen)

lemma isRegularOpen_rsupp (g : X ≃ₜ X) : IsRegularOpen (rsupp g) :=
  isRegularOpen_interior_closure (supp g)

lemma isOpen_rsupp (g : X ≃ₜ X) : IsOpen (rsupp g) :=
  (isRegularOpen_rsupp g).isOpen

lemma isOpen_supp [T2Space X] (g : X ≃ₜ X) : IsOpen (supp g) := by
  have h : (supp g)ᶜ = {x : X | g x = x} := by ext x; simp [supp]
  rw [← isClosed_compl_iff, h]
  exact isClosed_eq g.continuous continuous_id

lemma supp_subset_rsupp [T2Space X] (g : X ≃ₜ X) : supp g ⊆ rsupp g :=
  interior_maximal subset_closure (isOpen_supp g)

lemma rsupp_eq_empty_iff [T2Space X] (g : X ≃ₜ X) : rsupp g = ∅ ↔ g = 1 := by
  constructor
  · intro h
    ext x
    by_contra hx
    have hx' : x ∈ rsupp g := supp_subset_rsupp g hx
    rw [h] at hx'
    exact hx'
  · rintro rfl
    have hs : supp (1 : X ≃ₜ X) = ∅ := by ext x; simp [supp]
    simp [rsupp, hs]

lemma supp_mapsTo (g : X ≃ₜ X) {x : X} (hx : x ∈ supp g) : g x ∈ supp g := by
  intro h
  exact hx (g.injective h)

lemma supp_inv (g : X ≃ₜ X) : supp (g⁻¹) = supp g := by
  ext x
  simp only [supp, mem_ofPred_eq, ne_eq]
  change g.symm x ≠ x ↔ g x ≠ x
  constructor
  · intro h hx
    exact h (g.symm_apply_eq.mpr hx.symm)
  · intro h hx
    exact h ((g.symm_apply_eq.mp hx).symm)

lemma supp_conj (g f : X ≃ₜ X) : supp (g * f * g⁻¹) = g '' supp f := by
  ext y
  simp only [supp, mem_ofPred_eq, mem_image, ne_eq]
  constructor
  · intro hy
    refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
    intro hf
    apply hy
    change g (f (g.symm y)) = y
    rw [hf, g.apply_symm_apply]
  · rintro ⟨x, hx, rfl⟩ h
    apply hx
    change g (f (g.symm (g x))) = g x at h
    rw [g.symm_apply_apply] at h
    exact g.injective h

lemma rsupp_conj (g f : X ≃ₜ X) : rsupp (g * f * g⁻¹) = g '' rsupp f := by
  unfold rsupp
  rw [supp_conj, ← g.image_closure, ← g.image_interior]

lemma commute_of_disjoint_supp {f g : X ≃ₜ X} (hd : Disjoint (supp f) (supp g)) :
    f * g = g * f := by
  ext x
  change f (g x) = g (f x)
  by_cases hfx : x ∈ supp f
  · have hgx : g x = x := by
      by_contra h
      exact hd.le_bot ⟨hfx, h⟩
    have hgfx : g (f x) = f x := by
      by_contra h
      exact hd.le_bot ⟨supp_mapsTo f hfx, h⟩
    rw [hgx, hgfx]
  · simp only [supp, mem_ofPred_eq, not_not] at hfx
    by_cases hgx : x ∈ supp g
    · have hfgx : f (g x) = g x := by
        by_contra h
        exact hd.le_bot ⟨h, supp_mapsTo g hgx⟩
      rw [hfx, hfgx]
    · simp only [supp, mem_ofPred_eq, not_not] at hgx
      rw [hgx, hfx, hgx]

lemma mem_rigidStab_iff {G : Subgroup (X ≃ₜ X)} {U : Set X} {g : G} :
    g ∈ rigidStab G U ↔ ∀ x ∉ U, (g : X ≃ₜ X) x = x :=
  Iff.rfl

lemma supp_subset_of_mem_rigidStab {G : Subgroup (X ≃ₜ X)} {U : Set X} {g : G}
    (hg : g ∈ rigidStab G U) : supp (g : X ≃ₜ X) ⊆ U := by
  intro x hx
  by_contra hxU
  exact hx (hg x hxU)

lemma rsupp_subset_of_mem_rigidStab {G : Subgroup (X ≃ₜ X)} {U : Set X}
    (hU : IsRegularOpen U) {g : G} (hg : g ∈ rigidStab G U) :
    rsupp (g : X ≃ₜ X) ⊆ U := by
  rw [← hU]
  exact interior_mono (closure_mono (supp_subset_of_mem_rigidStab hg))

lemma mem_rigidStab_of_supp_subset {G : Subgroup (X ≃ₜ X)} {U : Set X} {g : G}
    (h : supp (g : X ≃ₜ X) ⊆ U) : g ∈ rigidStab G U := by
  intro x hx
  by_contra hne
  exact hx (h hne)

lemma rigidStab_mono {G : Subgroup (X ≃ₜ X)} {U V : Set X} (h : U ⊆ V) :
    rigidStab G U ≤ rigidStab G V :=
  fun _ hg x hxV => hg x (fun hxU => hxV (h hxU))

lemma rigidStab_inter {G : Subgroup (X ≃ₜ X)} (U V : Set X) :
    rigidStab G (U ∩ V) = rigidStab G U ⊓ rigidStab G V := by
  ext g
  simp only [Subgroup.mem_inf, mem_rigidStab_iff, mem_inter_iff, not_and_or]
  constructor
  · intro h
    exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨h1, h2⟩ x (hx | hx)
    · exact h1 x hx
    · exact h2 x hx

lemma rigidStab_apply_mem_iff {G : Subgroup (X ≃ₜ X)} {U : Set X} {g : G}
    (hg : g ∈ rigidStab G U) (x : X) : (g : X ≃ₜ X) x ∈ U ↔ x ∈ U := by
  constructor
  · intro hgx
    by_contra hx
    rw [hg x hx] at hgx
    exact hx hgx
  · intro hx
    by_contra hgx
    have h1 := hg ((g : X ≃ₜ X) x) hgx
    have h2 : (g : X ≃ₜ X) x = x := (g : X ≃ₜ X).injective h1
    exact hgx (h2.symm ▸ hx)

lemma rigidStab_image_iff {G : Subgroup (X ≃ₜ X)} (k : G) (A : Set X) (a : G) :
    a ∈ rigidStab G ((k : X ≃ₜ X) '' A) ↔ k⁻¹ * a * k ∈ rigidStab G A := by
  simp only [mem_rigidStab_iff]
  constructor
  · intro ha z hz
    have hkz : (k : X ≃ₜ X) z ∉ (k : X ≃ₜ X) '' A := fun ⟨w, hw, heq⟩ =>
      hz ((k : X ≃ₜ X).injective heq ▸ hw)
    have h1 := ha ((k : X ≃ₜ X) z) hkz
    change (k : X ≃ₜ X).symm ((a : X ≃ₜ X) ((k : X ≃ₜ X) z)) = z
    rw [h1, (k : X ≃ₜ X).symm_apply_apply]
  · intro ha z hz
    have hkz : (k : X ≃ₜ X).symm z ∉ A := fun hmem =>
      hz ⟨(k : X ≃ₜ X).symm z, hmem, (k : X ≃ₜ X).apply_symm_apply z⟩
    have h1 := ha ((k : X ≃ₜ X).symm z) hkz
    change (k : X ≃ₜ X).symm ((a : X ≃ₜ X) ((k : X ≃ₜ X) ((k : X ≃ₜ X).symm z))) =
      (k : X ≃ₜ X).symm z at h1
    rw [(k : X ≃ₜ X).apply_symm_apply] at h1
    exact (k : X ≃ₜ X).symm.injective h1

lemma supp_commutator_subset (a b : X ≃ₜ X) :
    supp (a * b * a⁻¹ * b⁻¹) ⊆ supp b ∪ a '' supp b := by
  intro x hx
  by_contra hnot
  simp only [mem_union, mem_image, not_or, not_exists, not_and] at hnot
  obtain ⟨hxb, hxab⟩ := hnot
  have hbx : b⁻¹ x = x := by
    have : x ∉ supp (b⁻¹) := by rwa [supp_inv]
    simpa [supp] using this
  have hab : b (a⁻¹ x) = a⁻¹ x := by
    by_contra hne
    exact hxab (a⁻¹ x) hne (a.apply_symm_apply x)
  apply hx
  change a (b (a.symm (b.symm x))) = x
  have hbx' : b.symm x = x := hbx
  rw [hbx']
  have hab' : b (a.symm x) = a.symm x := hab
  rw [hab', a.apply_symm_apply]

lemma disjoint_open_of_ne [T2Space X] (f : X ≃ₜ X) {p : X} (hp : f p ≠ p) :
    ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ Disjoint (f '' V) V := by
  obtain ⟨A, B, hAo, hBo, hpA, hfpB, hAB⟩ := t2_separation hp.symm
  refine ⟨A ∩ f ⁻¹' B, hAo.inter (hBo.preimage f.continuous), ⟨hpA, hfpB⟩, ?_⟩
  rw [disjoint_left]
  rintro y ⟨x, ⟨_, hfxB⟩, rfl⟩ ⟨hfxA, _⟩
  exact hAB.le_bot ⟨hfxA, hfxB⟩

lemma disjoint_finset_open [T2Space X] (g : X ≃ₜ X) {p : X} {m : ℕ}
    (hinj : Set.InjOn (fun i : ℕ => (g ^ i) p) (Finset.range m)) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧
      ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, i ≠ j →
        Disjoint ((g ^ i) '' W) ((g ^ j) '' W) := by
  have hpair : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, i ≠ j →
      ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ Disjoint ((g ^ i) '' U) ((g ^ j) '' U) := by
    intro i hi j hj hij
    have hne : (g ^ i) p ≠ (g ^ j) p := fun heq => hij (hinj hi hj heq)
    obtain ⟨A, B, hAo, hBo, hA, hB, hAB⟩ := t2_separation hne
    refine ⟨(g ^ i) ⁻¹' A ∩ (g ^ j) ⁻¹' B,
      (hAo.preimage (g ^ i).continuous).inter (hBo.preimage (g ^ j).continuous),
      ⟨hA, hB⟩, ?_⟩
    rw [disjoint_left]
    rintro y ⟨x₁, ⟨hx₁, _⟩, rfl⟩ ⟨x₂, ⟨_, hx₂⟩, heq⟩
    exact hAB.le_bot ⟨hx₁, heq ▸ hx₂⟩
  choose U hUo hpU hUdisj using hpair
  let S : Finset (ℕ × ℕ) := (Finset.range m ×ˢ Finset.range m).filter (fun q => q.1 ≠ q.2)
  refine ⟨⋂ q ∈ S, if h : q.1 ∈ Finset.range m ∧ q.2 ∈ Finset.range m ∧ q.1 ≠ q.2
      then U q.1 h.1 q.2 h.2.1 h.2.2 else Set.univ, ?_, ?_, ?_⟩
  · refine isOpen_biInter_finset fun q _ => ?_
    split_ifs with h
    · exact hUo q.1 h.1 q.2 h.2.1 h.2.2
    · exact isOpen_univ
  · simp only [mem_iInter]
    intro q _
    split_ifs with h
    · exact hpU q.1 h.1 q.2 h.2.1 h.2.2
    · trivial
  · intro i hi j hj hij
    have hmem : (i, j) ∈ S := by
      simp [S, hi, hj, hij]
    have hsub : (⋂ q ∈ S, if h : q.1 ∈ Finset.range m ∧ q.2 ∈ Finset.range m ∧ q.1 ≠ q.2
        then U q.1 h.1 q.2 h.2.1 h.2.2 else Set.univ) ⊆ U i hi j hj hij := by
      intro x hx
      have hx' := (mem_iInter₂.mp hx) (i, j) hmem
      simpa [hi, hj, hij] using hx'
    exact (hUdisj i hi j hj hij).mono (image_mono hsub) (image_mono hsub)

end BasicTopology

/-! ### Section 3: Locally Moving and Unbounded Orbits -/

section LocallyMoving

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Local density + no isolated points + T2 implies that for every open `U` and `p ∈ U`,
there exists `g ∈ G_U` moving `p`. -/
lemma exists_move_point_in_rigidStab {G : Subgroup (X ≃ₜ X)} (hG : IsLocallyDense G)
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {U : Set X} (hU : IsOpen U) {p : X} (hp : p ∈ U) :
    ∃ g : G, g ∈ rigidStab G U ∧ (g : X ≃ₜ X) p ≠ p := by
  let O := {y : X | ∃ g ∈ G, (∀ x ∉ U, g x = x) ∧ g p = y}
  have hpW : p ∈ interior (closure O) := hG U hU p hp
  have hne_sing : interior (closure O) ≠ {p} := fun heq => hX p (heq ▸ isOpen_interior)
  have hsub : ¬ interior (closure O) ⊆ {p} := fun hsub =>
    hne_sing (Subset.antisymm hsub (singleton_subset_iff.mpr hpW))
  rw [not_subset] at hsub
  obtain ⟨q, hqW, hqp⟩ := hsub
  have hqcl : q ∈ closure O := interior_subset hqW
  have hopen : IsOpen (interior (closure O) ∩ ({p} : Set X)ᶜ) :=
    isOpen_interior.inter isClosed_singleton.isOpen_compl
  have hqmem : q ∈ interior (closure O) ∩ ({p} : Set X)ᶜ := ⟨hqW, hqp⟩
  obtain ⟨y, ⟨_, hyp⟩, g, hgG, hgsupp, rfl⟩ := mem_closure_iff.mp hqcl _ hopen hqmem
  exact ⟨⟨g, hgG⟩, hgsupp, hyp⟩

/-- Every nonempty open set has a nontrivial element in its rigid stabilizer. -/
lemma exists_ne_one_in_rigidStab {G : Subgroup (X ≃ₜ X)} (hG : IsLocallyDense G)
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ g : G, g ∈ rigidStab G U ∧ g ≠ 1 := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨g, hgU, hgp⟩ := exists_move_point_in_rigidStab hG hX hU hp
  refine ⟨g, hgU, fun h1 => hgp ?_⟩
  simp [h1]

/-- For every nonempty open set `V` and every `n : ℕ`, there exist `g ∈ G_V` and `p ∈ V`
whose first `n` orbit points `p, g(p), ..., g^{n-1}(p)` are pairwise distinct. -/
lemma exists_orbit_injOn {G : Subgroup (X ≃ₜ X)} (hG : IsLocallyDense G)
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {V : Set X} (hV : IsOpen V) (hne : V.Nonempty) (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : G, g ∈ rigidStab G V ∧ ∃ p ∈ V,
      Set.InjOn (fun i : ℕ => ((g : X ≃ₜ X) ^ i) p) (Finset.range n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨p, hp⟩ := hne
    refine ⟨1, Subgroup.one_mem _, p, hp, ?_⟩
    intro i hi j hj _
    simp only [Finset.coe_range, mem_Iio, Nat.lt_one_iff] at hi hj
    rw [hi, hj]
  | succ m hm ih =>
    obtain ⟨g, hgV, p, hpV, hinj⟩ := ih
    by_contra hnot
    obtain ⟨W₀, hW₀o, hpW₀, hW₀disj⟩ := disjoint_finset_open (g : X ≃ₜ X) hinj
    let W := W₀ ∩ V
    have hWo : IsOpen W := hW₀o.inter hV
    have hpW : p ∈ W := ⟨hpW₀, hpV⟩
    have hWdisj : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, i ≠ j →
        Disjoint (((g : X ≃ₜ X) ^ i) '' W) (((g : X ≃ₜ X) ^ j) '' W) :=
      fun i hi j hj hij => (hW₀disj i hi j hj hij).mono
        (image_mono inter_subset_left) (image_mono inter_subset_left)
    obtain ⟨h, hhW, hqne⟩ := exists_move_point_in_rigidStab hG hX hWo hpW
    have hpinj : Set.InjOn (fun i : ℕ => ((g : X ≃ₜ X) ^ i) p) (Finset.range m) := hinj
    have hgm : ((g : X ≃ₜ X) ^ m) p = p := by
      have hnot_inj : ¬ Set.InjOn (fun i : ℕ => ((g : X ≃ₜ X) ^ i) p) (Finset.range (m + 1)) :=
        fun h => hnot ⟨g, hgV, p, hpV, h⟩
      have hex : ∃ j < m, ((g : X ≃ₜ X) ^ m) p = ((g : X ≃ₜ X) ^ j) p := by
        by_contra hall
        push Not at hall
        apply hnot_inj
        intro i hi j hj heq
        simp only [Finset.coe_range, mem_Iio] at hi hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi' | rfl
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
          · exact hpinj (by simpa using hi') (by simpa using hj') heq
          · exact absurd heq.symm (hall i hi')
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
          · exact absurd heq (hall j hj')
          · rfl
      obtain ⟨j, hjm, heq⟩ := hex
      by_cases hj0 : j = 0
      · simpa [hj0] using heq
      · exfalso
        have hmj : m - j < m := Nat.sub_lt (by omega) (Nat.pos_of_ne_zero hj0)
        have hmj0 : m - j ≠ 0 := by omega
        have heq' : ((g : X ≃ₜ X) ^ j) (((g : X ≃ₜ X) ^ (m - j)) p) = ((g : X ≃ₜ X) ^ j) p := by
          rw [← Homeomorph.mul_apply, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hjm)]
          exact heq
        have hfix : ((g : X ≃ₜ X) ^ (m - j)) p = p := ((g : X ≃ₜ X) ^ j).injective heq'
        exact hmj0 (hpinj (by simpa using hmj) (by simp; omega) (by simpa using hfix))
    have hhV : h ∈ rigidStab G V := rigidStab_mono inter_subset_right hhW
    let k : G := h * g
    have hkV : k ∈ rigidStab G V := Subgroup.mul_mem _ hhV hgV
    have hki : ∀ i < m, ((k : X ≃ₜ X) ^ i) p = ((g : X ≃ₜ X) ^ i) p := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ r ihr =>
        intro hrm
        have hr : r < m := Nat.lt_of_succ_lt hrm
        rw [pow_succ', Homeomorph.mul_apply, ihr hr]
        change (h : X ≃ₜ X) ((g : X ≃ₜ X) (((g : X ≃ₜ X) ^ r) p)) = ((g : X ≃ₜ X) ^ (r + 1)) p
        have hstep : (g : X ≃ₜ X) (((g : X ≃ₜ X) ^ r) p) = ((g : X ≃ₜ X) ^ (r + 1)) p := by
          rw [pow_succ', Homeomorph.mul_apply]
        rw [hstep]
        have hnotW : ((g : X ≃ₜ X) ^ (r + 1)) p ∉ W := by
          intro hmem
          have hdisj := hWdisj 0 (by simp; omega) (r + 1) (by simp; exact hrm) (by omega)
          exact hdisj.le_bot ⟨⟨((g : X ≃ₜ X) ^ (r + 1)) p, hmem, by simp⟩, ⟨p, hpW, rfl⟩⟩
        exact hhW _ hnotW
    have hkm : ((k : X ≃ₜ X) ^ m) p = (h : X ≃ₜ X) p := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [pow_succ', Homeomorph.mul_apply, hki r (Nat.lt_succ_self r)]
      change (h : X ≃ₜ X) ((g : X ≃ₜ X) (((g : X ≃ₜ X) ^ r) p)) = (h : X ≃ₜ X) p
      have hstep : (g : X ≃ₜ X) (((g : X ≃ₜ X) ^ r) p) = ((g : X ≃ₜ X) ^ (r + 1)) p := by
        rw [pow_succ', Homeomorph.mul_apply]
      rw [hstep, hgm]
    apply hnot
    refine ⟨k, hkV, p, hpV, ?_⟩
    intro i hi j hj heq
    dsimp only at heq
    simp only [Finset.coe_range, mem_Iio] at hi hj
    have hhpW : (h : X ≃ₜ X) p ∈ W := (rigidStab_apply_mem_iff hhW p).mpr hpW
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi' | rfl
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
      · rw [hki i hi', hki j hj'] at heq
        exact hpinj (by simpa using hi') (by simpa using hj') heq
      · exfalso
        rw [hki i hi', hkm] at heq
        by_cases hi0 : i = 0
        · subst hi0
          exact hqne heq.symm
        · have hdisj := hWdisj 0 (by simp; omega) i (by simpa using hi') (Ne.symm hi0)
          exact hdisj.le_bot ⟨⟨(h : X ≃ₜ X) p, hhpW, by simp⟩, ⟨p, hpW, heq⟩⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
      · exfalso
        rw [hkm, hki j hj'] at heq
        by_cases hj0 : j = 0
        · subst hj0
          exact hqne heq
        · have hdisj := hWdisj 0 (by simp; omega) j (by simpa using hj') (Ne.symm hj0)
          exact hdisj.le_bot ⟨⟨(h : X ≃ₜ X) p, hhpW, by simp⟩, ⟨p, hpW, heq.symm⟩⟩
      · rfl

/-- Every nonempty open set `V` has an element `g ∈ G_V` with `g ^ 12 ≠ 1`. -/
lemma exists_pow12_ne_one {G : Subgroup (X ≃ₜ X)} (hG : IsLocallyDense G)
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {V : Set X} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ g : G, g ∈ rigidStab G V ∧ g ^ 12 ≠ 1 := by
  obtain ⟨g, hgV, p, hpV, hinj⟩ := exists_orbit_injOn hG hX hV hne 13 (by omega)
  refine ⟨g, hgV, fun h12 => ?_⟩
  have h12' : ((g : X ≃ₜ X) ^ 12) p = ((g : X ≃ₜ X) ^ 0) p := by
    have : (g ^ 12 : G) = (1 : G) := h12
    have hcoe : ((g : X ≃ₜ X) ^ 12) = 1 := by
      simpa using congrArg Subtype.val this
    simp [hcoe]
  have := hinj (by simp : 12 ∈ (Finset.range 13 : Set ℕ))
    (by simp : 0 ∈ (Finset.range 13 : Set ℕ)) h12'
  omega

end LocallyMoving

/-! ### Section 4: Algebraic Disjointness and BEM Proposition 2.1 -/

section AlgebraicDisjointness

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- If `supp g` and `supp f` are disjoint, then `AlgDisjoint g f` holds. -/
lemma algDisjoint_of_disjoint_supp {G : Subgroup (X ≃ₜ X)} (hG : IsLocallyDense G)
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {g f : G} (hd : Disjoint (supp (g : X ≃ₜ X)) (supp (f : X ≃ₜ X))) :
    AlgDisjoint g f := by
  intro h hfh
  have hexp : ∃ p ∈ supp (f : X ≃ₜ X), (h : X ≃ₜ X) p ≠ p := by
    by_contra hall
    push Not at hall
    apply hfh
    apply Subtype.ext
    ext x
    change (f : X ≃ₜ X) ((h : X ≃ₜ X) x) = (h : X ≃ₜ X) ((f : X ≃ₜ X) x)
    by_cases hfx : x ∈ supp (f : X ≃ₜ X)
    · rw [hall x hfx, hall _ (supp_mapsTo (f : X ≃ₜ X) hfx)]
    · have hfx' : (f : X ≃ₜ X) x = x := by simpa [supp] using hfx
      have hnot : (h : X ≃ₜ X) x ∉ supp (f : X ≃ₜ X) := by
        intro hmem
        have hfix := hall ((h : X ≃ₜ X) x) hmem
        have hxeq : (h : X ≃ₜ X) x = x := (h : X ≃ₜ X).injective hfix
        exact hfx (hxeq ▸ hmem)
      have hfhx : (f : X ≃ₜ X) ((h : X ≃ₜ X) x) = (h : X ≃ₜ X) x := by
        simpa [supp] using hnot
      rw [hfx', hfhx]
  obtain ⟨p, hpf, hhp⟩ := hexp
  obtain ⟨V₀, hV₀o, hpV₀, hV₀disj⟩ := disjoint_open_of_ne (h : X ≃ₜ X) hhp
  let V := V₀ ∩ supp (f : X ≃ₜ X)
  have hVo : IsOpen V := hV₀o.inter (isOpen_supp (f : X ≃ₜ X))
  have hpV : p ∈ V := ⟨hpV₀, hpf⟩
  have hVsub : V ⊆ supp (f : X ≃ₜ X) := inter_subset_right
  have hVdisj : Disjoint ((h : X ≃ₜ X) '' V) V :=
    hV₀disj.mono (image_mono inter_subset_left) inter_subset_left
  obtain ⟨f₂, hf₂V, hf₂p⟩ := exists_move_point_in_rigidStab hG hX hVo hpV
  obtain ⟨W₀, hW₀o, hpW₀, hW₀disj⟩ := disjoint_open_of_ne (f₂ : X ≃ₜ X) hf₂p
  let W := W₀ ∩ V
  have hWo : IsOpen W := hW₀o.inter hVo
  have hpW : p ∈ W := ⟨hpW₀, hpV⟩
  have hWsubV : W ⊆ V := inter_subset_right
  have hWdisj : Disjoint ((f₂ : X ≃ₜ X) '' W) W :=
    hW₀disj.mono (image_mono inter_subset_left) inter_subset_left
  obtain ⟨f₁, hf₁W, hf₁p⟩ := exists_move_point_in_rigidStab hG hX hWo hpW
  have hf₁V : f₁ ∈ rigidStab G V := rigidStab_mono hWsubV hf₁W
  have hcomm_g : ∀ a : G, a ∈ rigidStab G V → a * g = g * a := by
    intro a haV
    apply Subtype.ext
    exact commute_of_disjoint_supp
      (hd.symm.mono ((supp_subset_of_mem_rigidStab haV).trans hVsub) Subset.rfl)
  have hf₁_comm : f₁ * (h * f₂⁻¹ * h⁻¹) = (h * f₂⁻¹ * h⁻¹) * f₁ := by
    apply Subtype.ext
    apply commute_of_disjoint_supp
    have h1 : supp (f₁ : X ≃ₜ X) ⊆ V := supp_subset_of_mem_rigidStab hf₁V
    have h2 : supp ((h * f₂⁻¹ * h⁻¹ : G) : X ≃ₜ X) ⊆ (h : X ≃ₜ X) '' V := by
      change supp ((h : X ≃ₜ X) * (f₂ : X ≃ₜ X)⁻¹ * (h : X ≃ₜ X)⁻¹) ⊆ _
      rw [supp_conj, supp_inv]
      exact image_mono (supp_subset_of_mem_rigidStab hf₂V)
    exact hVdisj.symm.mono h1 h2
  have hk_eq : f₁ * (f₂ * h * f₂⁻¹ * h⁻¹) * f₁⁻¹ * (f₂ * h * f₂⁻¹ * h⁻¹)⁻¹ =
      f₁ * f₂ * f₁⁻¹ * f₂⁻¹ := by
    have h1 : f₂ * h * f₂⁻¹ * h⁻¹ = f₂ * (h * f₂⁻¹ * h⁻¹) := by group
    rw [h1]
    set c := h * f₂⁻¹ * h⁻¹
    calc f₁ * (f₂ * c) * f₁⁻¹ * (f₂ * c)⁻¹
        = f₁ * f₂ * (c * f₁⁻¹) * c⁻¹ * f₂⁻¹ := by group
      _ = f₁ * f₂ * (f₁⁻¹ * c) * c⁻¹ * f₂⁻¹ := by
          have hc : c * f₁⁻¹ = f₁⁻¹ * c := by
            calc c * f₁⁻¹ = f₁⁻¹ * (f₁ * c) * f₁⁻¹ := by group
              _ = f₁⁻¹ * (c * f₁) * f₁⁻¹ := by rw [hf₁_comm]
              _ = f₁⁻¹ * c := by group
          rw [hc]
      _ = f₁ * f₂ * f₁⁻¹ * f₂⁻¹ := by group
  refine ⟨f₁, f₂, hcomm_g f₁ hf₁V, hcomm_g f₂ hf₂V, ?_, ?_⟩
  · rw [hk_eq]
    have hkV : f₁ * f₂ * f₁⁻¹ * f₂⁻¹ ∈ rigidStab G V :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hf₁V hf₂V)
        (Subgroup.inv_mem _ hf₁V)) (Subgroup.inv_mem _ hf₂V)
    exact hcomm_g _ hkV
  · rw [hk_eq]
    intro heq
    have hp_eq : ((f₁ * f₂ * f₁⁻¹ * f₂⁻¹ : G) : X ≃ₜ X) p = p := by
      rw [heq]; rfl
    have hf₂inv_notW : (f₂ : X ≃ₜ X).symm p ∉ W := by
      intro hmem
      exact hWdisj.le_bot ⟨⟨(f₂ : X ≃ₜ X).symm p, hmem, (f₂ : X ≃ₜ X).apply_symm_apply p⟩, hpW⟩
    have hf₁inv_fix : (f₁ : X ≃ₜ X).symm ((f₂ : X ≃ₜ X).symm p) = (f₂ : X ≃ₜ X).symm p :=
      (Subgroup.inv_mem _ hf₁W) _ hf₂inv_notW
    have hcalc : ((f₁ * f₂ * f₁⁻¹ * f₂⁻¹ : G) : X ≃ₜ X) p = (f₁ : X ≃ₜ X) p := by
      change (f₁ : X ≃ₜ X) ((f₂ : X ≃ₜ X) ((f₁ : X ≃ₜ X).symm ((f₂ : X ≃ₜ X).symm p))) = _
      rw [hf₁inv_fix, (f₂ : X ≃ₜ X).apply_symm_apply]
    exact hf₁p (hcalc.symm.trans hp_eq)

/-- If `AlgDisjoint g f`, then `supp (g ^ 12)` is disjoint from `supp f`. -/
lemma disjoint_supp_pow12_of_algDisjoint {G : Subgroup (X ≃ₜ X)} (hG : IsLocallyDense G)
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {g f : G} (had : AlgDisjoint g f) :
    Disjoint (supp ((g ^ 12 : G) : X ≃ₜ X)) (supp (f : X ≃ₜ X)) := by
  rw [disjoint_left]
  intro p hpg12 hpf
  have hgm_ne : ∀ m ∈ ({1, 2, 3, 4} : Finset ℕ), ((g : X ≃ₜ X) ^ m) p ≠ p := by
    intro m hm heq
    have hdiv : m ∣ 12 := by
      fin_cases hm <;> decide
    obtain ⟨d, hd⟩ := hdiv
    have hfix : ((g : X ≃ₜ X) ^ 12) p = p := by
      rw [hd, pow_mul]
      clear hd hm
      induction d with
      | zero => rfl
      | succ r ihr =>
        rw [pow_succ', Homeomorph.mul_apply, ihr, heq]
    exact hpg12 (by simpa using hfix)
  obtain ⟨Vf, hVfo, hpVf, hVfdisj⟩ := disjoint_open_of_ne (f : X ≃ₜ X) hpf
  obtain ⟨V1, hV1o, hpV1, hV1disj⟩ := disjoint_open_of_ne ((g : X ≃ₜ X) ^ 1) (hgm_ne 1 (by simp))
  obtain ⟨V2, hV2o, hpV2, hV2disj⟩ := disjoint_open_of_ne ((g : X ≃ₜ X) ^ 2) (hgm_ne 2 (by simp))
  obtain ⟨V3, hV3o, hpV3, hV3disj⟩ := disjoint_open_of_ne ((g : X ≃ₜ X) ^ 3) (hgm_ne 3 (by simp))
  obtain ⟨V4, hV4o, hpV4, hV4disj⟩ := disjoint_open_of_ne ((g : X ≃ₜ X) ^ 4) (hgm_ne 4 (by simp))
  let U := Vf ∩ V1 ∩ V2 ∩ V3 ∩ V4
  have hUo : IsOpen U := (((hVfo.inter hV1o).inter hV2o).inter hV3o).inter hV4o
  have hpU : p ∈ U := ⟨⟨⟨⟨hpVf, hpV1⟩, hpV2⟩, hpV3⟩, hpV4⟩
  have hUdisj_f : Disjoint ((f : X ≃ₜ X) '' U) U :=
    hVfdisj.mono (image_mono (fun _ h => h.1.1.1.1)) (fun _ h => h.1.1.1.1)
  have hUdisj_g : ∀ m ∈ ({1, 2, 3, 4} : Finset ℕ), Disjoint (((g : X ≃ₜ X) ^ m) '' U) U := by
    intro m hm
    fin_cases hm
    · exact hV1disj.mono (image_mono (fun _ h => h.1.1.1.2)) (fun _ h => h.1.1.1.2)
    · exact hV2disj.mono (image_mono (fun _ h => h.1.1.2)) (fun _ h => h.1.1.2)
    · exact hV3disj.mono (image_mono (fun _ h => h.1.2)) (fun _ h => h.1.2)
    · exact hV4disj.mono (image_mono (fun _ h => h.2)) (fun _ h => h.2)
  obtain ⟨h, hhU, hhp⟩ := exists_move_point_in_rigidStab hG hX hUo hpU
  have hfh : f * h ≠ h * f := by
    intro heq
    have h1 : (f : X ≃ₜ X) ((h : X ≃ₜ X) p) = (h : X ≃ₜ X) ((f : X ≃ₜ X) p) :=
      congrArg (fun a : G => (a : X ≃ₜ X) p) heq
    have hfp_notU : (f : X ≃ₜ X) p ∉ U := fun hmem =>
      hUdisj_f.le_bot ⟨⟨p, hpU, rfl⟩, hmem⟩
    rw [hhU _ hfp_notU] at h1
    exact hhp ((f : X ≃ₜ X).injective h1)
  obtain ⟨f₁, f₂, hf₁g, hf₂g, hkg, hk1⟩ := had h hfh
  set k : G := f₁ * (f₂ * h * f₂⁻¹ * h⁻¹) * f₁⁻¹ * (f₂ * h * f₂⁻¹ * h⁻¹)⁻¹
  have hex : ∃ x : X, x ∈ supp (k : X ≃ₜ X) := by
    by_contra hall
    push Not at hall
    apply hk1
    apply Subtype.ext
    ext x
    simpa [supp] using hall x
  obtain ⟨x, hxk⟩ := hex
  have hsupp_k : supp (k : X ≃ₜ X) ⊆
      U ∪ (f₁ : X ≃ₜ X) '' U ∪ (f₂ : X ≃ₜ X) '' U ∪ ((f₁ * f₂ : G) : X ≃ₜ X) '' U := by
    have h1 : supp ((f₂ * h * f₂⁻¹ * h⁻¹ : G) : X ≃ₜ X) ⊆ U ∪ (f₂ : X ≃ₜ X) '' U :=
      (supp_commutator_subset (f₂ : X ≃ₜ X) (h : X ≃ₜ X)).trans
        (union_subset_union (supp_subset_of_mem_rigidStab hhU)
          (image_mono (supp_subset_of_mem_rigidStab hhU)))
    have h2 : supp (k : X ≃ₜ X) ⊆
        (U ∪ (f₂ : X ≃ₜ X) '' U) ∪ (f₁ : X ≃ₜ X) '' (U ∪ (f₂ : X ≃ₜ X) '' U) :=
      (supp_commutator_subset (f₁ : X ≃ₜ X) ((f₂ * h * f₂⁻¹ * h⁻¹ : G) : X ≃ₜ X)).trans
        (union_subset_union h1 (image_mono h1))
    intro y hy
    rcases h2 hy with (hyU | hy2) | ⟨z, hzU | ⟨w, hwU, rfl⟩, rfl⟩
    · exact Or.inl (Or.inl (Or.inl hyU))
    · exact Or.inl (Or.inr hy2)
    · exact Or.inl (Or.inl (Or.inr ⟨z, hzU, rfl⟩))
    · exact Or.inr ⟨w, hwU, rfl⟩
  have hgn_k : ∀ n : ℕ, ((g : X ≃ₜ X) ^ n) x ∈ supp (k : X ≃ₜ X) := by
    intro n
    induction n with
    | zero => exact hxk
    | succ r ihr =>
      rw [pow_succ', Homeomorph.mul_apply]
      intro hfix
      have hcomm : (k : X ≃ₜ X) ((g : X ≃ₜ X) (((g : X ≃ₜ X) ^ r) x)) =
          (g : X ≃ₜ X) ((k : X ≃ₜ X) (((g : X ≃ₜ X) ^ r) x)) :=
        congrArg (fun a : G => (a : X ≃ₜ X) (((g : X ≃ₜ X) ^ r) x)) hkg
      rw [hfix] at hcomm
      exact ihr ((g : X ≃ₜ X).injective hcomm.symm)
  let c : Fin 4 → G := ![1, f₁, f₂, f₁ * f₂]
  have hc_comm : ∀ i : Fin 4, c i * g = g * c i := by
    intro i
    fin_cases i
    · simp [c]
    · exact hf₁g
    · exact hf₂g
    · change f₁ * f₂ * g = g * (f₁ * f₂)
      calc f₁ * f₂ * g = f₁ * (f₂ * g) := mul_assoc _ _ _
        _ = f₁ * (g * f₂) := by rw [hf₂g]
        _ = (f₁ * g) * f₂ := (mul_assoc _ _ _).symm
        _ = (g * f₁) * f₂ := by rw [hf₁g]
        _ = g * (f₁ * f₂) := mul_assoc _ _ _
  have hex_c : ∀ n : Fin 5, ∃ i : Fin 4, ((g : X ≃ₜ X) ^ (n : ℕ)) x ∈ (c i : X ≃ₜ X) '' U := by
    intro n
    rcases hsupp_k (hgn_k n) with ((h0 | h1) | h2) | h3
    · exact ⟨0, by simpa [c] using h0⟩
    · exact ⟨1, by simpa [c] using h1⟩
    · exact ⟨2, by simpa [c] using h2⟩
    · exact ⟨3, by simpa [c] using h3⟩
  choose idx hidx using hex_c
  have hnot_inj : ¬ Function.Injective idx := by
    intro hinj
    have := Fintype.card_le_of_injective idx hinj
    simp at this
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hnot_inj
  wlog hlt : a < b generalizing a b
  · exact this b a hab_eq.symm hab_ne.symm (lt_of_le_of_ne (not_lt.mp hlt) hab_ne.symm)
  let m : ℕ := (b : ℕ) - (a : ℕ)
  have hm_mem : m ∈ ({1, 2, 3, 4} : Finset ℕ) := by
    have ha : (a : ℕ) < 5 := a.isLt
    have hb : (b : ℕ) < 5 := b.isLt
    have hab : (a : ℕ) < (b : ℕ) := hlt
    have hm1 : 1 ≤ m := by omega
    have hm4 : m ≤ 4 := by omega
    interval_cases m <;> simp
  obtain ⟨u, huU, hua⟩ := hidx a
  obtain ⟨v, hvU, hvb⟩ := hidx b
  rw [← hab_eq] at hvb
  have hc_pow : (c (idx a) : X ≃ₜ X) * ((g : X ≃ₜ X) ^ m) =
      ((g : X ≃ₜ X) ^ m) * (c (idx a) : X ≃ₜ X) := by
    have h1 : c (idx a) * g ^ m = g ^ m * c (idx a) :=
      Commute.pow_right (hc_comm (idx a)) m
    simpa using congrArg Subtype.val h1
  have hgu_eq_v : ((g : X ≃ₜ X) ^ m) u = v := by
    apply (c (idx a) : X ≃ₜ X).injective
    calc (c (idx a) : X ≃ₜ X) (((g : X ≃ₜ X) ^ m) u)
        = ((g : X ≃ₜ X) ^ m) ((c (idx a) : X ≃ₜ X) u) :=
          congrArg (fun e : X ≃ₜ X => e u) hc_pow
      _ = ((g : X ≃ₜ X) ^ m) (((g : X ≃ₜ X) ^ (a : ℕ)) x) := by rw [hua]
      _ = ((g : X ≃ₜ X) ^ (b : ℕ)) x := by
          rw [← Homeomorph.mul_apply, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
      _ = (c (idx a) : X ≃ₜ X) v := hvb.symm
  exact (hUdisj_g m hm_mem).le_bot ⟨⟨u, huU, hgu_eq_v⟩, hvU⟩

/-- **Belk–Elliott–Matucci Proposition 2.1**: For any locally dense subgroup `G ≤ Homeo(X)` on
a Hausdorff space without isolated points, `algRigidStab f = rigidStab G (rsupp f)`. -/
theorem algRigidStab_eq_rigidStab {G : Subgroup (X ≃ₜ X)} (hG : IsLocallyDense G)
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X)) (f : G) :
    algRigidStab f = rigidStab G (rsupp (f : X ≃ₜ X)) := by
  apply le_antisymm
  · intro a ha
    apply mem_rigidStab_of_supp_subset
    have hsub : supp (a : X ≃ₜ X) ⊆ closure (supp (f : X ≃ₜ X)) := by
      intro p hpa
      by_contra hpcl
      obtain ⟨V₀, hV₀o, hpV₀, hV₀disj⟩ := disjoint_open_of_ne (a : X ≃ₜ X) hpa
      let V := V₀ ∩ (closure (supp (f : X ≃ₜ X)))ᶜ
      have hVo : IsOpen V := hV₀o.inter isClosed_closure.isOpen_compl
      have hpV : p ∈ V := ⟨hpV₀, hpcl⟩
      have hVdisj_a : Disjoint ((a : X ≃ₜ X) '' V) V :=
        hV₀disj.mono (image_mono inter_subset_left) inter_subset_left
      obtain ⟨g, hgV, hg12⟩ := exists_pow12_ne_one hG hX hVo ⟨p, hpV⟩
      have hgd : Disjoint (supp (g : X ≃ₜ X)) (supp (f : X ≃ₜ X)) := by
        rw [disjoint_left]
        intro x hxg hxf
        exact (supp_subset_of_mem_rigidStab hgV hxg).2 (subset_closure hxf)
      have had : AlgDisjoint g f := algDisjoint_of_disjoint_supp hG hX hgd
      have hcomm : g ^ 12 * a = a * g ^ 12 := ha (g ^ 12) ⟨g, had, rfl⟩
      have hg12V : g ^ 12 ∈ rigidStab G V := Subgroup.pow_mem _ hgV 12
      have hexq : ∃ q ∈ V, ((g ^ 12 : G) : X ≃ₜ X) q ≠ q := by
        by_contra hall
        push Not at hall
        apply hg12
        apply Subtype.ext
        ext q
        by_cases hqV : q ∈ V
        · exact hall q hqV
        · exact hg12V q hqV
      obtain ⟨q, hqV, hqne⟩ := hexq
      have haq_notV : (a : X ≃ₜ X) q ∉ V := fun hmem =>
        hVdisj_a.le_bot ⟨⟨q, hqV, rfl⟩, hmem⟩
      have h1 : ((g ^ 12 : G) : X ≃ₜ X) ((a : X ≃ₜ X) q) =
          (a : X ≃ₜ X) (((g ^ 12 : G) : X ≃ₜ X) q) :=
        congrArg (fun e : G => (e : X ≃ₜ X) q) hcomm
      rw [hg12V _ haq_notV] at h1
      exact hqne ((a : X ≃ₜ X).injective h1.symm)
    exact interior_maximal hsub (isOpen_supp (a : X ≃ₜ X))
  · intro a ha x hx
    obtain ⟨g, had, rfl⟩ := hx
    apply Subtype.ext
    apply commute_of_disjoint_supp
    have hd1 : Disjoint (supp ((g ^ 12 : G) : X ≃ₜ X)) (supp (f : X ≃ₜ X)) :=
      disjoint_supp_pow12_of_algDisjoint hG hX had
    have hd2 : Disjoint (supp ((g ^ 12 : G) : X ≃ₜ X)) (closure (supp (f : X ≃ₜ X))) :=
      hd1.closure_right (isOpen_supp ((g ^ 12 : G) : X ≃ₜ X))
    exact hd2.mono Subset.rfl ((supp_subset_of_mem_rigidStab ha).trans interior_subset)

/-- `AlgDisjoint` is preserved by any group isomorphism `Φ : G ≃* H`. -/
lemma algDisjoint_map_iff {G H : Type*} [Group G] [Group H] (Φ : G ≃* H) (g f : G) :
    AlgDisjoint (Φ g) (Φ f) ↔ AlgDisjoint g f := by
  constructor
  · intro hΦ h hfh
    have hfh' : Φ f * Φ h ≠ Φ h * Φ f := fun heq =>
      hfh (Φ.injective (by simpa [map_mul] using heq))
    obtain ⟨f₁', f₂', hf₁', hf₂', hk', hkne'⟩ := hΦ (Φ h) hfh'
    refine ⟨Φ.symm f₁', Φ.symm f₂', ?_, ?_, ?_, ?_⟩
    · apply Φ.injective; simpa [map_mul] using hf₁'
    · apply Φ.injective; simpa [map_mul] using hf₂'
    · apply Φ.injective; simpa [map_mul, map_inv] using hk'
    · intro h1; apply hkne'
      have := congrArg Φ h1
      simpa [map_mul, map_inv, map_one] using this
  · intro hG h' hfh'
    have hfh : f * Φ.symm h' ≠ Φ.symm h' * f := fun heq =>
      hfh' (by have := congrArg Φ heq; simpa [map_mul] using this)
    obtain ⟨f₁, f₂, hf₁, hf₂, hk, hkne⟩ := hG (Φ.symm h') hfh
    refine ⟨Φ f₁, Φ f₂, ?_, ?_, ?_, ?_⟩
    · simpa [map_mul] using congrArg Φ hf₁
    · simpa [map_mul] using congrArg Φ hf₂
    · simpa [map_mul, map_inv] using congrArg Φ hk
    · intro h1; apply hkne
      apply Φ.injective
      simpa [map_mul, map_inv, map_one] using h1

/-- `algRigidStab` is transported by any group isomorphism `Φ : G ≃* H`. -/
lemma algRigidStab_map {G H : Type*} [Group G] [Group H] (Φ : G ≃* H) (f : G) :
    Subgroup.map (Φ : G →* H) (algRigidStab f) = algRigidStab (Φ f) := by
  ext y
  simp only [Subgroup.mem_map, algRigidStab, Subgroup.mem_centralizer_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩ z ⟨g', had', rfl⟩
    have had : AlgDisjoint (Φ.symm g') f := by
      rw [← algDisjoint_map_iff Φ]; simpa using had'
    have hcomm := hx ((Φ.symm g') ^ 12) ⟨Φ.symm g', had, rfl⟩
    have := congrArg Φ hcomm
    simpa [map_mul, map_pow] using this
  · intro hy
    refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
    rintro z ⟨g, had, rfl⟩
    have had' : AlgDisjoint (Φ g) (Φ f) := (algDisjoint_map_iff Φ g f).mpr had
    have hcomm := hy ((Φ g) ^ 12) ⟨Φ g, had', rfl⟩
    apply Φ.injective
    simpa [map_mul, map_pow] using hcomm

end AlgebraicDisjointness

/-! ### Section 5: The Poset `RPoset` of Finite Nonempty Intersections of Regular Supports -/

section RPoset

variable {X : Type*} [TopologicalSpace X]

/-- The poset `ℛ_X` of nonempty finite intersections of regular supports of elements of `G`. -/
def RPoset (G : Subgroup (X ≃ₜ X)) : Set (Set X) :=
  {U : Set X | U.Nonempty ∧ ∃ s : Finset G, s.Nonempty ∧ U = ⋂ f ∈ s, rsupp (f : X ≃ₜ X)}

lemma isRegularOpen_of_mem_RPoset {G : Subgroup (X ≃ₜ X)} {U : Set X} (hU : U ∈ RPoset G) :
    IsRegularOpen U := by
  classical
  obtain ⟨_, s, hs, rfl⟩ := hU
  clear ‹_›
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs' : s.Nonempty
    · have : (⋂ f ∈ insert a s, rsupp (f : X ≃ₜ X)) =
          rsupp (a : X ≃ₜ X) ∩ ⋂ f ∈ s, rsupp (f : X ≃ₜ X) := by
        ext x; simp
      rw [this]
      exact (isRegularOpen_rsupp (a : X ≃ₜ X)).inter (ih hs')
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs']
      simpa using isRegularOpen_rsupp (a : X ≃ₜ X)

lemma isOpen_of_mem_RPoset {G : Subgroup (X ≃ₜ X)} {U : Set X} (hU : U ∈ RPoset G) :
    IsOpen U :=
  (isRegularOpen_of_mem_RPoset hU).isOpen

lemma RPoset_inter_mem {G : Subgroup (X ≃ₜ X)} {U V : Set X}
    (hU : U ∈ RPoset G) (hV : V ∈ RPoset G) (hne : (U ∩ V).Nonempty) :
    U ∩ V ∈ RPoset G := by
  classical
  obtain ⟨_, s₁, hs₁, rfl⟩ := hU
  obtain ⟨_, s₂, hs₂, rfl⟩ := hV
  refine ⟨hne, s₁ ∪ s₂, hs₁.mono Finset.subset_union_left, ?_⟩
  ext x
  simp [or_imp, forall_and]

lemma RPoset_image_mem {G : Subgroup (X ≃ₜ X)} (g : G) {U : Set X} (hU : U ∈ RPoset G) :
    (g : X ≃ₜ X) '' U ∈ RPoset G := by
  classical
  obtain ⟨hne, s, hs, rfl⟩ := hU
  refine ⟨hne.image _, s.image (fun f => g * f * g⁻¹), hs.image _, ?_⟩
  ext y
  simp only [mem_image, mem_iInter, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩ _ ⟨f, hf, rfl⟩
    change (g : X ≃ₜ X) x ∈ rsupp ((g : X ≃ₜ X) * (f : X ≃ₜ X) * (g : X ≃ₜ X)⁻¹)
    rw [rsupp_conj]
    exact ⟨x, hx f hf, rfl⟩
  · intro hy
    refine ⟨(g : X ≃ₜ X).symm y, fun f hf => ?_, (g : X ≃ₜ X).apply_symm_apply y⟩
    have hmem := hy (g * f * g⁻¹) ⟨f, hf, rfl⟩
    change y ∈ rsupp ((g : X ≃ₜ X) * (f : X ≃ₜ X) * (g : X ≃ₜ X)⁻¹) at hmem
    rw [rsupp_conj] at hmem
    obtain ⟨x, hxf, rfl⟩ := hmem
    simpa using hxf

lemma rigidStab_biInter {G : Subgroup (X ≃ₜ X)} {ι : Type*} (s : Finset ι) (F : ι → Set X) :
    rigidStab G (⋂ f ∈ s, F f) = ⨅ f ∈ s, rigidStab G (F f) := by
  ext g
  simp only [mem_rigidStab_iff, Subgroup.mem_iInf, mem_iInter, not_forall]
  constructor
  · intro h f hf x hxf
    exact h x ⟨f, hf, hxf⟩
  · rintro h x ⟨f, hf, hxf⟩
    exact h f hf x hxf

/-- **BEM Proposition 3.1**: For regular open sets `U, V`, `U ⊆ V ↔ G_U ≤ G_V`. -/
lemma rigidStab_le_iff [T2Space X] {G : Subgroup (X ≃ₜ X)} (hG : IsLocallyDense G)
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {U V : Set X} (hU : IsRegularOpen U) (hV : IsRegularOpen V) :
    U ⊆ V ↔ rigidStab G U ≤ rigidStab G V := by
  constructor
  · exact rigidStab_mono
  · intro hle
    by_contra hnot
    have hnotcl : ¬ U ⊆ closure V := fun hcl =>
      hnot ((interior_maximal hcl hU.isOpen).trans hV.le)
    rw [not_subset] at hnotcl
    obtain ⟨p, hpU, hpcl⟩ := hnotcl
    let W := U ∩ (closure V)ᶜ
    have hWo : IsOpen W := hU.isOpen.inter isClosed_closure.isOpen_compl
    obtain ⟨g, hgW, hgp⟩ := exists_move_point_in_rigidStab hG hX hWo ⟨hpU, hpcl⟩
    have hgU : g ∈ rigidStab G U := rigidStab_mono inter_subset_left hgW
    have hgV : g ∈ rigidStab G V := hle hgU
    exact hgp (hgV p (fun hpV => hpcl (subset_closure hpV)))

/-- **BEM Proposition 3.2**: `RPoset G` is a basis for the topology of `X`. -/
lemma exists_mem_RPoset_subset [LocallyCompactSpace X] [T2Space X]
    {G : Subgroup (X ≃ₜ X)} (hG : IsLocallyDense G)
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {U : Set X} (hU : IsOpen U) {p : X} (hp : p ∈ U) :
    ∃ V ∈ RPoset G, p ∈ V ∧ V ⊆ U := by
  obtain ⟨W, hWo, hpW, hWclU, _⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hU (singleton_subset_iff.mpr hp)
  obtain ⟨g, hgW, hgp⟩ := exists_move_point_in_rigidStab hG hX hWo (hpW rfl)
  refine ⟨rsupp (g : X ≃ₜ X), ?_, supp_subset_rsupp (g : X ≃ₜ X) hgp, ?_⟩
  · refine ⟨⟨p, supp_subset_rsupp (g : X ≃ₜ X) hgp⟩, {g}, Finset.singleton_nonempty g, ?_⟩
    simp
  · exact interior_subset.trans ((closure_mono (supp_subset_of_mem_rigidStab hgW)).trans hWclU)

/-- Stronger version of Proposition 3.2 giving a compact closure inside `U`. -/
lemma exists_mem_RPoset_compact_closure [LocallyCompactSpace X] [T2Space X]
    {G : Subgroup (X ≃ₜ X)} (hG : IsLocallyDense G)
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {U : Set X} (hU : IsOpen U) {p : X} (hp : p ∈ U) :
    ∃ V ∈ RPoset G, p ∈ V ∧ closure V ⊆ U ∧ IsCompact (closure V) := by
  obtain ⟨W, hWo, hpW, hWclU, hWcomp⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hU (singleton_subset_iff.mpr hp)
  obtain ⟨V, hVR, hpV, hVW⟩ := exists_mem_RPoset_subset hG hX hWo (hpW rfl)
  exact ⟨V, hVR, hpV, (closure_mono hVW).trans hWclU,
    hWcomp.of_isClosed_subset isClosed_closure (closure_mono hVW)⟩

end RPoset

/-! ### Section 6: Transporting `RPoset` Across a Group Isomorphism -/

section PosetTransport

open scoped Classical

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]

/-- Transporting an element of `RPoset G` across `Φ : G ≃* H` to `RPoset H`. -/
noncomputable def posetMap {G : Subgroup (X ≃ₜ X)} {H : Subgroup (Y ≃ₜ Y)}
    (Φ : G ≃* H) (U : Set X) : Set Y :=
  if h : U ∈ RPoset G then
    ⋂ f ∈ h.2.choose, rsupp ((Φ f : H) : Y ≃ₜ Y)
  else ∅

omit [T2Space X] [T2Space Y] in
lemma posetMap_eq_of_mem {G : Subgroup (X ≃ₜ X)} {H : Subgroup (Y ≃ₜ Y)}
    (Φ : G ≃* H) {U : Set X} (hU : U ∈ RPoset G) :
    posetMap Φ U = ⋂ f ∈ hU.2.choose, rsupp ((Φ f : H) : Y ≃ₜ Y) := by
  simp [posetMap, hU]

lemma posetMap_rigidStab {G : Subgroup (X ≃ₜ X)} {H : Subgroup (Y ≃ₜ Y)}
    (hG : IsLocallyDense G) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hH : IsLocallyDense H) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    (Φ : G ≃* H) {U : Set X} (hU : U ∈ RPoset G) :
    rigidStab H (posetMap Φ U) = Subgroup.map (Φ : G →* H) (rigidStab G U) := by
  have hs_eq : U = ⋂ f ∈ hU.2.choose, rsupp (f : X ≃ₜ X) := hU.2.choose_spec.2
  rw [posetMap_eq_of_mem Φ hU]
  ext y
  rw [rigidStab_biInter]
  simp only [Subgroup.mem_iInf, Subgroup.mem_map]
  constructor
  · intro hy
    refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
    rw [hs_eq, rigidStab_biInter, Subgroup.mem_iInf]
    intro f
    rw [Subgroup.mem_iInf]
    intro hf
    rw [← algRigidStab_eq_rigidStab hG hX]
    have hyf := hy f hf
    rw [← algRigidStab_eq_rigidStab hH hY, ← algRigidStab_map Φ] at hyf
    obtain ⟨x, hx, hxy⟩ := hyf
    have : x = Φ.symm y := by rw [← hxy]; exact (Φ.symm_apply_apply x).symm
    rwa [← this]
  · rintro ⟨x, hx, rfl⟩ f hf
    rw [hs_eq, rigidStab_biInter] at hx
    have hxf : x ∈ rigidStab G (rsupp (f : X ≃ₜ X)) := by
      simpa using Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx f) hf
    rw [← algRigidStab_eq_rigidStab hG hX] at hxf
    rw [← algRigidStab_eq_rigidStab hH hY, ← algRigidStab_map Φ]
    exact ⟨x, hxf, rfl⟩

lemma posetMap_mem_RPoset {G : Subgroup (X ≃ₜ X)} {H : Subgroup (Y ≃ₜ Y)}
    (hG : IsLocallyDense G) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hH : IsLocallyDense H) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    (Φ : G ≃* H) {U : Set X} (hU : U ∈ RPoset G) :
    posetMap Φ U ∈ RPoset H := by
  have hs_ne : hU.2.choose.Nonempty := hU.2.choose_spec.1
  have hne : (posetMap Φ U).Nonempty := by
    obtain ⟨g, hgU, hg1⟩ := exists_ne_one_in_rigidStab hG hX (isOpen_of_mem_RPoset hU) hU.1
    have hΦg : Φ g ∈ rigidStab H (posetMap Φ U) := by
      rw [posetMap_rigidStab hG hX hH hY Φ hU]
      exact ⟨g, hgU, rfl⟩
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have h1 : Φ g = 1 := by
      apply Subtype.ext
      ext y
      exact hΦg y (by simp [hemp])
    exact hg1 (Φ.injective (by simpa using h1))
  refine ⟨hne, hU.2.choose.image Φ, hs_ne.image Φ, ?_⟩
  rw [posetMap_eq_of_mem Φ hU]
  ext y
  simp only [mem_iInter, Finset.mem_image]
  constructor
  · intro h _ ⟨f, hf, hfeq⟩
    subst hfeq
    exact h f hf
  · intro h f hf
    exact h (Φ f) ⟨f, hf, rfl⟩

lemma posetMap_mono_iff {G : Subgroup (X ≃ₜ X)} {H : Subgroup (Y ≃ₜ Y)}
    (hG : IsLocallyDense G) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hH : IsLocallyDense H) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    (Φ : G ≃* H) {U V : Set X} (hU : U ∈ RPoset G) (hV : V ∈ RPoset G) :
    posetMap Φ U ⊆ posetMap Φ V ↔ U ⊆ V := by
  have hΦU := posetMap_mem_RPoset hG hX hH hY Φ hU
  have hΦV := posetMap_mem_RPoset hG hX hH hY Φ hV
  rw [rigidStab_le_iff hH hY (isRegularOpen_of_mem_RPoset hΦU) (isRegularOpen_of_mem_RPoset hΦV),
      rigidStab_le_iff hG hX (isRegularOpen_of_mem_RPoset hU) (isRegularOpen_of_mem_RPoset hV),
      posetMap_rigidStab hG hX hH hY Φ hU, posetMap_rigidStab hG hX hH hY Φ hV]
  constructor
  · intro hle g hgU
    obtain ⟨g', hg'V, heq⟩ := hle ⟨g, hgU, rfl⟩
    exact Φ.injective heq ▸ hg'V
  · rintro hle _ ⟨g, hgU, rfl⟩
    exact ⟨g, hle hgU, rfl⟩

lemma posetMap_symm_apply {G : Subgroup (X ≃ₜ X)} {H : Subgroup (Y ≃ₜ Y)}
    (hG : IsLocallyDense G) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hH : IsLocallyDense H) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    (Φ : G ≃* H) {U : Set X} (hU : U ∈ RPoset G) :
    posetMap Φ.symm (posetMap Φ U) = U := by
  have hΦU := posetMap_mem_RPoset hG hX hH hY Φ hU
  have hΦΦU := posetMap_mem_RPoset hH hY hG hX Φ.symm hΦU
  have hstab : rigidStab G (posetMap Φ.symm (posetMap Φ U)) = rigidStab G U := by
    rw [posetMap_rigidStab hH hY hG hX Φ.symm hΦU,
        posetMap_rigidStab hG hX hH hY Φ hU]
    ext g
    simp only [Subgroup.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      simpa using hx
    · intro hg
      exact ⟨Φ g, ⟨g, hg, rfl⟩, Φ.symm_apply_apply g⟩
  apply Subset.antisymm
  · exact (rigidStab_le_iff hG hX (isRegularOpen_of_mem_RPoset hΦΦU)
      (isRegularOpen_of_mem_RPoset hU)).mpr hstab.le
  · exact (rigidStab_le_iff hG hX (isRegularOpen_of_mem_RPoset hU)
      (isRegularOpen_of_mem_RPoset hΦΦU)).mpr hstab.ge

lemma posetMap_apply_symm {G : Subgroup (X ≃ₜ X)} {H : Subgroup (Y ≃ₜ Y)}
    (hG : IsLocallyDense G) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hH : IsLocallyDense H) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    (Φ : G ≃* H) {V : Set Y} (hV : V ∈ RPoset H) :
    posetMap Φ (posetMap Φ.symm V) = V := by
  have := posetMap_symm_apply hH hY hG hX Φ.symm hV
  simpa using this

lemma posetMap_image {G : Subgroup (X ≃ₜ X)} {H : Subgroup (Y ≃ₜ Y)}
    (hG : IsLocallyDense G) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hH : IsLocallyDense H) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    (Φ : G ≃* H) (g : G) {U : Set X} (hU : U ∈ RPoset G) :
    posetMap Φ ((g : X ≃ₜ X) '' U) = ((Φ g : H) : Y ≃ₜ Y) '' posetMap Φ U := by
  have hgU := RPoset_image_mem g hU
  have hΦU := posetMap_mem_RPoset hG hX hH hY Φ hU
  have hΦgU := posetMap_mem_RPoset hG hX hH hY Φ hgU
  have hImg := RPoset_image_mem (Φ g) hΦU
  have hstab : rigidStab H (posetMap Φ ((g : X ≃ₜ X) '' U)) =
      rigidStab H (((Φ g : H) : Y ≃ₜ Y) '' posetMap Φ U) := by
    ext y
    rw [posetMap_rigidStab hG hX hH hY Φ hgU, rigidStab_image_iff (Φ g) (posetMap Φ U) y,
        posetMap_rigidStab hG hX hH hY Φ hU]
    simp only [Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨g⁻¹ * x * g, (rigidStab_image_iff g U x).mp hx, ?_⟩
      simp [map_mul, map_inv]
    · rintro ⟨x, hx, heq⟩
      refine ⟨g * x * g⁻¹, (rigidStab_image_iff g U (g * x * g⁻¹)).mpr (by group; exact hx), ?_⟩
      have hy' : y = Φ g * ((Φ g)⁻¹ * y * Φ g) * (Φ g)⁻¹ := by group
      rw [← heq] at hy'
      simpa [map_mul, map_inv] using hy'.symm
  apply Subset.antisymm
  · exact (rigidStab_le_iff hH hY (isRegularOpen_of_mem_RPoset hΦgU)
      (isRegularOpen_of_mem_RPoset hImg)).mpr hstab.le
  · exact (rigidStab_le_iff hH hY (isRegularOpen_of_mem_RPoset hImg)
      (isRegularOpen_of_mem_RPoset hΦgU)).mpr hstab.ge

lemma mem_rigidStab_posetMap_iff {G : Subgroup (X ≃ₜ X)} {H : Subgroup (Y ≃ₜ Y)}
    (hG : IsLocallyDense G) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hH : IsLocallyDense H) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    (Φ : G ≃* H) {U : Set X} (hU : U ∈ RPoset G) (g : G) :
    Φ g ∈ rigidStab H (posetMap Φ U) ↔ g ∈ rigidStab G U := by
  rw [posetMap_rigidStab hG hX hH hY Φ hU, Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, heq⟩
    exact Φ.injective heq ▸ hx
  · intro hg
    exact ⟨g, hg, rfl⟩

end PosetTransport

/-! ### Section 7: Ultrafilters on `RPoset` and BEM Propositions 3.3–3.5 -/

section Ultrafilters

variable {X : Type*} [TopologicalSpace X]

/-- A filter on the poset `RPoset G` (a nonempty, upward-closed subset closed under binary
intersections within `RPoset G`). -/
def IsRFilter (G : Subgroup (X ≃ₜ X)) (ℱ : Set (Set X)) : Prop :=
  ℱ ⊆ RPoset G ∧
  ℱ.Nonempty ∧
  (∀ U ∈ ℱ, ∀ V ∈ RPoset G, U ⊆ V → V ∈ ℱ) ∧
  (∀ U ∈ ℱ, ∀ V ∈ ℱ, U ∩ V ∈ ℱ)

/-- An ultrafilter on `RPoset G` is a maximal `RFilter`. -/
def IsRUltrafilter (G : Subgroup (X ≃ₜ X)) (ℱ : Set (Set X)) : Prop :=
  IsRFilter G ℱ ∧ ∀ 𝒢 : Set (Set X), IsRFilter G 𝒢 → ℱ ⊆ 𝒢 → 𝒢 = ℱ

/-- Every `RFilter` extends to an `RUltrafilter` (via Zorn's Lemma). -/
lemma exists_rUltrafilter_of_rFilter {G : Subgroup (X ≃ₜ X)} {ℱ₀ : Set (Set X)}
    (hℱ₀ : IsRFilter G ℱ₀) :
    ∃ ℱ : Set (Set X), IsRUltrafilter G ℱ ∧ ℱ₀ ⊆ ℱ := by
  let S := {ℱ : Set (Set X) | IsRFilter G ℱ}
  have hzorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ a ∈ c, a ⊆ ub := by
    intro c hc hchain hne
    refine ⟨⋃₀ c, ?_, fun a ha => subset_sUnion_of_mem ha⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact sUnion_subset fun a ha => (hc ha).1
    · obtain ⟨a, ha⟩ := hne
      obtain ⟨U, hUa⟩ := (hc ha).2.1
      exact ⟨U, mem_sUnion_of_mem hUa ha⟩
    · rintro U ⟨a, ha, hUa⟩ V hVR hUV
      exact mem_sUnion_of_mem ((hc ha).2.2.1 U hUa V hVR hUV) ha
    · rintro U ⟨a, ha, hUa⟩ V ⟨b, hb, hVb⟩
      rcases hchain.total ha hb with hab | hba
      · exact mem_sUnion_of_mem ((hc hb).2.2.2 U (hab hUa) V hVb) hb
      · exact mem_sUnion_of_mem ((hc ha).2.2.2 U hUa V (hba hVb)) ha
  obtain ⟨ℱ, hℱ₀ℱ, hmax⟩ := zorn_subset_nonempty S hzorn ℱ₀ hℱ₀
  exact ⟨ℱ, ⟨hmax.prop, fun 𝒢 h𝒢 hℱ𝒢 => (hmax.eq_of_subset h𝒢 hℱ𝒢).symm⟩, hℱ₀ℱ⟩

/-- If `ℱ` is an `RUltrafilter` and `V ∈ RPoset G` meets every `U ∈ ℱ`, then `V ∈ ℱ`. -/
lemma mem_rUltrafilter_of_inter_nonempty {G : Subgroup (X ≃ₜ X)} {ℱ : Set (Set X)}
    (hℱ : IsRUltrafilter G ℱ) {V : Set X} (hVR : V ∈ RPoset G)
    (hmeet : ∀ U ∈ ℱ, (U ∩ V).Nonempty) : V ∈ ℱ := by
  let 𝒢 := {W : Set X | W ∈ RPoset G ∧ ∃ U ∈ ℱ, U ∩ V ⊆ W}
  have h𝒢 : IsRFilter G 𝒢 := by
    refine ⟨fun _ h => h.1, ?_, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := hℱ.1.2.1
      exact ⟨V, hVR, U, hU, inter_subset_right⟩
    · rintro W ⟨_, U, hU, hUVW⟩ W' hW'R hWW'
      exact ⟨hW'R, U, hU, hUVW.trans hWW'⟩
    · rintro W₁ ⟨hW₁R, U₁, hU₁, h1⟩ W₂ ⟨hW₂R, U₂, hU₂, h2⟩
      have hU₁₂ : U₁ ∩ U₂ ∈ ℱ := hℱ.1.2.2.2 U₁ hU₁ U₂ hU₂
      have hsub : (U₁ ∩ U₂) ∩ V ⊆ W₁ ∩ W₂ := fun x ⟨⟨hx₁, hx₂⟩, hxV⟩ =>
        ⟨h1 ⟨hx₁, hxV⟩, h2 ⟨hx₂, hxV⟩⟩
      have hne : (W₁ ∩ W₂).Nonempty := (hmeet (U₁ ∩ U₂) hU₁₂).mono hsub
      exact ⟨RPoset_inter_mem hW₁R hW₂R hne, U₁ ∩ U₂, hU₁₂, hsub⟩
  have hℱ𝒢 : ℱ ⊆ 𝒢 := fun U hU => ⟨hℱ.1.1 hU, U, hU, inter_subset_left⟩
  have heq : 𝒢 = ℱ := hℱ.2 𝒢 h𝒢 hℱ𝒢
  obtain ⟨U, hU⟩ := hℱ.1.2.1
  rw [← heq]
  exact ⟨hVR, U, hU, inter_subset_right⟩

/-- Action of `g : G` on a collection `ℱ` of sets in `RPoset G`. -/
def actRFilter {G : Subgroup (X ≃ₜ X)} (g : G) (ℱ : Set (Set X)) : Set (Set X) :=
  {W : Set X | ((g⁻¹ : G) : X ≃ₜ X) '' W ∈ ℱ}

lemma mem_actRFilter_iff {G : Subgroup (X ≃ₜ X)} (g : G) (ℱ : Set (Set X)) (W : Set X) :
    W ∈ actRFilter g ℱ ↔ ((g⁻¹ : G) : X ≃ₜ X) '' W ∈ ℱ := Iff.rfl

lemma image_mem_actRFilter_iff {G : Subgroup (X ≃ₜ X)} (g : G) (ℱ : Set (Set X)) (U : Set X) :
    (g : X ≃ₜ X) '' U ∈ actRFilter g ℱ ↔ U ∈ ℱ := by
  simp only [mem_actRFilter_iff]
  have : ((g⁻¹ : G) : X ≃ₜ X) '' ((g : X ≃ₜ X) '' U) = U := by
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨(g : X ≃ₜ X) x, ⟨x, hx, rfl⟩, by simp⟩
  rw [this]

lemma actRFilter_isRFilter {G : Subgroup (X ≃ₜ X)} (g : G) {ℱ : Set (Set X)}
    (hℱ : IsRFilter G ℱ) : IsRFilter G (actRFilter g ℱ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W hW
    have h1 := RPoset_image_mem g (hℱ.1 hW)
    have h2 : (g : X ≃ₜ X) '' (((g⁻¹ : G) : X ≃ₜ X) '' W) = W := by
      ext x; simp only [mem_image]
      exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
             fun hx => ⟨(g : X ≃ₜ X).symm x, ⟨x, hx, rfl⟩, by simp⟩⟩
    rwa [h2] at h1
  · obtain ⟨U, hU⟩ := hℱ.2.1
    exact ⟨(g : X ≃ₜ X) '' U, (image_mem_actRFilter_iff g ℱ U).mpr hU⟩
  · intro U hU V hVR hUV
    exact hℱ.2.2.1 _ hU _ (RPoset_image_mem g⁻¹ hVR) (image_mono hUV)
  · intro U hU V hV
    have : ((g⁻¹ : G) : X ≃ₜ X) '' (U ∩ V) =
        ((g⁻¹ : G) : X ≃ₜ X) '' U ∩ ((g⁻¹ : G) : X ≃ₜ X) '' V :=
      image_inter ((g⁻¹ : G) : X ≃ₜ X).injective
    change ((g⁻¹ : G) : X ≃ₜ X) '' (U ∩ V) ∈ ℱ
    rw [this]
    exact hℱ.2.2.2 _ hU _ hV

lemma actRFilter_isRUltrafilter {G : Subgroup (X ≃ₜ X)} (g : G) {ℱ : Set (Set X)}
    (hℱ : IsRUltrafilter G ℱ) : IsRUltrafilter G (actRFilter g ℱ) := by
  refine ⟨actRFilter_isRFilter g hℱ.1, fun 𝒢 h𝒢 hsub => ?_⟩
  have h1 : ℱ ⊆ actRFilter g⁻¹ 𝒢 := by
    intro U hU
    have hmem : (g : X ≃ₜ X) '' U ∈ 𝒢 := hsub ((image_mem_actRFilter_iff g ℱ U).mpr hU)
    change ((g⁻¹⁻¹ : G) : X ≃ₜ X) '' U ∈ 𝒢
    simpa using hmem
  have heq : actRFilter g⁻¹ 𝒢 = ℱ := hℱ.2 (actRFilter g⁻¹ 𝒢) (actRFilter_isRFilter g⁻¹ h𝒢) h1
  ext W
  constructor
  · intro hW
    have : ((g⁻¹ : G) : X ≃ₜ X) '' W ∈ actRFilter g⁻¹ 𝒢 :=
      (image_mem_actRFilter_iff g⁻¹ 𝒢 W).mpr hW
    rwa [heq] at this
  · exact fun hW => hsub hW

/-- Convergence of an ultrafilter `ℱ` on `RPoset G` to a point `p ∈ X`. -/
def ConvergesTo (G : Subgroup (X ≃ₜ X)) (ℱ : Set (Set X)) (p : X) : Prop :=
  ∀ U ∈ RPoset G, p ∈ U → U ∈ ℱ

/-- `ℱ` converges to some point inside `U`. -/
def ConvergesToSet (G : Subgroup (X ≃ₜ X)) (ℱ : Set (Set X)) (U : Set X) : Prop :=
  ∃ p ∈ U, ConvergesTo G ℱ p

/-- **BEM Proposition 3.3(1)**: Every `RUltrafilter` converges to at most one point. -/
lemma convergesTo_unique [LocallyCompactSpace X] [T2Space X]
    {G : Subgroup (X ≃ₜ X)} (hG : IsLocallyDense G) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {ℱ : Set (Set X)} (hℱ : IsRUltrafilter G ℱ) {p q : X}
    (hp : ConvergesTo G ℱ p) (hq : ConvergesTo G ℱ q) : p = q := by
  by_contra hne
  obtain ⟨A, B, hAo, hBo, hpA, hqB, hAB⟩ := t2_separation hne
  obtain ⟨U, hUR, hpU, hUA⟩ := exists_mem_RPoset_subset hG hX hAo hpA
  obtain ⟨V, hVR, hqV, hVB⟩ := exists_mem_RPoset_subset hG hX hBo hqB
  have hUV : U ∩ V ∈ ℱ := hℱ.1.2.2.2 U (hp U hUR hpU) V (hq V hVR hqV)
  obtain ⟨x, hxU, hxV⟩ := (hℱ.1.1 hUV).1
  exact hAB.le_bot ⟨hUA hxU, hVB hxV⟩

/-- **BEM Proposition 3.3(2)**: Every point `p ∈ X` has a convergent `RUltrafilter`. -/
lemma exists_rUltrafilter_convergesTo [LocallyCompactSpace X] [T2Space X]
    {G : Subgroup (X ≃ₜ X)} (hG : IsLocallyDense G) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (p : X) : ∃ ℱ : Set (Set X), IsRUltrafilter G ℱ ∧ ConvergesTo G ℱ p := by
  let ℬp := {U : Set X | U ∈ RPoset G ∧ p ∈ U}
  have hℬp : IsRFilter G ℬp := by
    refine ⟨fun _ h => h.1, ?_, ?_, ?_⟩
    · obtain ⟨U, hUR, hpU, _⟩ := exists_mem_RPoset_subset hG hX isOpen_univ (mem_univ p)
      exact ⟨U, hUR, hpU⟩
    · rintro U ⟨_, hpU⟩ V hVR hUV
      exact ⟨hVR, hUV hpU⟩
    · rintro U ⟨hUR, hpU⟩ V ⟨hVR, hpV⟩
      exact ⟨RPoset_inter_mem hUR hVR ⟨p, hpU, hpV⟩, hpU, hpV⟩
  obtain ⟨ℱ, hℱ, hsub⟩ := exists_rUltrafilter_of_rFilter hℬp
  exact ⟨ℱ, hℱ, fun U hUR hpU => hsub ⟨hUR, hpU⟩⟩

/-- **BEM Proposition 3.4(1)**: `ℱ` converges to `p` iff `p ∈ ⋂_{U ∈ ℱ} closure U`. -/
lemma convergesTo_iff_mem_closure [LocallyCompactSpace X] [T2Space X]
    {G : Subgroup (X ≃ₜ X)} (hG : IsLocallyDense G) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {ℱ : Set (Set X)} (hℱ : IsRUltrafilter G ℱ) (p : X) :
    ConvergesTo G ℱ p ↔ ∀ U ∈ ℱ, p ∈ closure U := by
  constructor
  · intro hconv U hU
    rw [mem_closure_iff]
    intro O hOo hpO
    obtain ⟨V, hVR, hpV, hVO⟩ := exists_mem_RPoset_subset hG hX hOo hpO
    have hUV : U ∩ V ∈ ℱ := hℱ.1.2.2.2 U hU V (hconv V hVR hpV)
    obtain ⟨x, hxU, hxV⟩ := (hℱ.1.1 hUV).1
    exact ⟨x, hVO hxV, hxU⟩
  · intro hcl V hVR hpV
    apply mem_rUltrafilter_of_inter_nonempty hℱ hVR
    intro U hU
    have h := mem_closure_iff.mp (hcl U hU) V (isOpen_of_mem_RPoset hVR) hpV
    exact h.mono fun _ hx => ⟨hx.2, hx.1⟩

lemma convergesTo_actRFilter {G : Subgroup (X ≃ₜ X)} (g : G) {ℱ : Set (Set X)} {p : X}
    (hconv : ConvergesTo G ℱ p) :
    ConvergesTo G (actRFilter g ℱ) ((g : X ≃ₜ X) p) := by
  intro W hWR hgpW
  have hp : p ∈ ((g⁻¹ : G) : X ≃ₜ X) '' W :=
    ⟨(g : X ≃ₜ X) p, hgpW, by simp⟩
  exact hconv _ (RPoset_image_mem g⁻¹ hWR) hp

/-- **BEM Proposition 3.5**: Purely algebraic characterization of `ConvergesToSet G ℱ U`
for `U ∈ RPoset G` and an `RUltrafilter` `ℱ`. -/
theorem convergesToSet_iff [LocallyCompactSpace X] [T2Space X]
    {G : Subgroup (X ≃ₜ X)} (hG : IsLocallyDense G) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {ℱ : Set (Set X)} (hℱ : IsRUltrafilter G ℱ) {U : Set X} (hUR : U ∈ RPoset G) :
    ConvergesToSet G ℱ U ↔
      ∃ V ∈ RPoset G, V ⊆ U ∧ ∀ W ∈ RPoset G, W ⊆ V → ∃ g ∈ rigidStab G U, W ∈ actRFilter g ℱ := by
  constructor
  · rintro ⟨p, hpU, hconv⟩
    have hUo : IsOpen U := isOpen_of_mem_RPoset hUR
    let O := {y : X | ∃ g ∈ G, (∀ x ∉ U, g x = x) ∧ g p = y}
    have hp_int : p ∈ U ∩ interior (closure O) := ⟨hpU, hG U hUo p hpU⟩
    obtain ⟨V, hVR, hpV, hVsub⟩ :=
      exists_mem_RPoset_subset hG hX (hUo.inter isOpen_interior) hp_int
    refine ⟨V, hVR, hVsub.trans inter_subset_left, fun W hWR hWV => ?_⟩
    obtain ⟨q, hqW⟩ := hWR.1
    have hqcl : q ∈ closure O := interior_subset (hVsub (hWV hqW)).2
    obtain ⟨y, hyW, hyO⟩ := mem_closure_iff.mp hqcl W (isOpen_of_mem_RPoset hWR) hqW
    obtain ⟨g, hgG, hgsupp, rfl⟩ := hyO
    let g' : G := ⟨g, hgG⟩
    exact ⟨g', hgsupp, convergesTo_actRFilter g' hconv W hWR hyW⟩
  · rintro ⟨V, hVR, hVU, horb⟩
    obtain ⟨x, hxV⟩ := hVR.1
    obtain ⟨W, hWR, _, hWclV, hWcomp⟩ :=
      exists_mem_RPoset_compact_closure hG hX (isOpen_of_mem_RPoset hVR) hxV
    have hWV : W ⊆ V := subset_closure.trans hWclV
    obtain ⟨g, hgU, hgW⟩ := horb W hWR hWV
    let A₀ : Set X := ((g⁻¹ : G) : X ≃ₜ X) '' W
    have hA₀ℱ : A₀ ∈ ℱ := hgW
    have hA₀comp : IsCompact (closure A₀) := by
      have : closure A₀ = ((g⁻¹ : G) : X ≃ₜ X) '' closure W :=
        (((g⁻¹ : G) : X ≃ₜ X).image_closure W).symm
      rw [this]
      exact hWcomp.image ((g⁻¹ : G) : X ≃ₜ X).continuous
    have : Nonempty ℱ :=
      let ⟨A₁, hA₁⟩ := hℱ.1.2.1
      ⟨⟨A₁, hA₁⟩⟩
    have hne_inter : (closure A₀ ∩ ⋂ A ∈ ℱ, closure A).Nonempty := by
      have h1 : (⋂ A : ℱ, closure A₀ ∩ closure (A : Set X)).Nonempty := by
        apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        · intro A B
          refine ⟨⟨(A : Set X) ∩ (B : Set X), hℱ.1.2.2.2 A A.2 B B.2⟩, ?_, ?_⟩
          · exact inter_subset_inter_right _ (closure_mono inter_subset_left)
          · exact inter_subset_inter_right _ (closure_mono inter_subset_right)
        · intro A
          have hmem := hℱ.1.2.2.2 A₀ hA₀ℱ A A.2
          exact (hℱ.1.1 hmem).1.mono fun z hz => ⟨subset_closure hz.1, subset_closure hz.2⟩
        · intro A
          exact hA₀comp.of_isClosed_subset (isClosed_closure.inter isClosed_closure) inter_subset_left
        · intro A
          exact isClosed_closure.inter isClosed_closure
      obtain ⟨q, hq⟩ := h1
      simp only [mem_iInter, mem_inter_iff] at hq
      obtain ⟨A₁, hA₁⟩ := hℱ.1.2.1
      exact ⟨q, (hq ⟨A₁, hA₁⟩).1, mem_iInter₂.mpr fun A hA => (hq ⟨A, hA⟩).2⟩
    obtain ⟨q, hqA₀, hqall⟩ := hne_inter
    have hconv : ConvergesTo G ℱ q :=
      (convergesTo_iff_mem_closure hG hX hℱ q).mpr (fun A hA => mem_iInter₂.mp hqall A hA)
    have hgq_cl : (g : X ≃ₜ X) q ∈ closure W := by
      have hcl_eq : closure A₀ = ((g⁻¹ : G) : X ≃ₜ X) '' closure W :=
        (((g⁻¹ : G) : X ≃ₜ X).image_closure W).symm
      rw [hcl_eq] at hqA₀
      obtain ⟨w, hw, hgw⟩ := hqA₀
      have : (g : X ≃ₜ X) q = w := by
        rw [← hgw]; exact (g : X ≃ₜ X).apply_symm_apply w
      rwa [this]
    have hgqU : (g : X ≃ₜ X) q ∈ U := hVU (hWclV hgq_cl)
    have hqU : q ∈ U := (rigidStab_apply_mem_iff hgU q).mp hgqU
    exact ⟨q, hqU, hconv⟩

end Ultrafilters

/-! ### Section 8: Transporting Ultrafilters and Reconstructing `ψ : X ≃ₜ Y` -/

section FilterTransport

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]

/-- Push forward an `RFilter`/`RUltrafilter` on `RPoset G` along `posetMap Φ`. -/
noncomputable def mapRFilter {G : Subgroup (X ≃ₜ X)} {H : Subgroup (Y ≃ₜ Y)}
    (Φ : G ≃* H) (ℱ : Set (Set X)) : Set (Set Y) :=
  {V : Set Y | V ∈ RPoset H ∧ posetMap Φ.symm V ∈ ℱ}

lemma mem_mapRFilter_iff {G : Subgroup (X ≃ₜ X)} {H : Subgroup (Y ≃ₜ Y)}
    (hG : IsLocallyDense G) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hH : IsLocallyDense H) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    (Φ : G ≃* H) (ℱ : Set (Set X)) {U : Set X} (hU : U ∈ RPoset G) :
    posetMap Φ U ∈ mapRFilter Φ ℱ ↔ U ∈ ℱ := by
  simp only [mapRFilter, mem_ofPred_eq, posetMap_symm_apply hG hX hH hY Φ hU]
  exact and_iff_right (posetMap_mem_RPoset hG hX hH hY Φ hU)

lemma mapRFilter_isRFilter {G : Subgroup (X ≃ₜ X)} {H : Subgroup (Y ≃ₜ Y)}
    (hG : IsLocallyDense G) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hH : IsLocallyDense H) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    (Φ : G ≃* H) {ℱ : Set (Set X)} (hℱ : IsRFilter G ℱ) :
    IsRFilter H (mapRFilter Φ ℱ) := by
  refine ⟨fun _ h => h.1, ?_, ?_, ?_⟩
  · obtain ⟨U, hU⟩ := hℱ.2.1
    exact ⟨posetMap Φ U, (mem_mapRFilter_iff hG hX hH hY Φ ℱ (hℱ.1 hU)).mpr hU⟩
  · rintro V ⟨hVR, hVℱ⟩ W hWR hVW
    refine ⟨hWR, hℱ.2.2.1 _ hVℱ _ (posetMap_mem_RPoset hH hY hG hX Φ.symm hWR) ?_⟩
    exact (posetMap_mono_iff hH hY hG hX Φ.symm hVR hWR).mpr hVW
  · rintro V₁ ⟨hV₁R, hV₁ℱ⟩ V₂ ⟨hV₂R, hV₂ℱ⟩
    have hU₁₂ : posetMap Φ.symm V₁ ∩ posetMap Φ.symm V₂ ∈ ℱ :=
      hℱ.2.2.2 _ hV₁ℱ _ hV₂ℱ
    have hU₁₂R : posetMap Φ.symm V₁ ∩ posetMap Φ.symm V₂ ∈ RPoset G := hℱ.1 hU₁₂
    have hΦU₁₂R := posetMap_mem_RPoset hG hX hH hY Φ hU₁₂R
    have hsub1 : posetMap Φ (posetMap Φ.symm V₁ ∩ posetMap Φ.symm V₂) ⊆ V₁ := by
      have h := (posetMap_mono_iff hG hX hH hY Φ hU₁₂R
        (posetMap_mem_RPoset hH hY hG hX Φ.symm hV₁R)).mpr inter_subset_left
      rwa [posetMap_apply_symm hG hX hH hY Φ hV₁R] at h
    have hsub2 : posetMap Φ (posetMap Φ.symm V₁ ∩ posetMap Φ.symm V₂) ⊆ V₂ := by
      have h := (posetMap_mono_iff hG hX hH hY Φ hU₁₂R
        (posetMap_mem_RPoset hH hY hG hX Φ.symm hV₂R)).mpr inter_subset_right
      rwa [posetMap_apply_symm hG hX hH hY Φ hV₂R] at h
    have hne : (V₁ ∩ V₂).Nonempty := hΦU₁₂R.1.mono (subset_inter hsub1 hsub2)
    have hV₁₂R : V₁ ∩ V₂ ∈ RPoset H := RPoset_inter_mem hV₁R hV₂R hne
    have hsub : posetMap Φ.symm V₁ ∩ posetMap Φ.symm V₂ ⊆ posetMap Φ.symm (V₁ ∩ V₂) := by
      rw [← posetMap_mono_iff hG hX hH hY Φ hU₁₂R (posetMap_mem_RPoset hH hY hG hX Φ.symm hV₁₂R),
          posetMap_apply_symm hG hX hH hY Φ hV₁₂R]
      exact subset_inter hsub1 hsub2
    exact ⟨hV₁₂R, hℱ.2.2.1 _ hU₁₂ _ (posetMap_mem_RPoset hH hY hG hX Φ.symm hV₁₂R) hsub⟩

lemma mapRFilter_symm_apply {G : Subgroup (X ≃ₜ X)} {H : Subgroup (Y ≃ₜ Y)}
    (hG : IsLocallyDense G) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hH : IsLocallyDense H) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    (Φ : G ≃* H) {ℱ : Set (Set X)} (hℱ : ℱ ⊆ RPoset G) :
    mapRFilter Φ.symm (mapRFilter Φ ℱ) = ℱ := by
  ext U
  simp only [mapRFilter, mem_ofPred_eq, MulEquiv.symm_symm]
  constructor
  · rintro ⟨hUR, _, hUℱ⟩
    rwa [posetMap_symm_apply hG hX hH hY Φ hUR] at hUℱ
  · intro hUℱ
    have hUR := hℱ hUℱ
    refine ⟨hUR, posetMap_mem_RPoset hG hX hH hY Φ hUR, ?_⟩
    rwa [posetMap_symm_apply hG hX hH hY Φ hUR]

lemma mapRFilter_apply_symm {G : Subgroup (X ≃ₜ X)} {H : Subgroup (Y ≃ₜ Y)}
    (hG : IsLocallyDense G) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hH : IsLocallyDense H) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    (Φ : G ≃* H) {𝒢 : Set (Set Y)} (h𝒢 : 𝒢 ⊆ RPoset H) :
    mapRFilter Φ (mapRFilter Φ.symm 𝒢) = 𝒢 := by
  have := mapRFilter_symm_apply hH hY hG hX Φ.symm h𝒢
  simpa using this

lemma mapRFilter_isRUltrafilter {G : Subgroup (X ≃ₜ X)} {H : Subgroup (Y ≃ₜ Y)}
    (hG : IsLocallyDense G) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hH : IsLocallyDense H) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    (Φ : G ≃* H) {ℱ : Set (Set X)} (hℱ : IsRUltrafilter G ℱ) :
    IsRUltrafilter H (mapRFilter Φ ℱ) := by
  refine ⟨mapRFilter_isRFilter hG hX hH hY Φ hℱ.1, fun 𝒢 h𝒢 hsub => ?_⟩
  have h1 : ℱ ⊆ mapRFilter Φ.symm 𝒢 := by
    rw [← mapRFilter_symm_apply hG hX hH hY Φ hℱ.1.1]
    exact fun U ⟨hUR, hmem⟩ => ⟨hUR, hsub hmem⟩
  have heq := hℱ.2 _ (mapRFilter_isRFilter hH hY hG hX Φ.symm h𝒢) h1
  rw [← mapRFilter_apply_symm hG hX hH hY Φ h𝒢.1, heq]

lemma mapRFilter_actRFilter {G : Subgroup (X ≃ₜ X)} {H : Subgroup (Y ≃ₜ Y)}
    (hG : IsLocallyDense G) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hH : IsLocallyDense H) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    (Φ : G ≃* H) (g : G) (ℱ : Set (Set X)) :
    mapRFilter Φ (actRFilter g ℱ) = actRFilter (Φ g) (mapRFilter Φ ℱ) := by
  ext V
  simp only [mapRFilter, actRFilter, mem_ofPred_eq]
  constructor
  · rintro ⟨hVR, hmem⟩
    refine ⟨RPoset_image_mem (Φ g)⁻¹ hVR, ?_⟩
    have h1 := posetMap_image hH hY hG hX Φ.symm (Φ g)⁻¹ hVR
    have h2 : Φ.symm (Φ g)⁻¹ = g⁻¹ := by simp [map_inv]
    rw [h2] at h1
    rwa [h1]
  · rintro ⟨hVR', hmem⟩
    have hVR : V ∈ RPoset H := by
      have := RPoset_image_mem (Φ g) hVR'
      have heq : ((Φ g : H) : Y ≃ₜ Y) '' ((((Φ g)⁻¹ : H) : Y ≃ₜ Y) '' V) = V := by
        ext y; simp only [mem_image]
        exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
               fun hy => ⟨((Φ g : H) : Y ≃ₜ Y).symm y, ⟨y, hy, rfl⟩, by simp⟩⟩
      rwa [heq] at this
    refine ⟨hVR, ?_⟩
    have h1 := posetMap_image hH hY hG hX Φ.symm (Φ g)⁻¹ hVR
    have h2 : Φ.symm (Φ g)⁻¹ = g⁻¹ := by simp [map_inv]
    rw [h2] at h1
    rwa [← h1]

end FilterTransport

section Reconstruction

variable {X Y : Type*}
  [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]

/-- Convergence to a basic set is preserved by `mapRFilter Φ`. -/
lemma convergesToSet_mapRFilter_iff {G : Subgroup (X ≃ₜ X)} {H : Subgroup (Y ≃ₜ Y)}
    (hG : IsLocallyDense G) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hH : IsLocallyDense H) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    (Φ : G ≃* H) {ℱ : Set (Set X)} (hℱ : IsRUltrafilter G ℱ) {U : Set X} (hUR : U ∈ RPoset G) :
    ConvergesToSet H (mapRFilter Φ ℱ) (posetMap Φ U) ↔ ConvergesToSet G ℱ U := by
  have hΦℱ := mapRFilter_isRUltrafilter hG hX hH hY Φ hℱ
  have hΦU := posetMap_mem_RPoset hG hX hH hY Φ hUR
  rw [convergesToSet_iff hH hY hΦℱ hΦU, convergesToSet_iff hG hX hℱ hUR]
  constructor
  · rintro ⟨V', hV'R, hV'U, horb⟩
    refine ⟨posetMap Φ.symm V', posetMap_mem_RPoset hH hY hG hX Φ.symm hV'R, ?_, ?_⟩
    · rw [← posetMap_mono_iff hG hX hH hY Φ
        (posetMap_mem_RPoset hH hY hG hX Φ.symm hV'R) hUR,
        posetMap_apply_symm hG hX hH hY Φ hV'R]
      exact hV'U
    · intro W hWR hWV
      have hΦWR := posetMap_mem_RPoset hG hX hH hY Φ hWR
      have hΦWV : posetMap Φ W ⊆ V' := by
        have h := (posetMap_mono_iff hG hX hH hY Φ hWR
          (posetMap_mem_RPoset hH hY hG hX Φ.symm hV'R)).mpr hWV
        rwa [posetMap_apply_symm hG hX hH hY Φ hV'R] at h
      obtain ⟨h, hhU, hmem⟩ := horb (posetMap Φ W) hΦWR hΦWV
      refine ⟨Φ.symm h, ?_, ?_⟩
      · rw [← mem_rigidStab_posetMap_iff hG hX hH hY Φ hUR]
        simpa using hhU
      · have hact := mapRFilter_actRFilter hG hX hH hY Φ (Φ.symm h) ℱ
        rw [Φ.apply_symm_apply] at hact
        rw [← hact] at hmem
        exact (mem_mapRFilter_iff hG hX hH hY Φ (actRFilter (Φ.symm h) ℱ) hWR).mp hmem
  · rintro ⟨V, hVR, hVU, horb⟩
    refine ⟨posetMap Φ V, posetMap_mem_RPoset hG hX hH hY Φ hVR,
      (posetMap_mono_iff hG hX hH hY Φ hVR hUR).mpr hVU, ?_⟩
    intro W' hW'R hW'V
    have hWR := posetMap_mem_RPoset hH hY hG hX Φ.symm hW'R
    have hWV : posetMap Φ.symm W' ⊆ V := by
      rw [← posetMap_mono_iff hG hX hH hY Φ hWR hVR,
          posetMap_apply_symm hG hX hH hY Φ hW'R]
      exact hW'V
    obtain ⟨g, hgU, hmem⟩ := horb (posetMap Φ.symm W') hWR hWV
    refine ⟨Φ g, (mem_rigidStab_posetMap_iff hG hX hH hY Φ hUR g).mpr hgU, ?_⟩
    rw [← mapRFilter_actRFilter hG hX hH hY Φ g ℱ]
    exact ⟨hW'R, hmem⟩

/-- For any `x ∈ X`, `mapRFilter Φ ℱ` converges to a unique point `y ∈ Y` independent of `ℱ`. -/
lemma exists_limit_mapRFilter {G : Subgroup (X ≃ₜ X)} {H : Subgroup (Y ≃ₜ Y)}
    (hG : IsLocallyDense G) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hH : IsLocallyDense H) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    (Φ : G ≃* H) (x : X) :
    ∃ y : Y, ∀ ℱ : Set (Set X), IsRUltrafilter G ℱ → ConvergesTo G ℱ x →
      ConvergesTo H (mapRFilter Φ ℱ) y := by
  obtain ⟨ℱ₀, hℱ₀, hconv₀⟩ := exists_rUltrafilter_convergesTo hG hX x
  obtain ⟨U₀, hU₀R, hxU₀, _⟩ := exists_mem_RPoset_subset hG hX isOpen_univ (mem_univ x)
  have hset₀ : ConvergesToSet H (mapRFilter Φ ℱ₀) (posetMap Φ U₀) :=
    (convergesToSet_mapRFilter_iff hG hX hH hY Φ hℱ₀ hU₀R).mpr ⟨x, hxU₀, hconv₀⟩
  obtain ⟨y₀, _, hy₀conv⟩ := hset₀
  refine ⟨y₀, fun ℱ hℱ hconv => ?_⟩
  have hset : ConvergesToSet H (mapRFilter Φ ℱ) (posetMap Φ U₀) :=
    (convergesToSet_mapRFilter_iff hG hX hH hY Φ hℱ hU₀R).mpr ⟨x, hxU₀, hconv⟩
  obtain ⟨y, _, hyconv⟩ := hset
  suffices h : y = y₀ by rwa [← h]
  by_contra hne
  obtain ⟨A, B, hAo, hBo, hyA, hy₀B, hAB⟩ := t2_separation hne
  obtain ⟨V₁, hV₁R, hyV₁, hV₁A⟩ := exists_mem_RPoset_subset hH hY hAo hyA
  obtain ⟨V₂, hV₂R, hy₀V₂, hV₂B⟩ := exists_mem_RPoset_subset hH hY hBo hy₀B
  have hU₁R := posetMap_mem_RPoset hH hY hG hX Φ.symm hV₁R
  have hU₂R := posetMap_mem_RPoset hH hY hG hX Φ.symm hV₂R
  have hset1 : ConvergesToSet G ℱ (posetMap Φ.symm V₁) := by
    rw [← convergesToSet_mapRFilter_iff hG hX hH hY Φ hℱ hU₁R,
        posetMap_apply_symm hG hX hH hY Φ hV₁R]
    exact ⟨y, hyV₁, hyconv⟩
  have hset2 : ConvergesToSet G ℱ₀ (posetMap Φ.symm V₂) := by
    rw [← convergesToSet_mapRFilter_iff hG hX hH hY Φ hℱ₀ hU₂R,
        posetMap_apply_symm hG hX hH hY Φ hV₂R]
    exact ⟨y₀, hy₀V₂, hy₀conv⟩
  obtain ⟨x₁, hx₁U₁, hconv₁⟩ := hset1
  obtain ⟨x₂, hx₂U₂, hconv₂⟩ := hset2
  have hx₁ : x₁ = x := convergesTo_unique hG hX hℱ hconv₁ hconv
  have hx₂ : x₂ = x := convergesTo_unique hG hX hℱ₀ hconv₂ hconv₀
  have hU₁₂R : posetMap Φ.symm V₁ ∩ posetMap Φ.symm V₂ ∈ RPoset G :=
    RPoset_inter_mem hU₁R hU₂R ⟨x, hx₁ ▸ hx₁U₁, hx₂ ▸ hx₂U₂⟩
  have hΦU₁₂R := posetMap_mem_RPoset hG hX hH hY Φ hU₁₂R
  obtain ⟨z, hz⟩ := hΦU₁₂R.1
  have hz1 : z ∈ V₁ := by
    have h := ((posetMap_mono_iff hG hX hH hY Φ hU₁₂R hU₁R).mpr inter_subset_left) hz
    rwa [posetMap_apply_symm hG hX hH hY Φ hV₁R] at h
  have hz2 : z ∈ V₂ := by
    have h := ((posetMap_mono_iff hG hX hH hY Φ hU₁₂R hU₂R).mpr inter_subset_right) hz
    rwa [posetMap_apply_symm hG hX hH hY Φ hV₂R] at h
  exact hAB.le_bot ⟨hV₁A hz1, hV₂B hz2⟩

/-- **Rubin's Reconstruction Theorem** (Belk–Elliott–Matucci 2025, Theorem 1.1):
Given locally dense subgroups `G ≤ Homeo(X)` and `H ≤ Homeo(Y)` on locally compact Hausdorff
spaces without isolated points, every group isomorphism `Φ : G ≃* H` is induced by a
homeomorphism `ψ : X ≃ₜ Y`. -/
theorem rubin_reconstruction
    {G : Subgroup (X ≃ₜ X)} {H : Subgroup (Y ≃ₜ Y)}
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    (hG : IsLocallyDense G) (hH : IsLocallyDense H)
    (Φ : G ≃* H) :
    ∃ ψ : X ≃ₜ Y, ∀ (g : G) (x : X), ((Φ g : H) : Y ≃ₜ Y) (ψ x) = ψ ((g : X ≃ₜ X) x) := by
  let f : X → Y := fun x => (exists_limit_mapRFilter hG hX hH hY Φ x).choose
  have hf : ∀ (x : X) (ℱ : Set (Set X)), IsRUltrafilter G ℱ → ConvergesTo G ℱ x →
      ConvergesTo H (mapRFilter Φ ℱ) (f x) :=
    fun x => (exists_limit_mapRFilter hG hX hH hY Φ x).choose_spec
  let f' : Y → X := fun y => (exists_limit_mapRFilter hH hY hG hX Φ.symm y).choose
  have hf' : ∀ (y : Y) (𝒢 : Set (Set Y)), IsRUltrafilter H 𝒢 → ConvergesTo H 𝒢 y →
      ConvergesTo G (mapRFilter Φ.symm 𝒢) (f' y) :=
    fun y => (exists_limit_mapRFilter hH hY hG hX Φ.symm y).choose_spec
  have hleft : Function.LeftInverse f' f := by
    intro x
    obtain ⟨ℱ, hℱ, hconv⟩ := exists_rUltrafilter_convergesTo hG hX x
    have h1 := hf x ℱ hℱ hconv
    have h2 := hf' (f x) (mapRFilter Φ ℱ) (mapRFilter_isRUltrafilter hG hX hH hY Φ hℱ) h1
    rw [mapRFilter_symm_apply hG hX hH hY Φ hℱ.1.1] at h2
    exact convergesTo_unique hG hX hℱ h2 hconv
  have hright : Function.RightInverse f' f := by
    intro y
    obtain ⟨𝒢, h𝒢, hconv⟩ := exists_rUltrafilter_convergesTo hH hY y
    have h1 := hf' y 𝒢 h𝒢 hconv
    have h2 := hf (f' y) (mapRFilter Φ.symm 𝒢) (mapRFilter_isRUltrafilter hH hY hG hX Φ.symm h𝒢) h1
    rw [mapRFilter_apply_symm hG hX hH hY Φ h𝒢.1.1] at h2
    exact convergesTo_unique hH hY h𝒢 h2 hconv
  have hmem_f : ∀ (x : X) {U : Set X}, U ∈ RPoset G → (f x ∈ posetMap Φ U ↔ x ∈ U) := by
    intro x U hUR
    obtain ⟨ℱ, hℱ, hconv⟩ := exists_rUltrafilter_convergesTo hG hX x
    have hΦℱ := mapRFilter_isRUltrafilter hG hX hH hY Φ hℱ
    have hconv' := hf x ℱ hℱ hconv
    constructor
    · intro hfx
      have hset : ConvergesToSet G ℱ U :=
        (convergesToSet_mapRFilter_iff hG hX hH hY Φ hℱ hUR).mp ⟨f x, hfx, hconv'⟩
      obtain ⟨x', hx'U, hconv''⟩ := hset
      rwa [← convergesTo_unique hG hX hℱ hconv'' hconv]
    · intro hxU
      have hset : ConvergesToSet H (mapRFilter Φ ℱ) (posetMap Φ U) :=
        (convergesToSet_mapRFilter_iff hG hX hH hY Φ hℱ hUR).mpr ⟨x, hxU, hconv⟩
      obtain ⟨y', hy'U, hconv''⟩ := hset
      rwa [← convergesTo_unique hH hY hΦℱ hconv'' hconv']
  have hcont_f : Continuous f := by
    rw [continuous_def]
    intro O hOo
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨V, hVR, hfxV, hVO⟩ := exists_mem_RPoset_subset hH hY hOo hx
    have hUR := posetMap_mem_RPoset hH hY hG hX Φ.symm hVR
    refine ⟨posetMap Φ.symm V, ?_, isOpen_of_mem_RPoset hUR, ?_⟩
    · intro z hz
      have hfz : f z ∈ posetMap Φ (posetMap Φ.symm V) := (hmem_f z hUR).mpr hz
      rw [posetMap_apply_symm hG hX hH hY Φ hVR] at hfz
      exact hVO hfz
    · rw [← hmem_f x hUR, posetMap_apply_symm hG hX hH hY Φ hVR]
      exact hfxV
  have hcont_f' : Continuous f' := by
    rw [continuous_def]
    intro O hOo
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨U, hUR, hf'yU, hUO⟩ := exists_mem_RPoset_subset hG hX hOo hy
    have hVR := posetMap_mem_RPoset hG hX hH hY Φ hUR
    refine ⟨posetMap Φ U, ?_, isOpen_of_mem_RPoset hVR, ?_⟩
    · intro z hz
      have hfz : f (f' z) ∈ posetMap Φ U := by rwa [hright z]
      exact hUO ((hmem_f (f' z) hUR).mp hfz)
    · have hfz : f (f' y) ∈ posetMap Φ U := (hmem_f (f' y) hUR).mpr hf'yU
      rwa [hright y] at hfz
  refine ⟨⟨⟨f, f', hleft, hright⟩, hcont_f, hcont_f'⟩, fun g x => ?_⟩
  obtain ⟨ℱ, hℱ, hconv⟩ := exists_rUltrafilter_convergesTo hG hX x
  have h1 : ConvergesTo H (mapRFilter Φ (actRFilter g ℱ)) (f ((g : X ≃ₜ X) x)) :=
    hf ((g : X ≃ₜ X) x) (actRFilter g ℱ) (actRFilter_isRUltrafilter g hℱ)
      (convergesTo_actRFilter g hconv)
  have h2 : ConvergesTo H (actRFilter (Φ g) (mapRFilter Φ ℱ)) (((Φ g : H) : Y ≃ₜ Y) (f x)) :=
    convergesTo_actRFilter (Φ g) (hf x ℱ hℱ hconv)
  rw [mapRFilter_actRFilter hG hX hH hY Φ g ℱ] at h1
  exact convergesTo_unique hH hY
    (actRFilter_isRUltrafilter (Φ g) (mapRFilter_isRUltrafilter hG hX hH hY Φ hℱ)) h2 h1

end Reconstruction

end ScottishBook166
