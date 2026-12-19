import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Exact.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Regular

/-!
# Alexander–Spanier Cohomology over `ZMod 2`

This file constructs Alexander–Spanier cohomology `AS_Cohom` and relative Alexander–Spanier
cohomology `AS_RelCohom` over `ZMod 2` from first principles on top of Mathlib, and proves:

1. Exactness and functoriality of the long exact sequence of a pair `(X, A)` (for arbitrary `A ⊆ X`).
2. Vanishing in positive degrees on spaces whose open covers admit finite pairwise-disjoint clopen
   refinements (`AS_cohom_zero_of_zero_dim`).
3. Strong excision for compact Hausdorff pairs (`AS_strong_excision`, Spanier Theorem 6.6.5),
   proved via neighborhood retractions, a simplicial prism homotopy, tautness, and a
   cochain-level excision isomorphism on open neighborhoods.
-/

namespace ScottishBook166

open scoped BigOperators

/-! ### Section 1: General `ZMod 2` Cochain Complexes and Long Exact Sequence -/

section CochainComplexZ2

/-- A cochain complex of `ZMod 2`-vector spaces indexed by `ℕ`. -/
structure CochainComplexZ2 where
  C : ℕ → Type*
  [addCommGroup : ∀ k, AddCommGroup (C k)]
  [module : ∀ k, Module (ZMod 2) (C k)]
  d : ∀ k, C k →ₗ[ZMod 2] C (k + 1)
  d_comp : ∀ k (x : C k), d (k + 1) (d k x) = 0

attribute [instance] CochainComplexZ2.addCommGroup CochainComplexZ2.module

namespace CochainComplexZ2

/-- The submodule of `k`-cocycles `ker (d k)`. -/
def cocycles (K : CochainComplexZ2) (k : ℕ) : Submodule (ZMod 2) (K.C k) :=
  LinearMap.ker (K.d k)

/-- The submodule of `k`-coboundaries inside `cocycles K k`. -/
def coboundaries (K : CochainComplexZ2) : ∀ k, Submodule (ZMod 2) (K.cocycles k)
  | 0 => ⊥
  | n + 1 => Submodule.comap (K.cocycles (n + 1)).subtype (LinearMap.range (K.d n))

/-- The `k`-th cohomology group of `K`, as a `ZMod 2`-module. -/
abbrev cohomology (K : CochainComplexZ2) (k : ℕ) :=
  K.cocycles k ⧸ K.coboundaries k

/-- Construct a cohomology class from a cocycle. -/
def mkClass (K : CochainComplexZ2) (k : ℕ) (x : K.C k) (hx : K.d k x = 0) : K.cohomology k :=
  Submodule.Quotient.mk ⟨x, hx⟩

lemma mkClass_eq_zero_iff_zero (K : CochainComplexZ2) (x : K.C 0) (hx : K.d 0 x = 0) :
    K.mkClass 0 x hx = 0 ↔ x = 0 := by
  rw [mkClass, Submodule.Quotient.mk_eq_zero]
  simp only [coboundaries, Submodule.mem_bot]
  exact Subtype.ext_iff

lemma mkClass_eq_zero_iff_succ (K : CochainComplexZ2) (n : ℕ) (x : K.C (n + 1))
    (hx : K.d (n + 1) x = 0) :
    K.mkClass (n + 1) x hx = 0 ↔ ∃ y : K.C n, K.d n y = x := by
  rw [mkClass, Submodule.Quotient.mk_eq_zero]
  simp [coboundaries]

/-- A morphism of `ZMod 2` cochain complexes. -/
structure Hom (K L : CochainComplexZ2) where
  f : ∀ k, K.C k →ₗ[ZMod 2] L.C k
  comm : ∀ k (x : K.C k), L.d k (f k x) = f (k + 1) (K.d k x)

namespace Hom

/-- Identity morphism of cochain complexes. -/
def id (K : CochainComplexZ2) : Hom K K where
  f _ := LinearMap.id
  comm _ _ := rfl

/-- Composition of morphisms of cochain complexes. -/
def comp {K L M : CochainComplexZ2} (g : Hom L M) (h : Hom K L) : Hom K M where
  f k := (g.f k).comp (h.f k)
  comm k x := by simp [g.comm, h.comm]

/-- Induced map on cocycles. -/
def mapCocycles {K L : CochainComplexZ2} (φ : Hom K L) (k : ℕ) :
    K.cocycles k →ₗ[ZMod 2] L.cocycles k where
  toFun x := ⟨φ.f k x.1, by
    change L.d k (φ.f k x.1) = 0
    rw [φ.comm, LinearMap.mem_ker.mp x.2, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Induced map on cohomology. -/
def mapCohomology {K L : CochainComplexZ2} (φ : Hom K L) (k : ℕ) :
    K.cohomology k →ₗ[ZMod 2] L.cohomology k :=
  Submodule.mapQ (K.coboundaries k) (L.coboundaries k) (φ.mapCocycles k) (by
    cases k with
    | zero =>
      intro x hx
      simp only [coboundaries, Submodule.mem_bot] at hx
      simp [hx]
    | succ n =>
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      refine ⟨φ.f n y, ?_⟩
      change L.d n (φ.f n y) = φ.f (n + 1) x
      rw [φ.comm]
      exact congrArg (φ.f (n + 1)) hy)

@[simp]
lemma mapCohomology_mkClass {K L : CochainComplexZ2} (φ : Hom K L) (k : ℕ)
    (x : K.C k) (hx : K.d k x = 0) :
    φ.mapCohomology k (K.mkClass k x hx) =
      L.mkClass k (φ.f k x) (by rw [φ.comm, hx, map_zero]) := rfl

lemma mapCohomology_id (K : CochainComplexZ2) (k : ℕ) :
    (Hom.id K).mapCohomology k = LinearMap.id := by
  ext x
  rfl

lemma mapCohomology_comp {K L M : CochainComplexZ2} (g : Hom L M) (h : Hom K L) (k : ℕ) :
    (g.comp h).mapCohomology k = (g.mapCohomology k).comp (h.mapCohomology k) := by
  ext x
  rfl

/-- A cochain map that is bijective in every degree induces a bijection on cohomology. -/
lemma mapCohomology_bijective_of_bijective {K L : CochainComplexZ2} (φ : Hom K L)
    (hbij : ∀ k, Function.Bijective (φ.f k)) (k : ℕ) :
    Function.Bijective (φ.mapCohomology k) := by
  constructor
  · intro a b hab
    induction a using Submodule.Quotient.induction_on with | H a =>
    induction b using Submodule.Quotient.induction_on with | H b =>
    have hsub : φ.mapCohomology k (Submodule.Quotient.mk (a - b)) = 0 := by
      rw [Submodule.Quotient.mk_sub, map_sub, hab, sub_self]
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    change Submodule.Quotient.mk (⟨a, ha⟩ : K.cocycles k) = Submodule.Quotient.mk ⟨b, hb⟩
    rw [Submodule.Quotient.eq]
    cases k with
    | zero =>
      have h0 : φ.f 0 (a - b) = 0 :=
        (L.mkClass_eq_zero_iff_zero (φ.f 0 (a - b))
          (by rw [φ.comm, map_sub, LinearMap.mem_ker.mp ha, LinearMap.mem_ker.mp hb,
            sub_self, map_zero])).mp hsub
      have hab0 : a - b = 0 := (hbij 0).1 (by rw [h0, map_zero])
      exact Subtype.ext hab0
    | succ n =>
      obtain ⟨y, hy⟩ := (L.mkClass_eq_zero_iff_succ n (φ.f (n + 1) (a - b))
        (by rw [φ.comm, map_sub, LinearMap.mem_ker.mp ha, LinearMap.mem_ker.mp hb,
          sub_self, map_zero])).mp hsub
      obtain ⟨z, rfl⟩ := (hbij n).2 y
      refine ⟨z, ?_⟩
      apply (hbij (n + 1)).1
      change φ.f (n + 1) (K.d n z) = φ.f (n + 1) (a - b)
      rw [← φ.comm, hy]
  · intro b
    induction b using Submodule.Quotient.induction_on with | H b =>
    rcases b with ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := (hbij k).2 b
    have ha : K.d k a = 0 := by
      apply (hbij (k + 1)).1
      rw [← φ.comm, LinearMap.mem_ker.mp hb, map_zero]
    exact ⟨K.mkClass k a ha, rfl⟩

end Hom

/-- A short exact sequence `0 → A →ⁱ B →ᵖ C → 0` of `ZMod 2` cochain complexes. -/
structure ShortExact (A B C : CochainComplexZ2) where
  i : Hom A B
  p : Hom B C
  i_inj : ∀ k, Function.Injective (i.f k)
  p_surj : ∀ k, Function.Surjective (p.f k)
  exact_ip : ∀ k, Function.Exact (i.f k) (p.f k)

namespace ShortExact

variable {A B C : CochainComplexZ2}

/-- Given a cocycle `c ∈ C.cocycles k`, lift `c` to `b ∈ B.C k` and pull `d b` back to `A.C (k+1)`. -/
noncomputable def liftConnect (S : ShortExact A B C) (k : ℕ) (c : C.cocycles k) :
    A.cocycles (k + 1) := by
  let b : B.C k := Classical.choose (S.p_surj k c.1)
  have hb : S.p.f k b = c.1 := Classical.choose_spec (S.p_surj k c.1)
  have hdb_ker : S.p.f (k + 1) (B.d k b) = 0 := by
    rw [← S.p.comm, hb, LinearMap.mem_ker.mp c.2]
  have hdb_mem : B.d k b ∈ Set.range (S.i.f (k + 1)) := (S.exact_ip (k + 1) _).mp hdb_ker
  let a : A.C (k + 1) := Classical.choose hdb_mem
  have ha : S.i.f (k + 1) a = B.d k b := Classical.choose_spec hdb_mem
  have hda : A.d (k + 1) a = 0 := by
    apply S.i_inj (k + 2)
    rw [← S.i.comm, ha, B.d_comp, map_zero]
  exact ⟨a, hda⟩

lemma liftConnect_spec (S : ShortExact A B C) (k : ℕ) (c : C.cocycles k) :
    ∃ b : B.C k, S.p.f k b = c.1 ∧ S.i.f (k + 1) (S.liftConnect k c).1 = B.d k b := by
  let b : B.C k := Classical.choose (S.p_surj k c.1)
  have hb : S.p.f k b = c.1 := Classical.choose_spec (S.p_surj k c.1)
  have hdb_ker : S.p.f (k + 1) (B.d k b) = 0 := by
    rw [← S.p.comm, hb, LinearMap.mem_ker.mp c.2]
  have hdb_mem : B.d k b ∈ Set.range (S.i.f (k + 1)) := (S.exact_ip (k + 1) _).mp hdb_ker
  exact ⟨b, hb, Classical.choose_spec hdb_mem⟩

/-- The connecting class in `A.cohomology (k + 1)` is independent of the choice of lift `b`. -/
lemma connecting_well_defined (S : ShortExact A B C) (k : ℕ) (c : C.cocycles k)
    (b : B.C k) (hb : S.p.f k b = c.1) (a : A.C (k + 1)) (ha : S.i.f (k + 1) a = B.d k b) :
    (Submodule.Quotient.mk (S.liftConnect k c) : A.cohomology (k + 1)) =
      A.mkClass (k + 1) a (by
        apply S.i_inj (k + 2)
        rw [← S.i.comm, ha, B.d_comp, map_zero]) := by
  obtain ⟨b₀, hb₀, ha₀⟩ := S.liftConnect_spec k c
  have hdiff_ker : S.p.f k (b₀ - b) = 0 := by rw [map_sub, hb₀, hb, sub_self]
  obtain ⟨a', ha'⟩ := (S.exact_ip k _).mp hdiff_ker
  unfold mkClass
  rw [Submodule.Quotient.eq]
  refine ⟨a', ?_⟩
  apply S.i_inj (k + 1)
  change S.i.f (k + 1) (A.d k a') = S.i.f (k + 1) ((S.liftConnect k c).1 - a)
  rw [← S.i.comm, ha', map_sub, ← ha₀, ← ha, map_sub]

/-- The connecting homomorphism `∂ : H^k(C) →ₗ[ZMod 2] H^{k+1}(A)`. -/
noncomputable def connecting (S : ShortExact A B C) (k : ℕ) :
    C.cohomology k →ₗ[ZMod 2] A.cohomology (k + 1) := by
  refine Submodule.liftQ (C.coboundaries k) ?_ ?_
  · refine
      { toFun := fun c => Submodule.Quotient.mk (S.liftConnect k c)
        map_add' := fun c₁ c₂ => by
          obtain ⟨b₁, hb₁, ha₁⟩ := S.liftConnect_spec k c₁
          obtain ⟨b₂, hb₂, ha₂⟩ := S.liftConnect_spec k c₂
          have hadd := S.connecting_well_defined k (c₁ + c₂) (b₁ + b₂)
            (by rw [map_add, hb₁, hb₂]; rfl)
            ((S.liftConnect k c₁).1 + (S.liftConnect k c₂).1)
            (by rw [map_add, ha₁, ha₂, map_add])
          rw [hadd]
          rfl
        map_smul' := fun r c => by
          obtain ⟨b, hb, ha⟩ := S.liftConnect_spec k c
          have hsmul := S.connecting_well_defined k (r • c) (r • b)
            (by rw [map_smul, hb]; rfl)
            (r • (S.liftConnect k c).1)
            (by rw [map_smul, ha, map_smul])
          rw [hsmul]
          rfl }
  · intro c hc
    rw [LinearMap.mem_ker]
    change (Submodule.Quotient.mk (S.liftConnect k c) : A.cohomology (k + 1)) = 0
    cases k with
    | zero =>
      simp only [coboundaries, Submodule.mem_bot] at hc
      have h0 := S.connecting_well_defined 0 c 0
        (by rw [map_zero, hc]; rfl) 0 (by rw [map_zero, map_zero])
      rw [h0]
      rfl
    | succ n =>
      rcases hc with ⟨c', hc'⟩
      obtain ⟨b', hb'⟩ := S.p_surj n c'
      have h0 := S.connecting_well_defined (n + 1) c (B.d n b')
        (by rw [← S.p.comm, hb']; exact hc') 0 (by rw [B.d_comp, map_zero])
      rw [h0]
      rfl

lemma connecting_eq_mkClass (S : ShortExact A B C) (k : ℕ) (c : C.cocycles k)
    (b : B.C k) (hb : S.p.f k b = c.1) (a : A.C (k + 1)) (ha : S.i.f (k + 1) a = B.d k b) :
    S.connecting k (Submodule.Quotient.mk c) =
      A.mkClass (k + 1) a (by
        apply S.i_inj (k + 2)
        rw [← S.i.comm, ha, B.d_comp, map_zero]) :=
  S.connecting_well_defined k c b hb a ha

/-- Exactness at `H^{k+1}(A)`: `Exact (connecting k) (i*_{k+1})`. -/
lemma exact_connecting_i (S : ShortExact A B C) (k : ℕ) :
    Function.Exact (S.connecting k) (S.i.mapCohomology (k + 1)) := by
  intro x
  induction x using Submodule.Quotient.induction_on with | H x =>
  rcases x with ⟨a, ha⟩
  constructor
  · intro hix
    obtain ⟨b, hb⟩ := (B.mkClass_eq_zero_iff_succ k (S.i.f (k + 1) a)
      (by rw [S.i.comm, LinearMap.mem_ker.mp ha, map_zero])).mp hix
    have hpc : C.d k (S.p.f k b) = 0 := by
      rw [S.p.comm, hb]
      exact (S.exact_ip (k + 1) _).mpr ⟨a, rfl⟩
    refine ⟨C.mkClass k (S.p.f k b) hpc, ?_⟩
    exact S.connecting_eq_mkClass k ⟨S.p.f k b, hpc⟩ b rfl a hb.symm
  · rintro ⟨y, hy⟩
    induction y using Submodule.Quotient.induction_on with | H y =>
    rw [← hy]
    obtain ⟨b, hb, ha'⟩ := S.liftConnect_spec k y
    rw [S.connecting_eq_mkClass k y b hb (S.liftConnect k y).1 ha']
    rw [Hom.mapCohomology_mkClass]
    rw [B.mkClass_eq_zero_iff_succ]
    exact ⟨b, ha'.symm⟩

/-- Exactness at `H^k(B)`: `Exact (i*_k) (p*_k)`. -/
lemma exact_i_p (S : ShortExact A B C) (k : ℕ) :
    Function.Exact (S.i.mapCohomology k) (S.p.mapCohomology k) := by
  intro x
  induction x using Submodule.Quotient.induction_on with | H x =>
  rcases x with ⟨b, hb⟩
  constructor
  · intro hpx
    cases k with
    | zero =>
      have hp0 : S.p.f 0 b = 0 :=
        (C.mkClass_eq_zero_iff_zero (S.p.f 0 b)
          (by rw [S.p.comm, LinearMap.mem_ker.mp hb, map_zero])).mp hpx
      obtain ⟨a, ha⟩ := (S.exact_ip 0 _).mp hp0
      have hda : A.d 0 a = 0 := by
        apply S.i_inj 1
        rw [← S.i.comm, ha, LinearMap.mem_ker.mp hb, map_zero]
      refine ⟨A.mkClass 0 a hda, ?_⟩
      change B.mkClass 0 (S.i.f 0 a) _ = B.mkClass 0 b hb
      simp [ha]
    | succ n =>
      obtain ⟨c', hc'⟩ := (C.mkClass_eq_zero_iff_succ n (S.p.f (n + 1) b)
        (by rw [S.p.comm, LinearMap.mem_ker.mp hb, map_zero])).mp hpx
      obtain ⟨b', hb'⟩ := S.p_surj n c'
      have hp0 : S.p.f (n + 1) (b - B.d n b') = 0 := by
        rw [map_sub, ← S.p.comm, hb', hc', sub_self]
      obtain ⟨a, ha⟩ := (S.exact_ip (n + 1) _).mp hp0
      have hda : A.d (n + 1) a = 0 := by
        apply S.i_inj (n + 2)
        rw [← S.i.comm, ha, map_sub, LinearMap.mem_ker.mp hb, B.d_comp, sub_self, map_zero]
      refine ⟨A.mkClass (n + 1) a hda, ?_⟩
      change Submodule.Quotient.mk (⟨S.i.f (n + 1) a, _⟩ : B.cocycles (n + 1)) =
        Submodule.Quotient.mk ⟨b, hb⟩
      rw [Submodule.Quotient.eq]
      refine ⟨-b', ?_⟩
      change B.d n (-b') = S.i.f (n + 1) a - b
      rw [ha, map_neg, sub_sub_cancel_left]
  · rintro ⟨y, hy⟩
    rw [← hy]
    induction y using Submodule.Quotient.induction_on with | H y =>
    rcases y with ⟨a, ha⟩
    have h0 : S.p.f k (S.i.f k a) = 0 := (S.exact_ip k _).mpr ⟨a, rfl⟩
    have hsub : (⟨S.p.f k (S.i.f k a), by
        change C.d k (S.p.f k (S.i.f k a)) = 0
        rw [h0, map_zero]⟩ : C.cocycles k) = 0 :=
      Subtype.ext h0
    change (Submodule.Quotient.mk (⟨S.p.f k (S.i.f k a), _⟩ : C.cocycles k) : C.cohomology k) = 0
    rw [hsub, Submodule.Quotient.mk_zero]

/-- Exactness at `H^k(C)`: `Exact (p*_k) (connecting k)`. -/
lemma exact_p_connecting (S : ShortExact A B C) (k : ℕ) :
    Function.Exact (S.p.mapCohomology k) (S.connecting k) := by
  intro x
  induction x using Submodule.Quotient.induction_on with | H x =>
  rcases x with ⟨c, hc⟩
  constructor
  · intro hcx
    obtain ⟨b, hb, ha⟩ := S.liftConnect_spec k ⟨c, hc⟩
    rw [S.connecting_eq_mkClass k ⟨c, hc⟩ b hb (S.liftConnect k ⟨c, hc⟩).1 ha] at hcx
    obtain ⟨a', ha'⟩ := (A.mkClass_eq_zero_iff_succ k (S.liftConnect k ⟨c, hc⟩).1
      (S.liftConnect k ⟨c, hc⟩).2).mp hcx
    have hdb : B.d k (b - S.i.f k a') = 0 := by
      rw [map_sub, S.i.comm, ha', ha, sub_self]
    refine ⟨B.mkClass k (b - S.i.f k a') hdb, ?_⟩
    change C.mkClass k (S.p.f k (b - S.i.f k a')) _ = C.mkClass k c hc
    have hpeq : S.p.f k (b - S.i.f k a') = c := by
      rw [map_sub, hb, (S.exact_ip k _).mpr ⟨a', rfl⟩, sub_zero]
    simp [hpeq]
  · rintro ⟨y, hy⟩
    rw [← hy]
    induction y using Submodule.Quotient.induction_on with | H y =>
    rcases y with ⟨b, hb⟩
    exact S.connecting_eq_mkClass k ⟨S.p.f k b, by
      change C.d k (S.p.f k b) = 0
      rw [S.p.comm, LinearMap.mem_ker.mp hb, map_zero]⟩ b rfl 0
      (by rw [map_zero, LinearMap.mem_ker.mp hb])

/-- Naturality of the connecting homomorphism for a morphism of short exact sequences. -/
lemma connecting_natural {A₁ B₁ C₁ A₂ B₂ C₂ : CochainComplexZ2}
    (S₁ : ShortExact A₁ B₁ C₁) (S₂ : ShortExact A₂ B₂ C₂)
    (fA : Hom A₁ A₂) (fB : Hom B₁ B₂) (fC : Hom C₁ C₂)
    (h1 : ∀ k x, S₂.i.f k (fA.f k x) = fB.f k (S₁.i.f k x))
    (h2 : ∀ k x, S₂.p.f k (fB.f k x) = fC.f k (S₁.p.f k x))
    (k : ℕ) (x : C₁.cohomology k) :
    fA.mapCohomology (k + 1) (S₁.connecting k x) =
      S₂.connecting k (fC.mapCohomology k x) := by
  induction x using Submodule.Quotient.induction_on with | H x =>
  obtain ⟨b, hb, ha⟩ := S₁.liftConnect_spec k x
  rw [S₁.connecting_eq_mkClass k x b hb (S₁.liftConnect k x).1 ha]
  rw [Hom.mapCohomology_mkClass]
  symm
  exact S₂.connecting_eq_mkClass k (fC.mapCocycles k x) (fB.f k b)
    (by rw [h2, hb]; rfl) (fA.f (k + 1) (S₁.liftConnect k x).1)
    (by rw [h1, ha, fB.comm])

end ShortExact

end CochainComplexZ2

end CochainComplexZ2

/-! ### Section 2: Alexander–Spanier Cochains, Relative Cochains, and Cohomology -/

/-- Alexander–Spanier `k`-functions on a type `X` with values in `ZMod 2`. -/
abbrev AS_Func (X : Type*) (k : ℕ) := (Fin (k + 1) → X) → ZMod 2

/-- The Alexander–Spanier coboundary operator `δ : AS_Func X k →ₗ[ZMod 2] AS_Func X (k + 1)`.
Over `ZMod 2`, `-1 = 1` so no alternating signs are needed. -/
def AS_Coboundary (X : Type*) (k : ℕ) : AS_Func X k →ₗ[ZMod 2] AS_Func X (k + 1) where
  toFun f x := ∑ i : Fin (k + 2), f (x ∘ i.succAbove)
  map_add' f g := by
    ext x
    simp [Finset.sum_add_distrib]
  map_smul' r f := by
    ext x
    simp [Finset.mul_sum]

@[simp]
lemma AS_Coboundary_apply (X : Type*) (k : ℕ) (f : AS_Func X k) (x : Fin (k + 2) → X) :
    AS_Coboundary X k f x = ∑ i : Fin (k + 2), f (x ∘ i.succAbove) := rfl

/-- Simplicial identity for `Fin.succAbove`: when `i.val ≤ j.val`,
`i.succAbove (j.succAbove m) = j.succ.succAbove ((⟨i.val, _⟩).succAbove m)`. -/
private lemma succAbove_succAbove_pair {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (hij : i.val ≤ j.val) :
    i.succAbove ∘ j.succAbove =
      j.succ.succAbove ∘ (⟨i.val, by omega⟩ : Fin (n + 1)).succAbove := by
  ext m
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp_all <;> omega

/-- `δ ∘ δ = 0` on Alexander–Spanier functions over `ZMod 2`. -/
theorem AS_Coboundary_comp (X : Type*) (k : ℕ) (f : AS_Func X k) :
    AS_Coboundary X (k + 1) (AS_Coboundary X k f) = 0 := by
  ext x
  simp only [AS_Coboundary_apply, Pi.zero_apply]
  rw [← Fintype.sum_prod_type']
  simp only [Function.comp_assoc]
  let S : Finset (Fin (k + 3) × Fin (k + 2)) := Finset.univ.filter (fun p => p.1.val ≤ p.2.val)
  have hpart :
      ∑ p : Fin (k + 3) × Fin (k + 2), f (x ∘ p.1.succAbove ∘ p.2.succAbove) =
        (∑ p ∈ S, f (x ∘ p.1.succAbove ∘ p.2.succAbove)) +
        (∑ p ∈ Sᶜ, f (x ∘ p.1.succAbove ∘ p.2.succAbove)) := by
    rw [Finset.sum_add_sum_compl]
  rw [hpart]
  have hbij :
      ∑ p ∈ Sᶜ, f (x ∘ p.1.succAbove ∘ p.2.succAbove) =
        ∑ p ∈ S, f (x ∘ p.1.succAbove ∘ p.2.succAbove) := by
    symm
    refine Finset.sum_bij
      (fun (p : Fin (k + 3) × Fin (k + 2)) (hp : p ∈ S) =>
        (p.2.succ, (⟨p.1.val, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          omega⟩ : Fin (k + 2)))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.val_succ, not_le]
      omega
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 : p₁.2 = p₂.2 := Fin.succ_inj.mp (Prod.mk.inj h).1
      have h2 : p₁.1 = p₂.1 := Fin.ext (congrArg (Fin.val : Fin (k + 2) → ℕ) (Prod.mk.inj h).2)
      exact Prod.ext h2 h1
    · intro q hq
      have hq' : q.2.val < q.1.val := by
        simpa only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
          using hq
      refine ⟨(⟨q.2.val, by omega⟩, ⟨q.1.val - 1, by omega⟩), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · ext
        · simp; omega
        · simp
    · intro p hp
      have hp' : p.1.val ≤ p.2.val := by
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hp
      have hcomp := succAbove_succAbove_pair p.1 p.2 hp'
      show f (x ∘ p.1.succAbove ∘ p.2.succAbove) =
        f (x ∘ p.2.succ.succAbove ∘ (⟨p.1.val, by omega⟩ : Fin (k + 2)).succAbove)
      rw [hcomp]
  rw [hbij]
  exact CharTwo.add_self_eq_zero _

/-- An Alexander–Spanier `k`-function `f` is locally zero on `X` if there is an open cover `𝒰`
of `X` such that `f` vanishes on all `(k + 1)`-tuples contained in a single `U ∈ 𝒰`. -/
def IsLocallyZero (X : Type*) [TopologicalSpace X] (k : ℕ) (f : AS_Func X k) : Prop :=
  ∃ (𝒰 : Set (Set X)), (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = Set.univ ∧
    ∀ U ∈ 𝒰, ∀ x : Fin (k + 1) → X, (∀ j, x j ∈ U) → f x = 0

lemma isLocallyZero_zero (X : Type*) [TopologicalSpace X] (k : ℕ) :
    IsLocallyZero X k 0 :=
  ⟨{Set.univ}, by simp, by simp, fun _ _ _ _ => rfl⟩

lemma isLocallyZero_add {X : Type*} [TopologicalSpace X] {k : ℕ} {f g : AS_Func X k}
    (hf : IsLocallyZero X k f) (hg : IsLocallyZero X k g) :
    IsLocallyZero X k (f + g) := by
  rcases hf with ⟨𝒰, h𝒰_open, h𝒰_cov, h𝒰_zero⟩
  rcases hg with ⟨𝒱, h𝒱_open, h𝒱_cov, h𝒱_zero⟩
  refine ⟨{W | ∃ U ∈ 𝒰, ∃ V ∈ 𝒱, W = U ∩ V}, ?_, ?_, ?_⟩
  · rintro _ ⟨U, hU, V, hV, rfl⟩
    exact (h𝒰_open U hU).inter (h𝒱_open V hV)
  · ext x
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hxU : x ∈ ⋃₀ 𝒰 := by rw [h𝒰_cov]; trivial
    have hxV : x ∈ ⋃₀ 𝒱 := by rw [h𝒱_cov]; trivial
    rcases hxU with ⟨U, hU, hxU⟩
    rcases hxV with ⟨V, hV, hxV⟩
    exact ⟨U ∩ V, ⟨U, hU, V, hV, rfl⟩, hxU, hxV⟩
  · rintro _ ⟨U, hU, V, hV, rfl⟩ x hx
    simp only [Pi.add_apply]
    rw [h𝒰_zero U hU x (fun j => (hx j).1), h𝒱_zero V hV x (fun j => (hx j).2), add_zero]

lemma isLocallyZero_smul {X : Type*} [TopologicalSpace X] {k : ℕ} (r : ZMod 2) {f : AS_Func X k}
    (hf : IsLocallyZero X k f) :
    IsLocallyZero X k (r • f) := by
  rcases hf with ⟨𝒰, h𝒰_open, h𝒰_cov, h𝒰_zero⟩
  exact ⟨𝒰, h𝒰_open, h𝒰_cov, fun U hU x hx => by
    simp only [Pi.smul_apply, smul_eq_mul, h𝒰_zero U hU x hx, mul_zero]⟩

lemma isLocallyZero_coboundary {X : Type*} [TopologicalSpace X] {k : ℕ} {f : AS_Func X k}
    (hf : IsLocallyZero X k f) :
    IsLocallyZero X (k + 1) (AS_Coboundary X k f) := by
  rcases hf with ⟨𝒰, h𝒰_open, h𝒰_cov, h𝒰_zero⟩
  refine ⟨𝒰, h𝒰_open, h𝒰_cov, fun U hU x hx => ?_⟩
  simp only [AS_Coboundary_apply]
  exact Finset.sum_eq_zero (fun i _ => h𝒰_zero U hU (x ∘ i.succAbove) (fun j => hx (i.succAbove j)))

/-- Pullback of Alexander–Spanier functions along any map `f : X → Y`. -/
def AS_FuncPullback {X Y : Type*} (f : X → Y) (k : ℕ) :
    AS_Func Y k →ₗ[ZMod 2] AS_Func X k where
  toFun g x := g (f ∘ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma AS_FuncPullback_coboundary {X Y : Type*} (f : X → Y) (k : ℕ) (g : AS_Func Y k) :
    AS_Coboundary X k (AS_FuncPullback f k g) = AS_FuncPullback f (k + 1) (AS_Coboundary Y k g) := by
  ext x
  rfl

lemma isLocallyZero_pullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {k : ℕ} {g : AS_Func Y k} (hg : IsLocallyZero Y k g) :
    IsLocallyZero X k (AS_FuncPullback f k g) := by
  rcases hg with ⟨𝒱, h𝒱_open, h𝒱_cov, h𝒱_zero⟩
  refine ⟨(fun V => f ⁻¹' V) '' 𝒱, ?_, ?_, ?_⟩
  · rintro _ ⟨V, hV, rfl⟩
    exact (h𝒱_open V hV).preimage hf
  · ext x
    simp only [Set.mem_sUnion, Set.mem_image, Set.mem_univ, iff_true]
    have hfx : f x ∈ ⋃₀ 𝒱 := by rw [h𝒱_cov]; trivial
    rcases hfx with ⟨V, hV, hfxV⟩
    exact ⟨f ⁻¹' V, ⟨V, hV, rfl⟩, hfxV⟩
  · rintro _ ⟨V, hV, rfl⟩ x hx
    exact h𝒱_zero V hV (f ∘ x) hx

/-- The submodule of locally zero Alexander–Spanier `k`-functions on `X`. -/
def LocallyZeroSubmodule (X : Type*) [TopologicalSpace X] (k : ℕ) :
    Submodule (ZMod 2) (AS_Func X k) where
  carrier := {f | IsLocallyZero X k f}
  zero_mem' := isLocallyZero_zero X k
  add_mem' := isLocallyZero_add
  smul_mem' := isLocallyZero_smul

/-- The `k`-th Alexander–Spanier cochain group of `X` over `ZMod 2`. -/
abbrev AS_Cochain (X : Type*) [TopologicalSpace X] (k : ℕ) :=
  AS_Func X k ⧸ LocallyZeroSubmodule X k

/-- The induced coboundary map on Alexander–Spanier cochains. -/
def AS_Cochain_d (X : Type*) [TopologicalSpace X] (k : ℕ) :
    AS_Cochain X k →ₗ[ZMod 2] AS_Cochain X (k + 1) :=
  Submodule.mapQ (LocallyZeroSubmodule X k) (LocallyZeroSubmodule X (k + 1))
    (AS_Coboundary X k) (fun _ hf => isLocallyZero_coboundary hf)

lemma AS_Cochain_d_comp (X : Type*) [TopologicalSpace X] (k : ℕ) (x : AS_Cochain X k) :
    AS_Cochain_d X (k + 1) (AS_Cochain_d X k x) = 0 := by
  induction x using Submodule.Quotient.induction_on with | H f =>
  change Submodule.Quotient.mk (AS_Coboundary X (k + 1) (AS_Coboundary X k f)) = 0
  rw [AS_Coboundary_comp, Submodule.Quotient.mk_zero]

/-- The Alexander–Spanier cochain complex of a topological space `X`. -/
def AS_Complex (X : Type*) [TopologicalSpace X] : CochainComplexZ2 where
  C := AS_Cochain X
  d := AS_Cochain_d X
  d_comp := AS_Cochain_d_comp X

/-- The `k`-th Alexander–Spanier cohomology group of `X` over `ZMod 2`. -/
abbrev AS_Cohom (X : Type*) [TopologicalSpace X] (k : ℕ) :=
  (AS_Complex X).cohomology k

/-- Induced cochain map `f* : AS_Complex Y → AS_Complex X` for continuous `f : X → Y`. -/
def AS_CochainMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) : CochainComplexZ2.Hom (AS_Complex Y) (AS_Complex X) where
  f k := Submodule.mapQ (LocallyZeroSubmodule Y k) (LocallyZeroSubmodule X k)
    (AS_FuncPullback f k) (fun _ hg => isLocallyZero_pullback hf hg)
  comm k x := by
    induction x using Submodule.Quotient.induction_on with | H g =>
    change Submodule.Quotient.mk (AS_Coboundary X k (AS_FuncPullback f k g)) =
      Submodule.Quotient.mk (AS_FuncPullback f (k + 1) (AS_Coboundary Y k g))
    rw [AS_FuncPullback_coboundary]

/-- Restriction cochain map `AS_Complex X → AS_Complex A` for a subset `A : Set X`. -/
def AS_RestrictCochain (X : Type*) [TopologicalSpace X] (A : Set X) :
    CochainComplexZ2.Hom (AS_Complex X) (AS_Complex A) :=
  AS_CochainMap (Subtype.val : A → X) continuous_subtype_val

/-- Restriction on Alexander–Spanier cochains is always surjective (extend by `0` outside `A`). -/
lemma AS_RestrictCochain_surjective (X : Type*) [TopologicalSpace X] (A : Set X) (k : ℕ) :
    Function.Surjective ((AS_RestrictCochain X A).f k) := by
  classical
  intro c
  induction c using Submodule.Quotient.induction_on with | H g =>
  let f : AS_Func X k := fun x =>
    if h : ∀ j, x j ∈ A then g (fun j => ⟨x j, h j⟩) else 0
  refine ⟨Submodule.Quotient.mk f, ?_⟩
  change Submodule.Quotient.mk (AS_FuncPullback (Subtype.val : A → X) k f) =
    Submodule.Quotient.mk g
  congr 1
  ext x
  simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk, f, Function.comp_apply]
  have hx : ∀ j, (x j).1 ∈ A := fun j => (x j).2
  simp [hx]

/-- The `k`-th relative Alexander–Spanier cochain submodule of a pair `(X, A)`. -/
abbrev AS_RelCochain (X : Type*) [TopologicalSpace X] (A : Set X) (k : ℕ) :
    Submodule (ZMod 2) (AS_Cochain X k) :=
  LinearMap.ker ((AS_RestrictCochain X A).f k)

/-- The relative Alexander–Spanier cochain complex of a pair `(X, A)`. -/
def AS_RelComplex (X : Type*) [TopologicalSpace X] (A : Set X) : CochainComplexZ2 where
  C k := ↥(AS_RelCochain X A k)
  d k :=
    { toFun := fun x => ⟨AS_Cochain_d X k x.1, by
        change (AS_RestrictCochain X A).f (k + 1) ((AS_Complex X).d k x.1) = 0
        rw [← (AS_RestrictCochain X A).comm k x.1]
        have hx0 : (AS_RestrictCochain X A).f k x.1 = 0 := x.2
        rw [hx0, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  d_comp k x := Subtype.ext (AS_Cochain_d_comp X k x.1)

/-- The `k`-th relative Alexander–Spanier cohomology group `H̄^k(X, A; ZMod 2)`. -/
abbrev AS_RelCohom (X : Type*) [TopologicalSpace X] (A : Set X) (k : ℕ) :=
  (AS_RelComplex X A).cohomology k

/-- Inclusion of relative cochains into absolute cochains. -/
def AS_RelInclCochain (X : Type*) [TopologicalSpace X] (A : Set X) :
    CochainComplexZ2.Hom (AS_RelComplex X A) (AS_Complex X) where
  f k := (AS_RelCochain X A k).subtype
  comm _ _ := rfl

/-- The canonical short exact sequence `0 → C*(X, A) → C*(X) → C*(A) → 0`. -/
def AS_PairShortExact (X : Type*) [TopologicalSpace X] (A : Set X) :
    CochainComplexZ2.ShortExact (AS_RelComplex X A) (AS_Complex X) (AS_Complex A) where
  i := AS_RelInclCochain X A
  p := AS_RestrictCochain X A
  i_inj _ := Subtype.val_injective
  p_surj := AS_RestrictCochain_surjective X A
  exact_ip k x := by
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact hy

/-! ### Section 3: Functoriality, Exact Sequence of a Pair, and Naturality -/

/-- Functorial pullback `f* : H̄^k(Y) →ₗ[ZMod 2] H̄^k(X)` for a continuous map `f : X → Y`. -/
def AS_Map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (k : ℕ) :
    AS_Cohom Y k →ₗ[ZMod 2] AS_Cohom X k :=
  (AS_CochainMap f hf).mapCohomology k

lemma AS_Map_id (X : Type*) [TopologicalSpace X] (k : ℕ) :
    AS_Map (id : X → X) continuous_id k = LinearMap.id := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with | H x =>
  rcases x with ⟨c, hc⟩
  induction c using Submodule.Quotient.induction_on with | H φ =>
  rfl

lemma AS_Map_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : Y → Z) (hg : Continuous g) (f : X → Y) (hf : Continuous f) (k : ℕ) :
    AS_Map (g ∘ f) (hg.comp hf) k = (AS_Map f hf k).comp (AS_Map g hg k) := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with | H x =>
  rcases x with ⟨c, hc⟩
  induction c using Submodule.Quotient.induction_on with | H φ =>
  rfl

/-- Relative cochain map `f* : C*(Y, B) → C*(X, A)` for continuous `f : (X, A) → (Y, B)`. -/
def AS_RelCochainMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : X → Y) (hf : Continuous f) (hAB : f '' A ⊆ B) :
    CochainComplexZ2.Hom (AS_RelComplex Y B) (AS_RelComplex X A) where
  f k :=
    { toFun := fun y =>
        ⟨(AS_CochainMap f hf).f k y.1, by
          change (AS_RestrictCochain X A).f k ((AS_CochainMap f hf).f k y.1) = 0
          have hsub : Continuous (Set.MapsTo.restrict f A B (fun a ha => hAB ⟨a, ha, rfl⟩)) :=
            hf.restrict _
          have hcomm :
              (AS_RestrictCochain X A).f k ((AS_CochainMap f hf).f k y.1) =
                (AS_CochainMap (Set.MapsTo.restrict f A B (fun a ha => hAB ⟨a, ha, rfl⟩)) hsub).f k
                  ((AS_RestrictCochain Y B).f k y.1) := by
            rcases y with ⟨y, _⟩
            induction y using Submodule.Quotient.induction_on with | H φ =>
            rfl
          have hy0 : (AS_RestrictCochain Y B).f k y.1 = 0 := y.2
          rw [hcomm, hy0, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  comm k y := Subtype.ext ((AS_CochainMap f hf).comm k y.1)

/-- Functorial relative pullback `f* : H̄^k(Y, B) →ₗ[ZMod 2] H̄^k(X, A)`. -/
def AS_RelMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : X → Y) (hf : Continuous f) (hAB : f '' A ⊆ B) (k : ℕ) :
    AS_RelCohom Y B k →ₗ[ZMod 2] AS_RelCohom X A k :=
  (AS_RelCochainMap f hf hAB).mapCohomology k

lemma AS_RelMap_id (X : Type*) [TopologicalSpace X] (A : Set X) (k : ℕ) :
    AS_RelMap (A := A) (B := A) (id : X → X) continuous_id (by simp) k = LinearMap.id := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with | H x =>
  rcases x with ⟨⟨c, hc'⟩, hc⟩
  induction c using Submodule.Quotient.induction_on with | H φ =>
  rfl

lemma AS_RelMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z}
    (g : Y → Z) (hg : Continuous g) (hBC : g '' B ⊆ C)
    (f : X → Y) (hf : Continuous f) (hAB : f '' A ⊆ B) (k : ℕ) :
    AS_RelMap (A := A) (B := C) (g ∘ f) (hg.comp hf)
      (by rintro _ ⟨a, ha, rfl⟩; exact hBC ⟨f a, hAB ⟨a, ha, rfl⟩, rfl⟩) k =
      (AS_RelMap f hf hAB k).comp (AS_RelMap g hg hBC k) := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with | H x =>
  rcases x with ⟨⟨c, hc'⟩, hc⟩
  induction c using Submodule.Quotient.induction_on with | H φ =>
  rfl

/-- The map `j* : H̄^k(X, A) →ₗ[ZMod 2] H̄^k(X)` in the long exact sequence of a pair. -/
def AS_RelToAbs (X : Type*) [TopologicalSpace X] (A : Set X) (k : ℕ) :
    AS_RelCohom X A k →ₗ[ZMod 2] AS_Cohom X k :=
  (AS_RelInclCochain X A).mapCohomology k

/-- The restriction map `i* : H̄^k(X) →ₗ[ZMod 2] H̄^k(A)` in the long exact sequence of a pair. -/
def AS_AbsToSub (X : Type*) [TopologicalSpace X] (A : Set X) (k : ℕ) :
    AS_Cohom X k →ₗ[ZMod 2] AS_Cohom A k :=
  (AS_RestrictCochain X A).mapCohomology k

/-- The connecting homomorphism `∂ : H̄^k(A) →ₗ[ZMod 2] H̄^{k+1}(X, A)`. -/
noncomputable def AS_Connecting (X : Type*) [TopologicalSpace X] (A : Set X) (k : ℕ) :
    AS_Cohom A k →ₗ[ZMod 2] AS_RelCohom X A (k + 1) :=
  (AS_PairShortExact X A).connecting k

/-- Exactness at `H̄^{k+1}(X, A)`: `Exact (AS_Connecting X A k) (AS_RelToAbs X A (k + 1))`. -/
theorem AS_Pair_exact_rel_abs (X : Type*) [TopologicalSpace X] (A : Set X) (k : ℕ) :
    Function.Exact (AS_Connecting X A k) (AS_RelToAbs X A (k + 1)) :=
  (AS_PairShortExact X A).exact_connecting_i k

/-- Exactness at `H̄^k(X)`: `Exact (AS_RelToAbs X A k) (AS_AbsToSub X A k)`. -/
theorem AS_Pair_exact_abs_sub (X : Type*) [TopologicalSpace X] (A : Set X) (k : ℕ) :
    Function.Exact (AS_RelToAbs X A k) (AS_AbsToSub X A k) :=
  (AS_PairShortExact X A).exact_i_p k

/-- Exactness at `H̄^k(A)`: `Exact (AS_AbsToSub X A k) (AS_Connecting X A k)`. -/
theorem AS_Pair_exact_sub_conn (X : Type*) [TopologicalSpace X] (A : Set X) (k : ℕ) :
    Function.Exact (AS_AbsToSub X A k) (AS_Connecting X A k) :=
  (AS_PairShortExact X A).exact_p_connecting k

/-- Naturality square commuting `AS_RelToAbs` with `AS_Map` and `AS_RelMap`. -/
theorem AS_RelToAbs_natural {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : X → Y) (hf : Continuous f) (hAB : f '' A ⊆ B) (k : ℕ) :
    (AS_RelToAbs X A k).comp (AS_RelMap f hf hAB k) =
      (AS_Map f hf k).comp (AS_RelToAbs Y B k) := by
  ext x
  rfl

/-- Naturality square commuting `AS_AbsToSub` with `AS_Map`. -/
theorem AS_AbsToSub_natural {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : X → Y) (hf : Continuous f) (hAB : f '' A ⊆ B) (k : ℕ) :
    (AS_AbsToSub X A k).comp (AS_Map f hf k) =
      (AS_Map (Set.MapsTo.restrict f A B (fun a ha => hAB ⟨a, ha, rfl⟩)) (hf.restrict _) k).comp
        (AS_AbsToSub Y B k) := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with | H x =>
  rcases x with ⟨c, hc⟩
  induction c using Submodule.Quotient.induction_on with | H φ =>
  rfl

/-- Naturality square commuting `AS_Connecting` with `AS_RelMap` and `AS_Map`. -/
theorem AS_Connecting_natural {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : X → Y) (hf : Continuous f) (hAB : f '' A ⊆ B) (k : ℕ) :
    (AS_RelMap f hf hAB (k + 1)).comp (AS_Connecting Y B k) =
      (AS_Connecting X A k).comp
        (AS_Map (Set.MapsTo.restrict f A B (fun a ha => hAB ⟨a, ha, rfl⟩)) (hf.restrict _) k) := by
  apply LinearMap.ext
  intro x
  exact (AS_PairShortExact Y B).connecting_natural (AS_PairShortExact X A)
    (AS_RelCochainMap f hf hAB) (AS_CochainMap f hf)
    (AS_CochainMap (Set.MapsTo.restrict f A B (fun a ha => hAB ⟨a, ha, rfl⟩)) (hf.restrict _))
    (fun _ _ => rfl)
    (fun _ y => by
      induction y using Submodule.Quotient.induction_on with | H φ =>
      rfl)
    k x

/-! ### Section 4: Vanishing on 0-Dimensional Spaces -/

/-- A topological space `E` has the finite clopen refinement property if every open cover of `E`
admits a finite refinement by pairwise disjoint clopen sets. -/
def HasFiniteClopenRefinement (E : Type*) [TopologicalSpace E] : Prop :=
  ∀ (𝒰 : Set (Set E)), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
    ∃ (𝒞 : Finset (Set E)),
      (∀ C ∈ 𝒞, IsClopen C) ∧
      (⋃ C ∈ 𝒞, C) = Set.univ ∧
      (𝒞 : Set (Set E)).PairwiseDisjoint id ∧
      (∀ C ∈ 𝒞, ∃ U ∈ 𝒰, C ⊆ U)

/-- Every Alexander–Spanier cohomology group in degree `k ≥ 1` vanishes on a space satisfying
`HasFiniteClopenRefinement`. -/
theorem AS_cohom_zero_of_zero_dim (E : Type*) [TopologicalSpace E]
    (hE : HasFiniteClopenRefinement E) (k : ℕ) (hk : 1 ≤ k) :
    Subsingleton (AS_Cohom E k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [subsingleton_iff]
  intro a b
  suffices hzero : ∀ c : AS_Cohom E (n + 1), c = 0 by
    rw [hzero a, hzero b]
  intro c
  induction c using Submodule.Quotient.induction_on with | H c =>
  rcases c with ⟨c, hc⟩
  induction c using Submodule.Quotient.induction_on with | H f =>
  have hdf : IsLocallyZero E (n + 2) (AS_Coboundary E (n + 1) f) :=
    (Submodule.Quotient.mk_eq_zero _).mp hc
  rcases hdf with ⟨𝒰, h𝒰_open, h𝒰_cov, h𝒰_zero⟩
  obtain ⟨𝒞, h𝒞_clopen, h𝒞_cov, h𝒞_disj, h𝒞_ref⟩ := hE 𝒰 h𝒰_open h𝒰_cov
  have hmem : ∀ x : E, ∃ C ∈ 𝒞, x ∈ C := by
    intro x
    have hx : x ∈ ⋃ C ∈ 𝒞, C := by rw [h𝒞_cov]; trivial
    simpa only [Set.mem_iUnion, exists_prop] using hx
  let C_of : E → Set E := fun x => Classical.choose (hmem x)
  have hC_of_mem : ∀ x, C_of x ∈ 𝒞 := fun x => (Classical.choose_spec (hmem x)).1
  have hC_of_in : ∀ x, x ∈ C_of x := fun x => (Classical.choose_spec (hmem x)).2
  have hC_of_eq : ∀ {C : Set E}, C ∈ 𝒞 → ∀ {x : E}, x ∈ C → C_of x = C := by
    intro C hC x hx
    by_contra hne
    have hdisj := h𝒞_disj (hC_of_mem x) hC hne
    exact Set.disjoint_left.mp hdisj (hC_of_in x) hx
  let p_of : E → E := fun x => Classical.choose (⟨x, hC_of_in x⟩ : (C_of x).Nonempty)
  have hp_of_in : ∀ x, p_of x ∈ C_of x :=
    fun x => Classical.choose_spec (⟨x, hC_of_in x⟩ : (C_of x).Nonempty)
  have hp_of_const : ∀ {C : Set E}, C ∈ 𝒞 → ∀ {x y : E}, x ∈ C → y ∈ C → p_of x = p_of y := by
    intro C hC x y hx hy
    have hEq : C_of x = C_of y := by rw [hC_of_eq hC hx, hC_of_eq hC hy]
    simp only [p_of, hEq]
  let g : AS_Func E n := fun x => f (Fin.cons (p_of (x 0)) x)
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨Submodule.Quotient.mk g, ?_⟩
  change Submodule.Quotient.mk (AS_Coboundary E n g) = Submodule.Quotient.mk f
  rw [Submodule.Quotient.eq]
  change IsLocallyZero E (n + 1) (AS_Coboundary E n g - f)
  refine ⟨(𝒞 : Set (Set E)), ?_, ?_, ?_⟩
  · intro C hC
    exact (h𝒞_clopen C hC).isOpen
  · ext x
    simp only [Set.mem_sUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    exact hmem x
  · intro C hC x hx
    obtain ⟨U, hU, hCU⟩ := h𝒞_ref C hC
    let p : E := p_of (x 0)
    have hpC : p ∈ C := by
      have := hp_of_in (x 0)
      rwa [hC_of_eq hC (hx 0)] at this
    let y : Fin (n + 3) → E := Fin.cons p x
    have hyU : ∀ m : Fin (n + 3), y m ∈ U := by
      intro m
      refine Fin.cases ?_ ?_ m
      · exact hCU hpC
      · intro i; exact hCU (hx i)
    have hδfy : AS_Coboundary E (n + 1) f y = 0 := h𝒰_zero U hU y hyU
    rw [AS_Coboundary_apply, Fin.sum_univ_succ] at hδfy
    have h0 : y ∘ (0 : Fin (n + 3)).succAbove = x := by
      ext i
      simp [y, Fin.succAbove_zero]
    have hsucc : ∀ i : Fin (n + 2),
        f (y ∘ i.succ.succAbove) = g (x ∘ i.succAbove) := by
      intro i
      have hp_eq : p_of ((x ∘ i.succAbove) 0) = p :=
        hp_of_const hC (hx (i.succAbove 0)) (hx 0)
      change f (y ∘ i.succ.succAbove) = f (Fin.cons (p_of ((x ∘ i.succAbove) 0)) (x ∘ i.succAbove))
      rw [hp_eq]
      congr 1
      ext m
      refine Fin.cases ?_ ?_ m
      · simp [y, Fin.succAbove_ne_zero_zero]
      · intro j
        simp [y, Fin.succ_succAbove_succ]
    rw [h0] at hδfy
    simp only [hsucc] at hδfy
    have hsum : f x + AS_Coboundary E n g x = 0 := hδfy
    simp only [Pi.sub_apply]
    calc
      AS_Coboundary E n g x - f x = AS_Coboundary E n g x + f x := by
        rw [sub_eq_add_neg, CharTwo.neg_eq]
      _ = f x + AS_Coboundary E n g x := add_comm _ _
      _ = 0 := hsum

/-! ### Section 5: Prism Homotopy, Tautness, and Strong Excision (Spanier Theorem 6.6.5) -/

section StrongExcision

/-- The `p`-th prism `(k+2)`-tuple `(f(x₀), ..., f(x_p), g(x_p), ..., g(x_k))`. -/
private def prismTuple {X Y : Type*} (f g : X → Y) {k : ℕ}
    (x : Fin (k + 1) → X) (p : Fin (k + 1)) : Fin (k + 2) → Y :=
  fun i => if h : i.val ≤ p.val then f (x ⟨i.val, by omega⟩) else g (x ⟨i.val - 1, by omega⟩)

/-- The simplicial prism homotopy operator `P(f, g) : AS_Func Y (k + 1) → AS_Func X k`. -/
private def AS_Prism {X Y : Type*} (f g : X → Y) (k : ℕ) (φ : AS_Func Y (k + 1)) : AS_Func X k :=
  fun x => ∑ p : Fin (k + 1), φ (prismTuple f g x p)

private lemma val_succAbove {n : ℕ} (p : Fin (n + 1)) (m : Fin n) :
    (p.succAbove m).val = if m.val < p.val then m.val else m.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

/-- Simplicial prism identity over `ZMod 2`:
`δ(P(f, g)(φ)) + P(f, g)(δ φ) = f* φ + g* φ`. -/
private lemma AS_Prism_identity {X Y : Type*} (f g : X → Y) (k : ℕ)
    (φ : AS_Func Y (k + 1)) (x : Fin (k + 2) → X) :
    AS_Coboundary X k (AS_Prism f g k φ) x +
      AS_Prism f g (k + 1) (AS_Coboundary Y (k + 1) φ) x =
      φ (f ∘ x) + φ (g ∘ x) := by
  classical
  simp only [AS_Coboundary_apply, AS_Prism]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let M : Finset (Fin (k + 2) × Fin (k + 3)) :=
    Finset.univ.filter (fun p => p.2.val < p.1.val ∨ p.1.val + 1 < p.2.val)
  have hsplit :
      ∑ p : Fin (k + 2) × Fin (k + 3), φ (prismTuple f g x p.1 ∘ p.2.succAbove) =
        (∑ p ∈ M, φ (prismTuple f g x p.1 ∘ p.2.succAbove)) +
        (∑ p ∈ Mᶜ, φ (prismTuple f g x p.1 ∘ p.2.succAbove)) := by
    rw [Finset.sum_add_sum_compl]
  rw [hsplit]
  -- Part 1: the sum over M equals the first sum (δ ∘ P), so they cancel in ZMod 2
  have hM :
      ∑ p ∈ M, φ (prismTuple f g x p.1 ∘ p.2.succAbove) =
        ∑ p : Fin (k + 2) × Fin (k + 1), φ (prismTuple f g (x ∘ p.1.succAbove) p.2) := by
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
        have hv2 : p₁.2.val + 1 = p₂.2.val + 1 := congrArg Fin.val (Prod.mk.inj h).1
        exact Prod.ext (Fin.ext hv1) (Fin.ext (by omega))
      · have hv1 : p₁.2.val + 1 = p₂.2.val := congrArg Fin.val (Prod.mk.inj h).1
        have hv2 : p₁.1.val = p₂.1.val + 1 := congrArg Fin.val (Prod.mk.inj h).2
        omega
      · have hv1 : p₁.2.val = p₂.2.val + 1 := congrArg Fin.val (Prod.mk.inj h).1
        have hv2 : p₁.1.val + 1 = p₂.1.val := congrArg Fin.val (Prod.mk.inj h).2
        omega
      · have hv1 : p₁.1.val + 1 = p₂.1.val + 1 := congrArg Fin.val (Prod.mk.inj h).2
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
        simp only [prismTuple, Function.comp_apply, val_succAbove]
        split_ifs <;>
          first
          | (congr 1; congr 1; ext; simp only [val_succAbove]; split_ifs <;> omega)
          | omega
      · congr 1
        ext m
        simp only [prismTuple, Function.comp_apply, val_succAbove]
        split_ifs <;>
          first
          | (congr 1; congr 1; ext; simp only [val_succAbove]; split_ifs <;> omega)
          | omega
  -- Part 2: the sum over Mᶜ telescopes to φ (f ∘ x) + φ (g ∘ x)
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
      ∑ p ∈ C_set, φ (prismTuple f g x p.1 ∘ p.2.succAbove) =
        ∑ q : Fin (k + 2), φ (T q.castSucc) := by
    symm
    refine Finset.sum_bij (fun q _ => (q, q.castSucc)) ?_ ?_ ?_ ?_
    · intro q _
      simp [C_set]
    · intro q₁ _ q₂ _ h
      exact (Prod.mk.inj h).1
    · intro p hp
      simp only [C_set, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Fin.ext hp.symm)⟩
    · intro q _
      congr 1
      ext m
      simp only [T, prismTuple, Function.comp_apply, val_succAbove, Fin.val_castSucc]
      split_ifs <;> first | rfl | omega
  have hD :
      ∑ p ∈ D_set, φ (prismTuple f g x p.1 ∘ p.2.succAbove) =
        ∑ q : Fin (k + 2), φ (T q.succ) := by
    symm
    refine Finset.sum_bij (fun q _ => (q, q.succ)) ?_ ?_ ?_ ?_
    · intro q _
      simp [D_set]
    · intro q₁ _ q₂ _ h
      exact (Prod.mk.inj h).1
    · intro p hp
      simp only [D_set, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Fin.ext hp.symm)⟩
    · intro q _
      congr 1
      ext m
      simp only [T, prismTuple, Function.comp_apply, val_succAbove, Fin.val_succ]
      split_ifs <;> first | rfl | omega
  have htel :
      (∑ q : Fin (k + 2), φ (T q.castSucc)) + (∑ q : Fin (k + 2), φ (T q.succ)) =
        φ (f ∘ x) + φ (g ∘ x) := by
    rw [Fin.sum_univ_succ (fun q : Fin (k + 2) => φ (T q.castSucc)),
        Fin.sum_univ_castSucc (fun q : Fin (k + 2) => φ (T q.succ))]
    have hmid :
        (∑ i : Fin (k + 1), φ (T i.succ.castSucc)) =
          ∑ i : Fin (k + 1), φ (T i.castSucc.succ) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      congr 2
    have hT0 : T (0 : Fin (k + 2)).castSucc = g ∘ x := by
      ext m; simp [T]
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

/-- Spanier Lemma 6.6.1 (Neighborhood Retraction Lemma) for a closed subset `A` of a compact
Hausdorff space `X`: any open cover `𝒰` of `A` by open subsets of `X` admits an open neighborhood
`V ⊇ A` (with `V ⊆ ⋃₀ 𝒰`), a finite open cover `{W j}` of `V`, and a (not necessarily continuous)
retraction `r : V → A` such that each `W j` and its image `r '' W j` both lie in a single
`U j ∈ 𝒰`. -/
private lemma exists_nbhd_retract.{u}
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A : Set X} (hA : IsClosed A)
    (𝒰 : Set (Set X)) (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : A ⊆ ⋃₀ 𝒰) :
    ∃ (V : Set X) (_ : IsOpen V) (hAV : A ⊆ V) (_ : V ⊆ ⋃₀ 𝒰)
      (ι : Type u) (_ : Fintype ι) (W : ι → Set X) (U : ι → Set X) (r : V → A),
      (∀ j, IsOpen (W j)) ∧
      (V ⊆ ⋃ j, W j) ∧
      (∀ j, U j ∈ 𝒰) ∧
      (∀ a : A, r ⟨a.1, hAV a.2⟩ = a) ∧
      (∀ j (x : V), x.1 ∈ W j → x.1 ∈ U j ∧ (r x).1 ∈ U j) := by
  classical
  -- Step 1: By regularity, for each a ∈ A choose U_a ∈ 𝒰 and open G_a with a ∈ G_a, closure G_a ⊆ U_a
  have hreg : ∀ a ∈ A, ∃ U ∈ 𝒰, ∃ G : Set X, IsOpen G ∧ a ∈ G ∧ closure G ⊆ U := by
    intro a ha
    obtain ⟨U, hU, haU⟩ := h𝒰_cov ha
    obtain ⟨G, hG_open, haG, hclG⟩ := normal_exists_closure_subset isClosed_singleton
      (h𝒰_open U hU) (Set.singleton_subset_iff.mpr haU)
    have haG' : a ∈ G := Set.singleton_subset_iff.mp haG
    exact ⟨U, hU, G, hG_open, haG', hclG⟩
  choose U_of hU_mem G_of hG_open hG_mem hG_cl using hreg
  -- Step 2: By compactness of A, extract a finite subcover indexed by F : Finset A
  have hcomp : IsCompact A := hA.isCompact
  have hcov : A ⊆ ⋃ a : A, G_of a.1 a.2 := fun a ha =>
    Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hG_mem a ha⟩
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover (fun a : A => G_of a.1 a.2)
    (fun a => hG_open a.1 a.2) hcov
  let ι := {a : A // a ∈ F}
  let G : ι → Set X := fun j => G_of j.1.1 j.1.2
  let U : ι → Set X := fun j => U_of j.1.1 j.1.2
  have hG_open' : ∀ j : ι, IsOpen (G j) := fun j => hG_open j.1.1 j.1.2
  have hU_mem' : ∀ j : ι, U j ∈ 𝒰 := fun j => hU_mem j.1.1 j.1.2
  have hG_cl' : ∀ j : ι, closure (G j) ⊆ U j := fun j => hG_cl j.1.1 j.1.2
  have hA_sub_G : A ⊆ ⋃ j : ι, G j := by
    intro a ha
    have haF := hF ha
    simp only [Set.mem_iUnion, exists_prop] at haF ⊢
    rcases haF with ⟨b, hbF, hab⟩
    exact ⟨⟨b, hbF⟩, hab⟩
  -- Step 3: Remove the closed union K of all finite intersections of closures disjoint from A
  let K : Set X :=
    ⋃ (S : Finset ι) (_ : A ∩ (⋂ j ∈ S, closure (G j)) = ∅), (⋂ j ∈ S, closure (G j))
  have hK_closed : IsClosed K := by
    refine isClosed_iUnion_of_finite (fun S => ?_)
    by_cases hS : A ∩ (⋂ j ∈ S, closure (G j)) = ∅
    · simp only [hS, Set.iUnion_true]
      exact isClosed_biInter (fun j _ => isClosed_closure)
    · simp only [hS, Set.iUnion_false, isClosed_empty]
  have hAK : Disjoint A K := by
    rw [Set.disjoint_left]
    intro a ha haK
    simp only [K, Set.mem_iUnion, exists_prop] at haK
    rcases haK with ⟨S, hS, haS⟩
    have : a ∈ A ∩ (⋂ j ∈ S, closure (G j)) := ⟨ha, haS⟩
    rw [hS] at this
    exact this
  let V : Set X := (⋃ j : ι, G j) \ K
  have hV_open : IsOpen V := (isOpen_iUnion hG_open').sdiff hK_closed
  have hAV : A ⊆ V := fun a ha => ⟨hA_sub_G ha, Set.disjoint_left.mp hAK ha⟩
  have hV_sub : V ⊆ ⋃₀ 𝒰 := by
    intro x hx
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx.1
    exact ⟨U j, hU_mem' j, hG_cl' j (subset_closure hxj)⟩
  -- Step 4: Define the retraction r : V → A
  have hnonempty : ∀ x : V,
      (A ∩ ⋂ j ∈ Finset.univ.filter (fun j : ι => x.1 ∈ closure (G j)), closure (G j)).Nonempty := by
    intro x
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hxK : x.1 ∈ K := by
      simp only [K, Set.mem_iUnion, exists_prop]
      refine ⟨Finset.univ.filter (fun j : ι => x.1 ∈ closure (G j)), hempty, ?_⟩
      simp only [Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj
      exact hj
    exact x.2.2 hxK
  have hr_ex : ∀ x : V, ∃ a : A,
      (x.1 ∈ A → a.1 = x.1) ∧ (∀ j : ι, x.1 ∈ closure (G j) → a.1 ∈ closure (G j)) := by
    intro x
    by_cases hxA : x.1 ∈ A
    · exact ⟨⟨x.1, hxA⟩, fun _ => rfl, fun _ hj => hj⟩
    · obtain ⟨a, haA, haCl⟩ := hnonempty x
      refine ⟨⟨a, haA⟩, fun h => absurd h hxA, fun j hj => ?_⟩
      simp only [Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and] at haCl
      exact haCl j hj
  choose r hr_id' hr_cl using hr_ex
  refine ⟨V, hV_open, hAV, hV_sub, ι, inferInstance, fun j => G j ∩ V, U, r, ?_, ?_, hU_mem', ?_, ?_⟩
  · intro j
    exact (hG_open' j).inter hV_open
  · intro x hx
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx.1
    exact Set.mem_iUnion.mpr ⟨j, hxj, hx⟩
  · intro a
    exact Subtype.ext (hr_id' ⟨a.1, hAV a.2⟩ a.2)
  · intro j x hxj
    have hxjG : x.1 ∈ G j := hxj.1
    exact ⟨hG_cl' j (subset_closure hxjG), hG_cl' j (hr_cl x j (subset_closure hxjG))⟩

/-- Helper: lift an open cover of a subset `A : Set X` (in the subspace topology) to an open cover
of `A` by open sets in `X`. -/
private lemma lift_subspace_open_cover {X : Type*} [TopologicalSpace X] {A : Set X}
    {𝒰_A : Set (Set A)} (hopen : ∀ W ∈ 𝒰_A, IsOpen W) (hcov : ⋃₀ 𝒰_A = Set.univ) :
    ∃ (𝒰 : Set (Set X)), (∀ U ∈ 𝒰, IsOpen U) ∧ A ⊆ ⋃₀ 𝒰 ∧
      ∀ U ∈ 𝒰, ∃ W ∈ 𝒰_A, ((Subtype.val : A → X) ⁻¹' U) = W := by
  classical
  have hlift : ∀ W ∈ 𝒰_A, ∃ U : Set X, IsOpen U ∧ ((Subtype.val : A → X) ⁻¹' U) = W := by
    intro W hW
    exact isOpen_induced_iff.mp (hopen W hW)
  refine ⟨{U : Set X | IsOpen U ∧ ∃ W ∈ 𝒰_A, ((Subtype.val : A → X) ⁻¹' U) = W}, ?_, ?_, ?_⟩
  · intro U hU; exact hU.1
  · intro a ha
    have ha_univ : (⟨a, ha⟩ : A) ∈ ⋃₀ 𝒰_A := by rw [hcov]; trivial
    rcases ha_univ with ⟨W, hW, haW⟩
    obtain ⟨U, hU_open, hUW⟩ := hlift W hW
    refine ⟨U, ⟨hU_open, W, hW, hUW⟩, ?_⟩
    have : (⟨a, ha⟩ : A) ∈ (Subtype.val : A → X) ⁻¹' U := by rw [hUW]; exact haW
    exact this
  · intro U hU; exact hU.2

/-- Tautness (surjectivity) for a closed subset `A` of a compact Hausdorff space `X`:
every class in `H̄^k(A)` extends to an open neighborhood `V ⊇ A`. -/
private lemma AS_taut_surj
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A : Set X} (hA : IsClosed A) (k : ℕ) (γ : AS_Cohom A k) :
    ∃ (V : Set X) (_ : IsOpen V) (hAV : A ⊆ V) (γ_V : AS_Cohom V k),
      AS_Map (Set.inclusion hAV) (continuous_inclusion hAV) k γ_V = γ := by
  induction γ using Submodule.Quotient.induction_on with | H γ =>
  rcases γ with ⟨c, hc⟩
  induction c using Submodule.Quotient.induction_on with | H φ =>
  have hdφ : IsLocallyZero A (k + 1) (AS_Coboundary A k φ) :=
    (Submodule.Quotient.mk_eq_zero _).mp hc
  rcases hdφ with ⟨𝒰_A, h𝒰A_open, h𝒰A_cov, h𝒰A_zero⟩
  obtain ⟨𝒰, h𝒰_open, h𝒰_cov, h𝒰_match⟩ := lift_subspace_open_cover h𝒰A_open h𝒰A_cov
  obtain ⟨V, hV_open, hAV, _, ι, _, W, U, r, hW_open, hV_cov, hU_mem, hr_id, hr_small⟩ :=
    exists_nbhd_retract hA 𝒰 h𝒰_open h𝒰_cov
  let ψ : AS_Func V k := fun x => φ (r ∘ x)
  have hdψ : IsLocallyZero V (k + 1) (AS_Coboundary V k ψ) := by
    refine ⟨Set.range (fun j : ι => (Subtype.val : V → X) ⁻¹' W j), ?_, ?_, ?_⟩
    · rintro _ ⟨j, rfl⟩
      exact (hW_open j).preimage continuous_subtype_val
    · ext x
      simp only [Set.mem_sUnion, Set.mem_range, Set.mem_univ, iff_true]
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hV_cov x.2)
      exact ⟨(Subtype.val : V → X) ⁻¹' W j, ⟨j, rfl⟩, hxj⟩
    · rintro _ ⟨j, rfl⟩ x hx
      obtain ⟨WA, hWA_mem, hWA_eq⟩ := h𝒰_match (U j) (hU_mem j)
      have hrx : ∀ m : Fin (k + 2), r (x m) ∈ WA := by
        intro m
        rw [← hWA_eq]
        exact (hr_small j (x m) (hx m)).2
      exact h𝒰A_zero WA hWA_mem (r ∘ x) hrx
  have hdψ_coc : (AS_Complex V).d k (Submodule.Quotient.mk ψ) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hdψ
  refine ⟨V, hV_open, hAV, (AS_Complex V).mkClass k (Submodule.Quotient.mk ψ) hdψ_coc, ?_⟩
  have hfun : AS_FuncPullback (Set.inclusion hAV) k ψ = φ := by
    ext x
    simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk, ψ]
    congr 1
    ext j
    exact congrArg Subtype.val (hr_id (x j))
  change (Submodule.Quotient.mk ⟨Submodule.Quotient.mk (AS_FuncPullback (Set.inclusion hAV) k ψ), _⟩ : AS_Cohom A k) =
    Submodule.Quotient.mk ⟨Submodule.Quotient.mk φ, hc⟩
  simp only [hfun]

/-- Tautness (injectivity) for a closed subset `A` of a compact Hausdorff space `X`:
if a class on an open neighborhood `V ⊇ A` restricts to `0` on `A`, then it already vanishes
on a smaller open neighborhood `V' ⊇ A` with `V' ⊆ V`. -/
private lemma AS_taut_inj
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A V : Set X} (hA : IsClosed A) (hV : IsOpen V) (hAV : A ⊆ V) (k : ℕ)
    (γ_V : AS_Cohom V k)
    (h0 : AS_Map (Set.inclusion hAV) (continuous_inclusion hAV) k γ_V = 0) :
    ∃ (V' : Set X) (_ : IsOpen V') (_ : A ⊆ V') (hV'V : V' ⊆ V),
      AS_Map (Set.inclusion hV'V) (continuous_inclusion hV'V) k γ_V = 0 := by
  induction γ_V using Submodule.Quotient.induction_on with | H γ_V =>
  rcases γ_V with ⟨c, hc⟩
  induction c using Submodule.Quotient.induction_on with | H φ =>
  have hdφ : IsLocallyZero V (k + 1) (AS_Coboundary V k φ) :=
    (Submodule.Quotient.mk_eq_zero _).mp hc
  rcases hdφ with ⟨𝒰₁_V, h𝒰₁_open, h𝒰₁_cov, h𝒰₁_zero⟩
  obtain ⟨𝒰₁, h𝒰₁X_open, h𝒰₁X_cov, h𝒰₁X_match⟩ := lift_subspace_open_cover h𝒰₁_open h𝒰₁_cov
  cases k with
  | zero =>
    have hφA : IsLocallyZero A 0 (AS_FuncPullback (Set.inclusion hAV) 0 φ) := by
      have h0' := ((AS_Complex A).mkClass_eq_zero_iff_zero _ _).mp h0
      exact (Submodule.Quotient.mk_eq_zero _).mp h0'
    have hφA_pt : ∀ a : A, φ (fun _ => Set.inclusion hAV a) = 0 := by
      intro a
      rcases hφA with ⟨𝒰₂, _, h𝒰₂_cov, h𝒰₂_zero⟩
      have ha : a ∈ ⋃₀ 𝒰₂ := by rw [h𝒰₂_cov]; trivial
      rcases ha with ⟨W, hW, haW⟩
      exact h𝒰₂_zero W hW (fun _ => a) (fun _ => haW)
    -- For each a ∈ A, pick U ∈ 𝒰₁ with a ∈ U ∩ V; then φ = 0 on U ∩ V
    let 𝒲 : Set (Set X) := {W | ∃ U ∈ 𝒰₁, W = U ∩ V ∧ (A ∩ W).Nonempty}
    let V' : Set X := ⋃₀ 𝒲
    have hV'_open : IsOpen V' := isOpen_sUnion (by
      rintro _ ⟨U, hU, rfl, _⟩; exact (h𝒰₁X_open U hU).inter hV)
    have hAV' : A ⊆ V' := by
      intro a ha
      obtain ⟨U, hU, haU⟩ := h𝒰₁X_cov (hAV ha)
      exact ⟨U ∩ V, ⟨U, hU, rfl, ⟨a, ha, haU, hAV ha⟩⟩, haU, hAV ha⟩
    have hV'V : V' ⊆ V := by
      rintro x ⟨_, ⟨U, _, rfl, _⟩, _, hxV⟩
      exact hxV
    refine ⟨V', hV'_open, hAV', hV'V, ?_⟩
    change (Submodule.Quotient.mk ⟨Submodule.Quotient.mk (AS_FuncPullback (Set.inclusion hV'V) 0 φ), _⟩ : AS_Cohom V' 0) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    simp only [CochainComplexZ2.coboundaries, Submodule.mem_bot]
    apply Subtype.ext
    change (Submodule.Quotient.mk (AS_FuncPullback (Set.inclusion hV'V) 0 φ) : AS_Cochain V' 0) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change IsLocallyZero V' 0 (AS_FuncPullback (Set.inclusion hV'V) 0 φ)
    refine ⟨{Set.univ}, by simp, by simp, ?_⟩
    intro _ _ x _
    obtain ⟨W, ⟨U, hU, rfl, ⟨a, haA, haU, haV⟩⟩, hxU, hxV⟩ := (x 0).2
    obtain ⟨WV, hWV_mem, hWV_eq⟩ := h𝒰₁X_match U hU
    let pair : Fin 2 → V := ![⟨a, haV⟩, Set.inclusion hV'V (x 0)]
    have hpair : ∀ j : Fin 2, pair j ∈ WV := by
      intro j
      rw [← hWV_eq]
      fin_cases j
      · exact haU
      · exact hxU
    have hδ := h𝒰₁_zero WV hWV_mem pair hpair
    rw [AS_Coboundary_apply, Fin.sum_univ_two] at hδ
    have h0term : φ (pair ∘ (0 : Fin 2).succAbove) = φ (Set.inclusion hV'V ∘ x) := by
      congr 1; ext j; fin_cases j; rfl
    have h1term : φ (pair ∘ (1 : Fin 2).succAbove) = 0 := by
      have : pair ∘ (1 : Fin 2).succAbove = fun _ => Set.inclusion hAV ⟨a, haA⟩ := by
        ext j; fin_cases j; rfl
      rw [this]
      exact hφA_pt ⟨a, haA⟩
    rw [h0term, h1term, add_zero] at hδ
    exact hδ
  | succ n =>
    obtain ⟨cψ, hcψ⟩ := ((AS_Complex A).mkClass_eq_zero_iff_succ n _ _).mp h0
    induction cψ using Submodule.Quotient.induction_on with | H ψ =>
    have hdiffA : IsLocallyZero A (n + 1)
        (AS_Coboundary A n ψ - AS_FuncPullback (Set.inclusion hAV) (n + 1) φ) := by
      exact (Submodule.Quotient.eq _).mp hcψ
    rcases hdiffA with ⟨𝒰₂_A, h𝒰₂_open, h𝒰₂_cov, h𝒰₂_zero⟩
    obtain ⟨𝒰₂, h𝒰₂X_open, h𝒰₂X_cov, h𝒰₂X_match⟩ := lift_subspace_open_cover h𝒰₂_open h𝒰₂_cov
    -- Common refinement of 𝒰₁, 𝒰₂, and V covering A
    let 𝒰 : Set (Set X) := {U | ∃ U₁ ∈ 𝒰₁, ∃ U₂ ∈ 𝒰₂, U = U₁ ∩ U₂ ∩ V}
    have h𝒰_open : ∀ U ∈ 𝒰, IsOpen U := by
      rintro _ ⟨U₁, hU₁, U₂, hU₂, rfl⟩
      exact ((h𝒰₁X_open U₁ hU₁).inter (h𝒰₂X_open U₂ hU₂)).inter hV
    have h𝒰_cov : A ⊆ ⋃₀ 𝒰 := by
      intro a ha
      obtain ⟨U₁, hU₁, haU₁⟩ := h𝒰₁X_cov (hAV ha)
      obtain ⟨U₂, hU₂, haU₂⟩ := h𝒰₂X_cov ha
      exact ⟨U₁ ∩ U₂ ∩ V, ⟨U₁, hU₁, U₂, hU₂, rfl⟩, ⟨haU₁, haU₂⟩, hAV ha⟩
    obtain ⟨V', hV'_open, hAV', hV'_sub, ι, _, W, U, r, hW_open, hV'_cov, hU_mem, _, hr_small⟩ :=
      exists_nbhd_retract hA 𝒰 h𝒰_open h𝒰_cov
    have hV'V : V' ⊆ V := by
      intro x hx
      obtain ⟨U₀, ⟨_, _, _, _, rfl⟩, hxU₀⟩ := hV'_sub hx
      exact hxU₀.2
    let f_incl : V' → V := Set.inclusion hV'V
    let g_retr : V' → V := fun x => Set.inclusion hAV (r x)
    let η : AS_Func V' n := AS_Prism f_incl g_retr n φ + AS_FuncPullback r n ψ
    refine ⟨V', hV'_open, hAV', hV'V, ?_⟩
    change (Submodule.Quotient.mk ⟨Submodule.Quotient.mk (AS_FuncPullback f_incl (n + 1) φ), _⟩ : AS_Cohom V' (n + 1)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨Submodule.Quotient.mk η, ?_⟩
    change Submodule.Quotient.mk (AS_Coboundary V' n η) =
      Submodule.Quotient.mk (AS_FuncPullback f_incl (n + 1) φ)
    rw [Submodule.Quotient.eq]
    change IsLocallyZero V' (n + 1) (AS_Coboundary V' n η - AS_FuncPullback f_incl (n + 1) φ)
    refine ⟨Set.range (fun j : ι => (Subtype.val : V' → X) ⁻¹' W j), ?_, ?_, ?_⟩
    · rintro _ ⟨j, rfl⟩
      exact (hW_open j).preimage continuous_subtype_val
    · ext x
      simp only [Set.mem_sUnion, Set.mem_range, Set.mem_univ, iff_true]
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hV'_cov x.2)
      exact ⟨(Subtype.val : V' → X) ⁻¹' W j, ⟨j, rfl⟩, hxj⟩
    · rintro _ ⟨j, rfl⟩ x hx
      rcases hU_mem j with ⟨U₁, hU₁, U₂, hU₂, hUj_eq⟩
      obtain ⟨WV, hWV_mem, hWV_eq⟩ := h𝒰₁X_match U₁ hU₁
      obtain ⟨WA, hWA_mem, hWA_eq⟩ := h𝒰₂X_match U₂ hU₂
      have hxU : ∀ m : Fin (n + 2), (x m).1 ∈ U j ∧ (r (x m)).1 ∈ U j :=
        fun m => hr_small j (x m) (hx m)
      -- Prism term on δφ vanishes on W j
      have hPδ : AS_Prism f_incl g_retr (n + 1) (AS_Coboundary V (n + 1) φ) x = 0 := by
        simp only [AS_Prism]
        refine Finset.sum_eq_zero (fun p _ => ?_)
        refine h𝒰₁_zero WV hWV_mem (prismTuple f_incl g_retr x p) (fun i => ?_)
        rw [← hWV_eq]
        simp only [prismTuple, Set.mem_preimage]
        split_ifs
        · have hmem := (hxU ⟨i.val, by omega⟩).1
          rw [hUj_eq] at hmem
          exact hmem.1.1
        · have hmem := (hxU ⟨i.val - 1, by omega⟩).2
          rw [hUj_eq] at hmem
          exact hmem.1.1
      -- δψ - φ|_A vanishes on r ∘ x
      have hψφ : AS_Coboundary A n ψ (r ∘ x) - φ (g_retr ∘ x) = 0 := by
        have hrxA : ∀ m : Fin (n + 2), r (x m) ∈ WA := by
          intro m
          rw [← hWA_eq]
          have hmem := (hxU m).2
          rw [hUj_eq] at hmem
          exact hmem.1.2
        exact h𝒰₂_zero WA hWA_mem (r ∘ x) hrxA
      have hprism := AS_Prism_identity f_incl g_retr n φ x
      rw [hPδ, add_zero] at hprism
      have hη_eval : AS_Coboundary V' n η x =
          AS_Coboundary V' n (AS_Prism f_incl g_retr n φ) x + AS_Coboundary A n ψ (r ∘ x) := by
        change AS_Coboundary V' n (AS_Prism f_incl g_retr n φ + AS_FuncPullback r n ψ) x = _
        rw [map_add, Pi.add_apply, AS_FuncPullback_coboundary]
        rfl
      have hψ_eq : AS_Coboundary A n ψ (r ∘ x) = φ (g_retr ∘ x) := sub_eq_zero.mp hψφ
      simp only [Pi.sub_apply]
      change AS_Coboundary V' n η x - φ (f_incl ∘ x) = 0
      rw [hη_eval, hψ_eq, hprism, add_assoc, CharTwo.add_self_eq_zero, add_zero, sub_self]

/-- Relative tautness (surjectivity) for a closed subset `A` of a compact Hausdorff space `X`. -/
private lemma AS_rel_taut_surj
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A : Set X} (hA : IsClosed A) (k : ℕ) (β : AS_RelCohom X A k) :
    ∃ (V : Set X) (_ : IsOpen V) (hAV : A ⊆ V) (β_V : AS_RelCohom X V k),
      AS_RelMap (id : X → X) continuous_id (by simpa using hAV) k β_V = β := by
  cases k with
  | zero =>
    induction β using Submodule.Quotient.induction_on with | H β =>
    rcases β with ⟨⟨c, hcA⟩, hc⟩
    induction c using Submodule.Quotient.induction_on with | H φ =>
    have hdφ : IsLocallyZero X 1 (AS_Coboundary X 0 φ) :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val hc)
    rcases hdφ with ⟨𝒰, h𝒰_open, h𝒰_cov, h𝒰_zero⟩
    have hφA : IsLocallyZero A 0 (AS_FuncPullback (Subtype.val : A → X) 0 φ) :=
      (Submodule.Quotient.mk_eq_zero _).mp hcA
    have hφA_pt : ∀ a ∈ A, φ (fun _ => a) = 0 := by
      intro a ha
      rcases hφA with ⟨𝒰_A, _, h𝒰A_cov, h𝒰A_zero⟩
      have ha' : (⟨a, ha⟩ : A) ∈ ⋃₀ 𝒰_A := by rw [h𝒰A_cov]; trivial
      rcases ha' with ⟨W, hW, haW⟩
      exact h𝒰A_zero W hW (fun _ => ⟨a, ha⟩) (fun _ => haW)
    let V : Set X := {x | φ (fun _ => x) = 0}
    have hV_open : IsOpen V := by
      rw [isOpen_iff_forall_mem_open]
      intro x hxV
      have hxU : x ∈ ⋃₀ 𝒰 := by rw [h𝒰_cov]; trivial
      rcases hxU with ⟨U, hU, hxU⟩
      refine ⟨U, ?_, h𝒰_open U hU, hxU⟩
      intro y hyU
      have hδ := h𝒰_zero U hU ![x, y] (fun j => by fin_cases j <;> assumption)
      rw [AS_Coboundary_apply, Fin.sum_univ_two] at hδ
      have h0t : φ (![x, y] ∘ (0 : Fin 2).succAbove) = φ (fun _ => y) := by
        congr 1; ext j; fin_cases j; rfl
      have h1t : φ (![x, y] ∘ (1 : Fin 2).succAbove) = φ (fun _ => x) := by
        congr 1; ext j; fin_cases j; rfl
      rw [h0t, h1t, hxV, add_zero] at hδ
      exact hδ
    have hAV : A ⊆ V := hφA_pt
    have hcV : Submodule.Quotient.mk φ ∈ AS_RelCochain X V 0 := by
      change Submodule.Quotient.mk (AS_FuncPullback (Subtype.val : V → X) 0 φ) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨{Set.univ}, by simp, by simp, fun _ _ x _ => ?_⟩
      change φ (Subtype.val ∘ x) = 0
      have hx0 : (Subtype.val ∘ x : Fin 1 → X) = fun _ => (x 0).1 := by
        ext j; fin_cases j; rfl
      rw [hx0]
      exact (x 0).2
    have hcV_coc : (AS_RelComplex X V).d 0 ⟨Submodule.Quotient.mk φ, hcV⟩ = 0 := by
      apply Subtype.ext
      exact congrArg (Subtype.val : AS_RelCochain X A 1 → AS_Cochain X 1)
        (show (AS_RelComplex X A).d 0 ⟨Submodule.Quotient.mk φ, hcA⟩ = 0 from hc)
    refine ⟨V, hV_open, hAV, (AS_RelComplex X V).mkClass 0 ⟨Submodule.Quotient.mk φ, hcV⟩ hcV_coc, ?_⟩
    rfl
  | succ n =>
    -- Diagram chase on the LES of (X, A) and (X, V)
    let jβ : AS_Cohom X (n + 1) := AS_RelToAbs X A (n + 1) β
    have hjβ_A : AS_AbsToSub X A (n + 1) jβ = 0 :=
      (AS_Pair_exact_abs_sub X A (n + 1) jβ).mpr ⟨β, rfl⟩
    -- View jβ on V₀ = Set.univ via id : X ≃ univ
    have hA_univ : A ⊆ (Set.univ : Set X) := Set.subset_univ A
    let e_univ : ↥(Set.univ : Set X) → X := Subtype.val
    let jβ_u : AS_Cohom (Set.univ : Set X) (n + 1) :=
      AS_Map e_univ continuous_subtype_val (n + 1) jβ
    have hjβ_u0 : AS_Map (Set.inclusion hA_univ) (continuous_inclusion hA_univ) (n + 1) jβ_u = 0 := by
      have hcomp :
          AS_Map (Set.inclusion hA_univ) (continuous_inclusion hA_univ) (n + 1) jβ_u =
            AS_AbsToSub X A (n + 1) jβ := by
        change ((AS_Map (Set.inclusion hA_univ) (continuous_inclusion hA_univ) (n + 1)).comp
          (AS_Map e_univ continuous_subtype_val (n + 1))) jβ = _
        rw [← AS_Map_comp]
        rfl
      rw [hcomp, hjβ_A]
    obtain ⟨V₁, hV₁_open, hAV₁, hV₁_univ, hjβ_V₁⟩ :=
      AS_taut_inj hA isOpen_univ hA_univ (n + 1) jβ_u hjβ_u0
    have hjβ_V₁' : AS_AbsToSub X V₁ (n + 1) jβ = 0 := by
      have hcomp :
          AS_Map (Set.inclusion hV₁_univ) (continuous_inclusion hV₁_univ) (n + 1) jβ_u =
            AS_AbsToSub X V₁ (n + 1) jβ := by
        change ((AS_Map (Set.inclusion hV₁_univ) (continuous_inclusion hV₁_univ) (n + 1)).comp
          (AS_Map e_univ continuous_subtype_val (n + 1))) jβ = _
        rw [← AS_Map_comp]
        rfl
      rwa [← hcomp]
    obtain ⟨β₁, hβ₁⟩ := (AS_Pair_exact_abs_sub X V₁ (n + 1) jβ).mp hjβ_V₁'
    let β₁_A : AS_RelCohom X A (n + 1) :=
      AS_RelMap (id : X → X) continuous_id (by simpa using hAV₁) (n + 1) β₁
    have hdiff_ker : AS_RelToAbs X A (n + 1) (β₁_A - β) = 0 := by
      rw [map_sub]
      have hnat := LinearMap.congr_fun
        (AS_RelToAbs_natural (id : X → X) continuous_id (by simpa using hAV₁) (n + 1)) β₁
      simp only [LinearMap.comp_apply, AS_Map_id, LinearMap.id_apply] at hnat
      change AS_RelToAbs X A (n + 1) β₁_A - jβ = 0
      rw [hnat, hβ₁, sub_self]
    obtain ⟨γ, hγ⟩ := (AS_Pair_exact_rel_abs X A n (β₁_A - β)).mp hdiff_ker
    obtain ⟨V₂, hV₂_open, hAV₂, γ₂, hγ₂⟩ := AS_taut_surj hA n γ
    let V : Set X := V₁ ∩ V₂
    have hV_open : IsOpen V := hV₁_open.inter hV₂_open
    have hAV : A ⊆ V := Set.subset_inter hAV₁ hAV₂
    have hVV₁ : V ⊆ V₁ := Set.inter_subset_left
    have hVV₂ : V ⊆ V₂ := Set.inter_subset_right
    let β₁_V : AS_RelCohom X V (n + 1) :=
      AS_RelMap (id : X → X) continuous_id (by simpa using hVV₁) (n + 1) β₁
    let γ_V : AS_Cohom V n := AS_Map (Set.inclusion hVV₂) (continuous_inclusion hVV₂) n γ₂
    let β_V : AS_RelCohom X V (n + 1) := β₁_V - AS_Connecting X V n γ_V
    refine ⟨V, hV_open, hAV, β_V, ?_⟩
    rw [map_sub]
    have h1 : AS_RelMap (id : X → X) continuous_id (by simpa using hAV) (n + 1) β₁_V = β₁_A := by
      have hc := LinearMap.congr_fun
        (AS_RelMap_comp (id : X → X) continuous_id (by simpa using hVV₁)
          (id : X → X) continuous_id (by simpa using hAV) (n + 1)) β₁
      exact hc.symm
    have h2 : AS_RelMap (id : X → X) continuous_id (by simpa using hAV) (n + 1)
        (AS_Connecting X V n γ_V) = AS_Connecting X A n γ := by
      have hnat := LinearMap.congr_fun
        (AS_Connecting_natural (id : X → X) continuous_id (by simpa using hAV) n) γ_V
      simp only [LinearMap.comp_apply] at hnat
      rw [hnat]
      congr 1
      have hcomp :
          AS_Map (Set.MapsTo.restrict id A V (fun a ha => by simpa using hAV ha))
            (continuous_id.restrict _) n γ_V =
            AS_Map (Set.inclusion hAV₂) (continuous_inclusion hAV₂) n γ₂ := by
        change ((AS_Map _ _ n).comp (AS_Map (Set.inclusion hVV₂) (continuous_inclusion hVV₂) n)) γ₂ = _
        rw [← AS_Map_comp]
        rfl
      rw [hcomp, hγ₂]
    rw [h1, h2, hγ, sub_sub_cancel]

/-- Relative tautness (injectivity) for a closed subset `A` of a compact Hausdorff space `X`. -/
private lemma AS_rel_taut_inj
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A V : Set X} (hA : IsClosed A) (hV : IsOpen V) (hAV : A ⊆ V) (k : ℕ)
    (β_V : AS_RelCohom X V k)
    (h0 : AS_RelMap (id : X → X) continuous_id (by simpa using hAV) k β_V = 0) :
    ∃ (V' : Set X) (_ : IsOpen V') (_ : A ⊆ V') (hV'V : V' ⊆ V),
      AS_RelMap (id : X → X) continuous_id (by simpa using hV'V) k β_V = 0 := by
  cases k with
  | zero =>
    refine ⟨V, hV, hAV, Set.Subset.rfl, ?_⟩
    rw [AS_RelMap_id, LinearMap.id_apply]
    induction β_V using Submodule.Quotient.induction_on with | H β_V =>
    rcases β_V with ⟨⟨c, hcV⟩, hc⟩
    induction c using Submodule.Quotient.induction_on with | H φ =>
    have h0' : (Submodule.Quotient.mk φ : AS_Cochain X 0) = 0 := by
      have h1 := ((AS_RelComplex X A).mkClass_eq_zero_iff_zero _ _).mp h0
      exact congrArg Subtype.val h1
    rw [Submodule.Quotient.mk_eq_zero]
    simp only [CochainComplexZ2.coboundaries, Submodule.mem_bot]
    apply Subtype.ext
    exact Subtype.ext h0'
  | succ n =>
    have hj0 : AS_RelToAbs X V (n + 1) β_V = 0 := by
      have hnat := LinearMap.congr_fun
        (AS_RelToAbs_natural (id : X → X) continuous_id (by simpa using hAV) (n + 1)) β_V
      simp only [LinearMap.comp_apply, AS_Map_id, LinearMap.id_apply] at hnat
      rw [← hnat, h0, map_zero]
    obtain ⟨γ_V, hγ_V⟩ := (AS_Pair_exact_rel_abs X V n β_V).mp hj0
    let γ_A : AS_Cohom A n := AS_Map (Set.inclusion hAV) (continuous_inclusion hAV) n γ_V
    have hconnA : AS_Connecting X A n γ_A = 0 := by
      have hnat := LinearMap.congr_fun
        (AS_Connecting_natural (id : X → X) continuous_id (by simpa using hAV) n) γ_V
      simp only [LinearMap.comp_apply] at hnat
      have hEq : AS_Connecting X A n γ_A =
          AS_RelMap (id : X → X) continuous_id (by simpa using hAV) (n + 1)
            (AS_Connecting X V n γ_V) := hnat.symm
      rw [hEq, hγ_V, h0]
    obtain ⟨η, hη⟩ := (AS_Pair_exact_sub_conn X A n γ_A).mp hconnA
    let η_V : AS_Cohom V n := AS_AbsToSub X V n η
    have hdiff0 : AS_Map (Set.inclusion hAV) (continuous_inclusion hAV) n (γ_V - η_V) = 0 := by
      rw [map_sub]
      have hcomp : AS_Map (Set.inclusion hAV) (continuous_inclusion hAV) n η_V =
          AS_AbsToSub X A n η := by
        change ((AS_Map (Set.inclusion hAV) (continuous_inclusion hAV) n).comp
          (AS_AbsToSub X V n)) η = _
        have hnat := LinearMap.congr_fun
          (AS_AbsToSub_natural (id : X → X) continuous_id (by simpa using hAV) n) η
        simp only [LinearMap.comp_apply, AS_Map_id, LinearMap.id_apply] at hnat
        exact hnat.symm
      rw [hcomp, hη, sub_self]
    obtain ⟨V', hV'_open, hAV', hV'V, hdiffV'⟩ := AS_taut_inj hA hV hAV n (γ_V - η_V) hdiff0
    refine ⟨V', hV'_open, hAV', hV'V, ?_⟩
    rw [← hγ_V]
    have hnat := LinearMap.congr_fun
      (AS_Connecting_natural (id : X → X) continuous_id (by simpa using hV'V) n) γ_V
    simp only [LinearMap.comp_apply] at hnat
    rw [hnat]
    have hγ_eq :
        AS_Map (Set.MapsTo.restrict id V' V (fun a ha => by simpa using hV'V ha))
          (continuous_id.restrict _) n γ_V = AS_AbsToSub X V' n η := by
      have hsub0 : AS_Map (Set.inclusion hV'V) (continuous_inclusion hV'V) n γ_V =
          AS_Map (Set.inclusion hV'V) (continuous_inclusion hV'V) n η_V :=
        sub_eq_zero.mp (by rw [← map_sub]; exact hdiffV')
      have hcomp : AS_Map (Set.inclusion hV'V) (continuous_inclusion hV'V) n η_V =
          AS_AbsToSub X V' n η := by
        have hnat' := LinearMap.congr_fun
          (AS_AbsToSub_natural (id : X → X) continuous_id (by simpa using hV'V) n) η
        simp only [LinearMap.comp_apply, AS_Map_id, LinearMap.id_apply] at hnat'
        exact hnat'.symm
      rw [← hcomp]
      exact hsub0
    rw [hγ_eq]
    exact (AS_Pair_exact_sub_conn X V' n _).mpr ⟨η, rfl⟩

/-- Open image lemma for a closed map inducing a bijection `Aᶜ → Bᶜ`:
for any open `O ⊆ X`, `f '' (O ∩ Aᶜ)` is open in `Y`. -/
private lemma isOpen_image_inter_compl
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y]
    {A : Set X} {B : Set Y} (hB : IsClosed B)
    (f : X → Y) (hf : Continuous f) (hAB : f '' A ⊆ B)
    (hbij : Set.BijOn f Aᶜ Bᶜ) {O : Set X} (hO : IsOpen O) :
    IsOpen (f '' (O ∩ Aᶜ)) := by
  have hcompl : (f '' (O ∩ Aᶜ))ᶜ = B ∪ f '' Oᶜ := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_image, Set.mem_inter_iff]
    constructor
    · intro hy
      by_cases hyB : y ∈ B
      · exact Or.inl hyB
      · right
        obtain ⟨x, hxA, rfl⟩ := hbij.2.2 hyB
        refine ⟨x, ?_, rfl⟩
        intro hxO
        exact hy ⟨x, ⟨hxO, hxA⟩, rfl⟩
    · rintro (hyB | ⟨x, hxO, rfl⟩) ⟨x', ⟨hx'O, hx'A⟩, hfx⟩
      · have : f x' ∈ Bᶜ := hbij.1 hx'A
        rw [hfx] at this
        exact this hyB
      · by_cases hxA : x ∈ A
        · have hfB : f x ∈ B := hAB ⟨x, hxA, rfl⟩
          have hfBc : f x' ∈ Bᶜ := hbij.1 hx'A
          rw [hfx] at hfBc
          exact hfBc hfB
        · have heq : x' = x := hbij.2.1 hx'A hxA hfx
          rw [heq] at hx'O
          exact hxO hx'O
  rw [← isClosed_compl_iff, hcompl]
  exact hB.union ((hO.isClosed_compl.isCompact.image hf).isClosed)

/-- Cochain-level excision isomorphism on open neighborhoods `W ⊇ B` and `V = f ⁻¹' W`. -/
private lemma AS_relCochain_nbhd_bijective
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {A : Set X} {B : Set Y} (hB : IsClosed B)
    (f : X → Y) (hf : Continuous f) (hAB : f '' A ⊆ B)
    (hbij : Set.BijOn f Aᶜ Bᶜ)
    {W : Set Y} (hW : IsOpen W) (hBW : B ⊆ W) (k : ℕ) :
    Function.Bijective
      ((AS_RelCochainMap (A := f ⁻¹' W) (B := W) f hf (Set.image_preimage_subset f W)).f k) := by
  classical
  let V : Set X := f ⁻¹' W
  have hAV : A ⊆ V := fun a ha => hBW (hAB ⟨a, ha, rfl⟩)
  have hpre : f ⁻¹' Bᶜ = Aᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_compl_iff]
    constructor
    · intro hfx hxA
      exact hfx (hAB ⟨x, hxA, rfl⟩)
    · intro hxA
      exact hbij.1 hxA
  constructor
  · -- Injectivity
    intro c₁ c₂ hEq
    suffices hker : ∀ c : AS_RelCochain Y W k,
        (AS_RelCochainMap (A := V) (B := W) f hf (Set.image_preimage_subset f W)).f k c = 0 →
        c = 0 by
      have := hker (c₁ - c₂) (by rw [map_sub, hEq, sub_self])
      exact sub_eq_zero.mp this
    intro c hc
    rcases c with ⟨c, hcW⟩
    induction c using Submodule.Quotient.induction_on with | H ψ =>
    apply Subtype.ext
    change (Submodule.Quotient.mk ψ : AS_Cochain Y k) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change IsLocallyZero Y k ψ
    have hfψ : IsLocallyZero X k (AS_FuncPullback f k ψ) :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val hc)
    have hψW : IsLocallyZero W k (AS_FuncPullback (Subtype.val : W → Y) k ψ) :=
      (Submodule.Quotient.mk_eq_zero _).mp hcW
    rcases hfψ with ⟨𝒰_X, h𝒰X_open, h𝒰X_cov, h𝒰X_zero⟩
    rcases hψW with ⟨𝒱_W, h𝒱W_open, h𝒱W_cov, h𝒱W_zero⟩
    obtain ⟨𝒱, h𝒱_open, h𝒱_cov, h𝒱_match⟩ := lift_subspace_open_cover h𝒱W_open h𝒱W_cov
    let 𝒲 : Set (Set Y) :=
      {O | ∃ O₀ ∈ 𝒱, O = O₀ ∩ W} ∪ {O | ∃ U ∈ 𝒰_X, O = f '' (U ∩ Aᶜ)}
    refine ⟨𝒲, ?_, ?_, ?_⟩
    · rintro O (⟨O₀, hO₀, rfl⟩ | ⟨U, hU, rfl⟩)
      · exact (h𝒱_open O₀ hO₀).inter hW
      · exact isOpen_image_inter_compl hB f hf hAB hbij (h𝒰X_open U hU)
    · ext y
      simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      by_cases hyB : y ∈ B
      · obtain ⟨O₀, hO₀, hyO₀⟩ := h𝒱_cov (hBW hyB)
        exact ⟨O₀ ∩ W, Or.inl ⟨O₀, hO₀, rfl⟩, hyO₀, hBW hyB⟩
      · obtain ⟨x, hxA, rfl⟩ := hbij.2.2 hyB
        have hxU : x ∈ ⋃₀ 𝒰_X := by rw [h𝒰X_cov]; trivial
        rcases hxU with ⟨U, hU, hxU⟩
        exact ⟨f '' (U ∩ Aᶜ), Or.inr ⟨U, hU, rfl⟩, x, ⟨hxU, hxA⟩, rfl⟩
    · rintro O (⟨O₀, hO₀, rfl⟩ | ⟨U, hU, rfl⟩) y hy
      · obtain ⟨OW, hOW_mem, hOW_eq⟩ := h𝒱_match O₀ hO₀
        let yW : Fin (k + 1) → W := fun j => ⟨y j, (hy j).2⟩
        have hyOW : ∀ j, yW j ∈ OW := fun j => by rw [← hOW_eq]; exact (hy j).1
        exact h𝒱W_zero OW hOW_mem yW hyOW
      · have hpre_ex : ∀ j, ∃ x ∈ U ∩ Aᶜ, f x = y j := fun j => hy j
        choose x hxU hfx using hpre_ex
        have hcomp : y = f ∘ x := by ext j; exact (hfx j).symm
        rw [hcomp]
        exact h𝒰X_zero U hU x (fun j => (hxU j).1)
  · -- Surjectivity
    intro c
    rcases c with ⟨c, hcV⟩
    induction c using Submodule.Quotient.induction_on with | H φ =>
    have hφV : IsLocallyZero V k (AS_FuncPullback (Subtype.val : V → X) k φ) :=
      (Submodule.Quotient.mk_eq_zero _).mp hcV
    rcases hφV with ⟨𝒰_V, h𝒰V_open, h𝒰V_cov, h𝒰V_zero⟩
    obtain ⟨𝒰, h𝒰_open, h𝒰_cov, h𝒰_match⟩ := lift_subspace_open_cover h𝒰V_open h𝒰V_cov
    -- By normality of compact Hausdorff Y, pick open W' with B ⊆ W' and closure W' ⊆ W
    obtain ⟨W', hW'_open, hBW', hclW'⟩ := normal_exists_closure_subset hB hW hBW
    let ψ : AS_Func Y k := fun y =>
      if hy : ∀ j, y j ∈ (closure W')ᶜ then
        φ (fun j => Classical.choose
          (hbij.2.2 (show y j ∈ Bᶜ from fun hB_mem => hy j (subset_closure (hBW' hB_mem)))))
      else 0
    have hinv_eq : ∀ {y : Y} (hy : y ∈ Bᶜ) {x : X}, x ∈ Aᶜ → f x = y →
        Classical.choose (hbij.2.2 hy) = x := by
      intro y hy x hxA hfx
      have hspec := Classical.choose_spec (hbij.2.2 hy)
      exact hbij.2.1 hspec.1 hxA (hspec.2.trans hfx.symm)
    -- Check 1: ψ|_W is locally zero on W
    have hψW : Submodule.Quotient.mk ψ ∈ AS_RelCochain Y W k := by
      change Submodule.Quotient.mk (AS_FuncPullback (Subtype.val : W → Y) k ψ) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      change IsLocallyZero W k (AS_FuncPullback (Subtype.val : W → Y) k ψ)
      let 𝒲_W : Set (Set W) :=
        {(Subtype.val : W → Y) ⁻¹' W'} ∪
        {O | ∃ U ∈ 𝒰, O = (Subtype.val : W → Y) ⁻¹' (f '' (U ∩ Aᶜ))}
      refine ⟨𝒲_W, ?_, ?_, ?_⟩
      · rintro O (rfl | ⟨U, hU, rfl⟩)
        · exact hW'_open.preimage continuous_subtype_val
        · exact (isOpen_image_inter_compl hB f hf hAB hbij (h𝒰_open U hU)).preimage
            continuous_subtype_val
      · ext y
        simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
        by_cases hyB : y.1 ∈ B
        · exact ⟨(Subtype.val : W → Y) ⁻¹' W', Or.inl rfl, hBW' hyB⟩
        · obtain ⟨x, hxA, hfx⟩ := hbij.2.2 hyB
          have hxV : x ∈ V := by
            change f x ∈ W
            rw [hfx]
            exact y.2
          obtain ⟨U, hU, hxU⟩ := h𝒰_cov hxV
          refine ⟨(Subtype.val : W → Y) ⁻¹' (f '' (U ∩ Aᶜ)), Or.inr ⟨U, hU, rfl⟩, ?_⟩
          exact ⟨x, ⟨hxU, hxA⟩, hfx⟩
      · rintro O (rfl | ⟨U, hU, rfl⟩) y hy
        · simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk, ψ, Function.comp_apply]
          split_ifs with hall
          · exact absurd (subset_closure (show (y 0).1 ∈ W' from hy 0)) (hall 0)
          · rfl
        · simp only [AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk, ψ, Function.comp_apply]
          split_ifs with hall
          · obtain ⟨UV, hUV_mem, hUV_eq⟩ := h𝒰_match U hU
            have hpre_ex : ∀ j, ∃ x ∈ U ∩ Aᶜ, f x = (y j).1 := fun j => hy j
            choose x hxU hfx using hpre_ex
            have hchoose : (fun j => Classical.choose (hbij.2.2
                (show (y j).1 ∈ Bᶜ from fun hB_mem => hall j (subset_closure (hBW' hB_mem))))) = x := by
              ext j
              exact hinv_eq (fun hB_mem => hall j (subset_closure (hBW' hB_mem))) (hxU j).2 (hfx j)
            rw [hchoose]
            let xV : Fin (k + 1) → V := fun j => ⟨x j, by change f (x j) ∈ W; rw [hfx j]; exact (y j).2⟩
            have hxUV : ∀ j, xV j ∈ UV := fun j => by rw [← hUV_eq]; exact (hxU j).1
            exact h𝒰V_zero UV hUV_mem xV hxUV
          · rfl
    -- Check 2: f* ψ = φ in AS_Cochain X k
    refine ⟨⟨Submodule.Quotient.mk ψ, hψW⟩, ?_⟩
    apply Subtype.ext
    change Submodule.Quotient.mk (AS_FuncPullback f k ψ) = Submodule.Quotient.mk φ
    rw [Submodule.Quotient.eq]
    change IsLocallyZero X k (AS_FuncPullback f k ψ - φ)
    let K : Set X := f ⁻¹' (closure W')
    have hK_closed : IsClosed K := isClosed_closure.preimage hf
    have hKV : K ⊆ V := fun x hx => hclW' hx
    let 𝒲_X : Set (Set X) := {Kᶜ} ∪ {O | ∃ U ∈ 𝒰, O = U ∩ V}
    refine ⟨𝒲_X, ?_, ?_, ?_⟩
    · rintro O (rfl | ⟨U, hU, rfl⟩)
      · exact hK_closed.isOpen_compl
      · exact (h𝒰_open U hU).inter (hW.preimage hf)
    · ext x
      simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      by_cases hxK : x ∈ K
      · obtain ⟨U, hU, hxU⟩ := h𝒰_cov (hKV hxK)
        exact ⟨U ∩ V, Or.inr ⟨U, hU, rfl⟩, hxU, hKV hxK⟩
      · exact ⟨Kᶜ, Or.inl rfl, hxK⟩
    · rintro O (rfl | ⟨U, hU, rfl⟩) x hx
      · simp only [Pi.sub_apply, AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk, ψ,
          Function.comp_apply]
        have hall : ∀ j, f (x j) ∈ (closure W')ᶜ := fun j => hx j
        rw [dite_eq_left_of_eq_true (eq_true hall)]
        have hchoose : (fun j => Classical.choose (hbij.2.2
            (show f (x j) ∈ Bᶜ from fun hB_mem => hall j (subset_closure (hBW' hB_mem))))) = x := by
          ext j
          have hxjA : x j ∈ Aᶜ := fun hxA => hall j (subset_closure (hBW' (hAB ⟨x j, hxA, rfl⟩)))
          exact hinv_eq (fun hB_mem => hall j (subset_closure (hBW' hB_mem))) hxjA rfl
        rw [hchoose, sub_self]
      · obtain ⟨UV, hUV_mem, hUV_eq⟩ := h𝒰_match U hU
        let xV : Fin (k + 1) → V := fun j => ⟨x j, (hx j).2⟩
        have hxUV : ∀ j, xV j ∈ UV := fun j => by rw [← hUV_eq]; exact (hx j).1
        have hφx : φ x = 0 := h𝒰V_zero UV hUV_mem xV hxUV
        simp only [Pi.sub_apply, AS_FuncPullback, LinearMap.coe_mk, AddHom.coe_mk, ψ,
          Function.comp_apply, hφx, sub_zero]
        split_ifs with hall
        · have hchoose : (fun j => Classical.choose (hbij.2.2
              (show f (x j) ∈ Bᶜ from fun hB_mem => hall j (subset_closure (hBW' hB_mem))))) = x := by
            ext j
            have hxjA : x j ∈ Aᶜ := fun hxA => hall j (subset_closure (hBW' (hAB ⟨x j, hxA, rfl⟩)))
            exact hinv_eq (fun hB_mem => hall j (subset_closure (hBW' hB_mem))) hxjA rfl
          rw [hchoose, hφx]
        · rfl

/-- Cofinality of preimage neighborhoods: for any open `V ⊇ A`, there exists an open `W ⊇ B`
with `f ⁻¹' W ⊆ V`. -/
private lemma exists_open_nbhd_preimage_subset
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y]
    {A : Set X} {B : Set Y}
    (f : X → Y) (hf : Continuous f) (hbij : Set.BijOn f Aᶜ Bᶜ)
    {V : Set X} (hV : IsOpen V) (hAV : A ⊆ V) :
    ∃ (W : Set Y), IsOpen W ∧ B ⊆ W ∧ f ⁻¹' W ⊆ V := by
  let W : Set Y := (f '' Vᶜ)ᶜ
  refine ⟨W, ?_, ?_, ?_⟩
  · exact (hV.isClosed_compl.isCompact.image hf).isClosed.isOpen_compl
  · intro y hyB ⟨x, hxV, hfx⟩
    have hxA : x ∈ Aᶜ := fun hxA => hxV (hAV hxA)
    have hfxBc : f x ∈ Bᶜ := hbij.1 hxA
    rw [hfx] at hfxBc
    exact hfxBc hyB
  · intro x hx
    by_contra hxV
    exact hx ⟨x, hxV, rfl⟩

/-- **Strong Excision for Compact Hausdorff Pairs (Spanier Theorem 6.6.5)**:
Let `X, Y` be compact Hausdorff spaces, `A ⊆ X` and `B ⊆ Y` closed subsets, and `f : X → Y` a
continuous map with `f '' A ⊆ B` that maps `X \ A` bijectively onto `Y \ B`. Then `f*` induces
an isomorphism `H̄^k(Y, B; ZMod 2) ≃ H̄^k(X, A; ZMod 2)` in every degree `k : ℕ`. -/
theorem AS_strong_excision
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {A : Set X} {B : Set Y} (hA : IsClosed A) (hB : IsClosed B)
    (f : X → Y) (hf : Continuous f) (hAB : f '' A ⊆ B)
    (hbij : Set.BijOn f Aᶜ Bᶜ) (k : ℕ) :
    Function.Bijective (AS_RelMap f hf hAB k) := by
  have hnbhd_bij : ∀ (W : Set Y) (_ : IsOpen W) (_ : B ⊆ W),
      Function.Bijective
        (AS_RelMap (A := f ⁻¹' W) (B := W) f hf (Set.image_preimage_subset f W) k) := by
    intro W hW hBW
    exact CochainComplexZ2.Hom.mapCohomology_bijective_of_bijective
      (AS_RelCochainMap (A := f ⁻¹' W) (B := W) f hf (Set.image_preimage_subset f W))
      (fun m => AS_relCochain_nbhd_bijective hB f hf hAB hbij hW hBW m) k
  constructor
  · -- Injectivity
    intro α₁ α₂ hEq
    suffices hker : ∀ α : AS_RelCohom Y B k, AS_RelMap f hf hAB k α = 0 → α = 0 by
      exact sub_eq_zero.mp (hker (α₁ - α₂) (by rw [map_sub, hEq, sub_self]))
    intro α hα0
    obtain ⟨W, hW_open, hBW, α_W, hαW⟩ := AS_rel_taut_surj hB k α
    have hA_preW : A ⊆ f ⁻¹' W := fun a ha => hBW (hAB ⟨a, ha, rfl⟩)
    let β_W : AS_RelCohom X (f ⁻¹' W) k :=
      AS_RelMap (A := f ⁻¹' W) (B := W) f hf (Set.image_preimage_subset f W) k α_W
    have hβW_A : AS_RelMap (id : X → X) continuous_id (by simpa using hA_preW) k β_W = 0 := by
      have hcomp1 := LinearMap.congr_fun
        (AS_RelMap_comp (A := A) (B := f ⁻¹' W) (C := W)
          f hf (Set.image_preimage_subset f W)
          (id : X → X) continuous_id (by simpa using hA_preW) k) α_W
      have hcomp2 := LinearMap.congr_fun
        (AS_RelMap_comp (A := A) (B := B) (C := W)
          (id : Y → Y) continuous_id (by simpa using hBW)
          f hf hAB k) α_W
      simp only [LinearMap.comp_apply] at hcomp1 hcomp2
      have hEq_f : (f ∘ id : X → Y) = (id ∘ f : X → Y) := rfl
      change AS_RelMap (id : X → X) continuous_id (by simpa using hA_preW) k
        (AS_RelMap f hf (Set.image_preimage_subset f W) k α_W) = 0
      rw [← hcomp1]
      have hsame : AS_RelMap (A := A) (B := W) (f ∘ id) (hf.comp continuous_id)
          (by rintro _ ⟨a, ha, rfl⟩; exact hBW (hAB ⟨a, ha, rfl⟩)) k α_W =
          AS_RelMap (A := A) (B := W) (id ∘ f) (continuous_id.comp hf)
          (by rintro _ ⟨a, ha, rfl⟩; exact hBW (hAB ⟨a, ha, rfl⟩)) k α_W := rfl
      rw [hsame, hcomp2, hαW, hα0]
    obtain ⟨V, hV_open, hAV, hV_preW, hβV0⟩ :=
      AS_rel_taut_inj hA (hW_open.preimage hf) hA_preW k β_W hβW_A
    obtain ⟨W₀, hW₀_open, hBW₀, hpreW₀_V⟩ := exists_open_nbhd_preimage_subset f hf hbij hV_open hAV
    let W' : Set Y := W ∩ W₀
    have hW'_open : IsOpen W' := hW_open.inter hW₀_open
    have hBW' : B ⊆ W' := Set.subset_inter hBW hBW₀
    have hW'W : W' ⊆ W := Set.inter_subset_left
    have hpreW'_V : f ⁻¹' W' ⊆ V := fun x hx => hpreW₀_V hx.2
    let α_W' : AS_RelCohom Y W' k :=
      AS_RelMap (id : Y → Y) continuous_id (by simpa using hW'W) k α_W
    have hfαW' : AS_RelMap (A := f ⁻¹' W') (B := W') f hf (Set.image_preimage_subset f W') k α_W' = 0 := by
      have hcomp1 := LinearMap.congr_fun
        (AS_RelMap_comp (A := f ⁻¹' W') (B := W') (C := W)
          (id : Y → Y) continuous_id (by simpa using hW'W)
          f hf (Set.image_preimage_subset f W') k) α_W
      have hcomp2 := LinearMap.congr_fun
        (AS_RelMap_comp (A := f ⁻¹' W') (B := V) (C := f ⁻¹' W)
          (id : X → X) continuous_id (by simpa using hV_preW)
          (id : X → X) continuous_id (by simpa using hpreW'_V) k) β_W
      have hpreW'_preW : f ⁻¹' W' ⊆ f ⁻¹' W := fun x hx => hV_preW (hpreW'_V hx)
      have hcomp3 := LinearMap.congr_fun
        (AS_RelMap_comp (A := f ⁻¹' W') (B := f ⁻¹' W) (C := W)
          f hf (Set.image_preimage_subset f W)
          (id : X → X) continuous_id (by simpa using hpreW'_preW) k) α_W
      simp only [LinearMap.comp_apply] at hcomp1 hcomp2 hcomp3
      change AS_RelMap f hf (Set.image_preimage_subset f W') k
        (AS_RelMap (id : Y → Y) continuous_id (by simpa using hW'W) k α_W) = 0
      rw [← hcomp1]
      have hsame : AS_RelMap (A := f ⁻¹' W') (B := W) (id ∘ f) (continuous_id.comp hf)
          (by rintro _ ⟨a, ha, rfl⟩; exact hW'W ha) k α_W =
          AS_RelMap (A := f ⁻¹' W') (B := W) (f ∘ id) (hf.comp continuous_id)
          (by rintro _ ⟨a, ha, rfl⟩; exact hW'W ha) k α_W := rfl
      rw [hsame, hcomp3]
      change AS_RelMap (A := f ⁻¹' W') (B := f ⁻¹' W) (id ∘ id) (continuous_id.comp continuous_id) _ k β_W = 0
      rw [hcomp2, hβV0, map_zero]
    have hαW'0 : α_W' = 0 := (hnbhd_bij W' hW'_open hBW').1 (by rw [hfαW', map_zero])
    have hcomp_B := LinearMap.congr_fun
      (AS_RelMap_comp (A := B) (B := W') (C := W)
        (id : Y → Y) continuous_id (by simpa using hW'W)
        (id : Y → Y) continuous_id (by simpa using hBW') k) α_W
    simp only [LinearMap.comp_apply] at hcomp_B
    rw [← hαW]
    change AS_RelMap (A := B) (B := W) (id ∘ id) (continuous_id.comp continuous_id) _ k α_W = 0
    rw [hcomp_B]
    change AS_RelMap (id : Y → Y) continuous_id (by simpa using hBW') k α_W' = 0
    rw [hαW'0, map_zero]
  · -- Surjectivity
    intro β
    obtain ⟨V, hV_open, hAV, β_V, hβV⟩ := AS_rel_taut_surj hA k β
    obtain ⟨W, hW_open, hBW, hpreW_V⟩ := exists_open_nbhd_preimage_subset f hf hbij hV_open hAV
    have hA_preW : A ⊆ f ⁻¹' W := fun a ha => hBW (hAB ⟨a, ha, rfl⟩)
    let β_preW : AS_RelCohom X (f ⁻¹' W) k :=
      AS_RelMap (id : X → X) continuous_id (by simpa using hpreW_V) k β_V
    obtain ⟨α_W, hαW⟩ := (hnbhd_bij W hW_open hBW).2 β_preW
    let α : AS_RelCohom Y B k :=
      AS_RelMap (id : Y → Y) continuous_id (by simpa using hBW) k α_W
    refine ⟨α, ?_⟩
    have hcomp1 := LinearMap.congr_fun
      (AS_RelMap_comp (A := A) (B := B) (C := W)
        (id : Y → Y) continuous_id (by simpa using hBW)
        f hf hAB k) α_W
    have hcomp2 := LinearMap.congr_fun
      (AS_RelMap_comp (A := A) (B := f ⁻¹' W) (C := W)
        f hf (Set.image_preimage_subset f W)
        (id : X → X) continuous_id (by simpa using hA_preW) k) α_W
    have hcomp3 := LinearMap.congr_fun
      (AS_RelMap_comp (A := A) (B := f ⁻¹' W) (C := V)
        (id : X → X) continuous_id (by simpa using hpreW_V)
        (id : X → X) continuous_id (by simpa using hA_preW) k) β_V
    simp only [LinearMap.comp_apply] at hcomp1 hcomp2 hcomp3
    change AS_RelMap f hf hAB k
      (AS_RelMap (id : Y → Y) continuous_id (by simpa using hBW) k α_W) = β
    rw [← hcomp1]
    have hsame : AS_RelMap (A := A) (B := W) (id ∘ f) (continuous_id.comp hf)
        (by rintro _ ⟨a, ha, rfl⟩; exact hBW (hAB ⟨a, ha, rfl⟩)) k α_W =
        AS_RelMap (A := A) (B := W) (f ∘ id) (hf.comp continuous_id)
        (by rintro _ ⟨a, ha, rfl⟩; exact hBW (hAB ⟨a, ha, rfl⟩)) k α_W := rfl
    rw [hsame, hcomp2, hαW]
    change AS_RelMap (id : X → X) continuous_id (by simpa using hA_preW) k
      (AS_RelMap (id : X → X) continuous_id (by simpa using hpreW_V) k β_V) = β
    rw [← hcomp3]
    exact hβV

end StrongExcision

end ScottishBook166
