import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Bases

/-!
# Classification of Connected 1-Manifolds Without Boundary

Proves the topological classification theorem for connected second-countable Hausdorff
1-manifolds without boundary (following Gale 1987):
every such manifold is homeomorphic to either `ℝ` or `Circle`.
-/

namespace ScottishBook166

open Set Filter Topology

namespace OneManifoldClass

/-! ## Section 1: Elementary homeomorphisms on `ℝ` and `Circle` -/

/-- `EuclideanSpace ℝ (Fin 1)` is homeomorphic to `ℝ`. -/
noncomputable def euclid1HomeomorphReal : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)

/-- Strictly increasing homeomorphism `ℝ ≃ₜ Ioo (-1 : ℝ) 1` via `x ↦ x / (1 + |x|)`. -/
noncomputable def realHomeomorphIooNegOneOne : ℝ ≃ₜ Ioo (-1 : ℝ) 1 where
  toFun x := ⟨x / (1 + |x|), by
    have hpos : (0 : ℝ) < 1 + |x| := by positivity
    constructor
    · rw [lt_div_iff₀ hpos]
      linarith [neg_abs_le x]
    · rw [div_lt_iff₀ hpos]
      linarith [le_abs_self x]⟩
  invFun y := y.1 / (1 - |y.1|)
  left_inv x := by
    have hpos : (0 : ℝ) < 1 + |x| := by positivity
    have habs : |x / (1 + |x|)| = |x| / (1 + |x|) := by
      rw [abs_div, abs_of_pos hpos]
    simp only [habs]
    have h1 : 1 - |x| / (1 + |x|) = 1 / (1 + |x|) := by
      field_simp
      ring
    rw [h1]
    field_simp
  right_inv y := by
    ext
    have hy1 : |y.1| < 1 := abs_lt.mpr y.2
    have hpos : (0 : ℝ) < 1 - |y.1| := by linarith
    have habs : |y.1 / (1 - |y.1|)| = |y.1| / (1 - |y.1|) := by
      rw [abs_div, abs_of_pos hpos]
    simp only [habs]
    have h1 : 1 + |y.1| / (1 - |y.1|) = 1 / (1 - |y.1|) := by
      field_simp
      ring
    rw [h1]
    field_simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_id.div (continuous_const.add continuous_abs) (fun x => by positivity)
  continuous_invFun := by
    refine continuous_subtype_val.div
      (continuous_const.sub (continuous_abs.comp continuous_subtype_val)) ?_
    intro y
    have hy1 : |y.1| < 1 := abs_lt.mpr y.2
    linarith

lemma realHomeomorphIooNegOneOne_strictMono :
    StrictMono (fun x => (realHomeomorphIooNegOneOne x : ℝ)) := by
  intro x y hxy
  change x / (1 + |x|) < y / (1 + |y|)
  have hx : (0 : ℝ) < 1 + |x| := by positivity
  have hy : (0 : ℝ) < 1 + |y| := by positivity
  rw [div_lt_div_iff₀ hx hy]
  by_cases hx0 : 0 ≤ x <;> by_cases hy0 : 0 ≤ y
  · rw [abs_of_nonneg hx0, abs_of_nonneg hy0]; nlinarith
  · linarith
  · rw [abs_of_neg (not_le.mp hx0), abs_of_nonneg hy0]; nlinarith
  · rw [abs_of_neg (not_le.mp hx0), abs_of_neg (not_le.mp hy0)]; nlinarith

/-- Order isomorphism `ℝ ≃o Ioo a b` for `a < b`. -/
noncomputable def realOrderIsoIoo {a b : ℝ} (hab : a < b) : ℝ ≃o Ioo a b := by
  let scale : Ioo (-1 : ℝ) 1 ≃o Ioo a b :=
    { toFun := fun t => ⟨(a + b) / 2 + (b - a) / 2 * t.1, by
        constructor <;> nlinarith [t.2.1, t.2.2]⟩
      invFun := fun u => ⟨(2 * u.1 - (a + b)) / (b - a), by
        have hba : 0 < b - a := sub_pos.mpr hab
        constructor
        · rw [lt_div_iff₀ hba]; linarith [u.2.1]
        · rw [div_lt_iff₀ hba]; linarith [u.2.2]⟩
      left_inv := fun t => by
        ext; have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'; field_simp; ring
      right_inv := fun u => by
        ext; have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'; field_simp; ring
      map_rel_iff' := by
        intro t₁ t₂
        change (a + b) / 2 + (b - a) / 2 * t₁.1 ≤ (a + b) / 2 + (b - a) / 2 * t₂.1 ↔ t₁.1 ≤ t₂.1
        constructor <;> intro h <;> nlinarith }
  let e1 : ℝ ≃o Ioo (-1 : ℝ) 1 :=
    { toEquiv := realHomeomorphIooNegOneOne.toEquiv
      map_rel_iff' := by
        intro x y
        exact realHomeomorphIooNegOneOne_strictMono.le_iff_le }
  exact e1.trans scale

/-- Homeomorphism `ℝ ≃ₜ Ioo a b` for `a < b`. -/
noncomputable def realHomeomorphIoo {a b : ℝ} (hab : a < b) : ℝ ≃ₜ Ioo a b :=
  (realOrderIsoIoo hab).toHomeomorph

/-- Order isomorphism `Ioi a ≃o ℝ` via `log (x - a)`. -/
noncomputable def ioiOrderIsoReal (a : ℝ) : Ioi a ≃o ℝ where
  toFun x := Real.log (x.1 - a)
  invFun y := ⟨a + Real.exp y, by change a < a + Real.exp y; linarith [Real.exp_pos y]⟩
  left_inv x := by
    ext
    have hx : 0 < x.1 - a := sub_pos.mpr x.2
    simp [Real.exp_log hx]
  right_inv y := by
    simp [Real.log_exp]
  map_rel_iff' := by
    intro x y
    have hx : 0 < x.1 - a := sub_pos.mpr x.2
    have hy : 0 < y.1 - a := sub_pos.mpr y.2
    change Real.log (x.1 - a) ≤ Real.log (y.1 - a) ↔ x.1 ≤ y.1
    rw [Real.log_le_log_iff hx hy]
    constructor <;> intro h <;> linarith

/-- Order isomorphism `Iio b ≃o ℝ` via `-log (b - x)`. -/
noncomputable def iioOrderIsoReal (b : ℝ) : Iio b ≃o ℝ where
  toFun x := -Real.log (b - x.1)
  invFun y := ⟨b - Real.exp (-y), by change b - Real.exp (-y) < b; linarith [Real.exp_pos (-y)]⟩
  left_inv x := by
    ext
    have hx : 0 < b - x.1 := sub_pos.mpr x.2
    simp [Real.exp_log hx]
  right_inv y := by
    simp [Real.log_exp]
  map_rel_iff' := by
    intro x y
    have hx : 0 < b - x.1 := sub_pos.mpr x.2
    have hy : 0 < b - y.1 := sub_pos.mpr y.2
    change -Real.log (b - x.1) ≤ -Real.log (b - y.1) ↔ x.1 ≤ y.1
    rw [neg_le_neg_iff, Real.log_le_log_iff hy hx]
    constructor <;> intro h <;> linarith

/-! ## Section 2: Open connected subsets of `ℝ` and monotonicity -/

/-- Every nonempty open preconnected subset of `ℝ` is an open interval (`univ`, `Ioi`, `Iio`, or `Ioo`). -/
lemma open_preconnected_real_cases {S : Set ℝ} (hopen : IsOpen S) (hconn : IsPreconnected S)
    (hne : S.Nonempty) :
    S = univ ∨ (∃ a, S = Ioi a) ∨ (∃ b, S = Iio b) ∨ (∃ a b, a < b ∧ S = Ioo a b) := by
  by_cases hbl : BddBelow S <;> by_cases hbu : BddAbove S
  · right; right; right
    refine ⟨sInf S, sSup S, ?_, ?_⟩
    · rcases hne with ⟨x, hx⟩
      rcases Metric.isOpen_iff.mp hopen x hx with ⟨ε, hε, hball⟩
      have h1 : x - ε / 2 ∈ S := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      have h2 : x + ε / 2 ∈ S := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      have hinf : sInf S ≤ x - ε / 2 := csInf_le hbl h1
      have hsup : x + ε / 2 ≤ sSup S := le_csSup hbu h2
      linarith
    · ext x
      constructor
      · intro hx
        rcases Metric.isOpen_iff.mp hopen x hx with ⟨ε, hε, hball⟩
        have h1 : x - ε / 2 ∈ S := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
        have h2 : x + ε / 2 ∈ S := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
        constructor
        · exact lt_of_le_of_lt (csInf_le hbl h1) (by linarith)
        · exact lt_of_lt_of_le (by linarith) (le_csSup hbu h2)
      · rintro ⟨hx1, hx2⟩
        rcases exists_lt_of_csInf_lt hne hx1 with ⟨y, hyS, hyx⟩
        rcases exists_lt_of_lt_csSup hne hx2 with ⟨z, hzS, hxz⟩
        exact hconn.Icc_subset hyS hzS ⟨hyx.le, hxz.le⟩
  · right; left
    refine ⟨sInf S, ?_⟩
    ext x
    constructor
    · intro hx
      rcases Metric.isOpen_iff.mp hopen x hx with ⟨ε, hε, hball⟩
      have h1 : x - ε / 2 ∈ S := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      exact lt_of_le_of_lt (csInf_le hbl h1) (by linarith)
    · intro hx
      rcases exists_lt_of_csInf_lt hne hx with ⟨y, hyS, hyx⟩
      rw [not_bddAbove_iff] at hbu
      rcases hbu x with ⟨z, hzS, hxz⟩
      exact hconn.Icc_subset hyS hzS ⟨hyx.le, hxz.le⟩
  · right; right; left
    refine ⟨sSup S, ?_⟩
    ext x
    constructor
    · intro hx
      rcases Metric.isOpen_iff.mp hopen x hx with ⟨ε, hε, hball⟩
      have h2 : x + ε / 2 ∈ S := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      exact lt_of_lt_of_le (by linarith) (le_csSup hbu h2)
    · intro hx
      rcases exists_lt_of_lt_csSup hne hx with ⟨z, hzS, hxz⟩
      rw [not_bddBelow_iff] at hbl
      rcases hbl x with ⟨y, hyS, hyx⟩
      exact hconn.Icc_subset hyS hzS ⟨hyx.le, hxz.le⟩
  · left
    ext x
    simp only [mem_univ, iff_true]
    rw [not_bddBelow_iff] at hbl
    rw [not_bddAbove_iff] at hbu
    rcases hbl x with ⟨y, hyS, hyx⟩
    rcases hbu x with ⟨z, hzS, hxz⟩
    exact hconn.Icc_subset hyS hzS ⟨hyx.le, hxz.le⟩

/-- Every nonempty open preconnected subset of `ℝ` is homeomorphic to `ℝ`. -/
lemma nonempty_homeomorph_real_of_open_preconnected {S : Set ℝ} (hopen : IsOpen S)
    (hconn : IsPreconnected S) (hne : S.Nonempty) : Nonempty (S ≃ₜ ℝ) := by
  rcases open_preconnected_real_cases hopen hconn hne with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨a, b, hab, rfl⟩
  · exact ⟨Homeomorph.Set.univ ℝ⟩
  · exact ⟨(ioiOrderIsoReal a).toHomeomorph⟩
  · exact ⟨(iioOrderIsoReal b).toHomeomorph⟩
  · exact ⟨(realHomeomorphIoo hab).symm⟩

/-- On a preconnected subset `S ⊆ ℝ`, any closed interval `Icc x y` in `S` is preconnected. -/
lemma isPreconnected_Icc_subtype {S : Set ℝ} (hconn : IsPreconnected S) (x y : S) :
    IsPreconnected (Icc x y) := by
  have hsub : Icc x.1 y.1 ⊆ S := hconn.Icc_subset x.2 y.2
  have himg : (Subtype.val : S → ℝ) '' Icc x y = Icc x.1 y.1 := by
    ext t
    constructor
    · rintro ⟨⟨u, _⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
    · intro ht; exact ⟨⟨t, hsub ht⟩, ⟨ht.1, ht.2⟩, rfl⟩
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
  exact isPreconnected_Icc

/-- A continuous injective map from a preconnected subset `S ⊆ ℝ` to `ℝ` is either
`StrictMono` or `StrictAnti`. -/
lemma strictMono_or_strictAnti_of_continuous_injective {S : Set ℝ} (hconn : IsPreconnected S)
    {f : S → ℝ} (hcont : Continuous f) (hinj : Function.Injective f) :
    StrictMono f ∨ StrictAnti f := by
  have hbetween : ∀ {x y z : S}, x < y → y < z →
      (f x < f y ∧ f y < f z) ∨ (f z < f y ∧ f y < f x) := by
    intro x y z hxy hyz
    have hxy_ne : f x ≠ f y := fun h => hxy.ne (hinj h)
    have hyz_ne : f y ≠ f z := fun h => hyz.ne (hinj h)
    have hIxy : IsPreconnected (f '' Icc x y) :=
      (isPreconnected_Icc_subtype hconn x y).image f hcont.continuousOn
    have hIyz : IsPreconnected (f '' Icc y z) :=
      (isPreconnected_Icc_subtype hconn y z).image f hcont.continuousOn
    rcases lt_or_gt_of_ne hxy_ne with h1 | h1 <;> rcases lt_or_gt_of_ne hyz_ne with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exfalso
      rcases le_total (f x) (f z) with hxz | hzx
      · have hmem : f z ∈ f '' Icc x y :=
          hIxy.Icc_subset ⟨x, left_mem_Icc.mpr hxy.le, rfl⟩ ⟨y, right_mem_Icc.mpr hxy.le, rfl⟩ ⟨hxz, h2.le⟩
        rcases hmem with ⟨w, hw, hfw⟩
        have hwz : w = z := hinj hfw
        exact not_lt_of_ge (hwz ▸ hw.2) hyz
      · have hmem : f x ∈ f '' Icc y z :=
          hIyz.Icc_subset ⟨z, right_mem_Icc.mpr hyz.le, rfl⟩ ⟨y, left_mem_Icc.mpr hyz.le, rfl⟩ ⟨hzx, h1.le⟩
        rcases hmem with ⟨w, hw, hfw⟩
        have hwx : w = x := hinj hfw
        exact not_lt_of_ge (hwx ▸ hw.1) hxy
    · exfalso
      rcases le_total (f x) (f z) with hxz | hzx
      · have hmem : f x ∈ f '' Icc y z :=
          hIyz.Icc_subset ⟨y, left_mem_Icc.mpr hyz.le, rfl⟩ ⟨z, right_mem_Icc.mpr hyz.le, rfl⟩ ⟨h1.le, hxz⟩
        rcases hmem with ⟨w, hw, hfw⟩
        have hwx : w = x := hinj hfw
        exact not_lt_of_ge (hwx ▸ hw.1) hxy
      · have hmem : f z ∈ f '' Icc x y :=
          hIxy.Icc_subset ⟨y, right_mem_Icc.mpr hxy.le, rfl⟩ ⟨x, left_mem_Icc.mpr hxy.le, rfl⟩ ⟨h2.le, hzx⟩
        rcases hmem with ⟨w, hw, hfw⟩
        have hwz : w = z := hinj hfw
        exact not_lt_of_ge (hwz ▸ hw.2) hyz
    · exact Or.inr ⟨h2, h1⟩
  by_cases hmono : ∃ a b : S, a < b ∧ f a < f b
  · left
    rcases hmono with ⟨a, b, hab, hfab⟩
    have hstep : ∀ {u v w : S}, u < v → v < w → (f u < f v ↔ f v < f w) := by
      intro u v w huv hvw
      rcases hbetween huv hvw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · exact ⟨fun h => absurd h (not_lt.mpr h2.le), fun h => absurd h (not_lt.mpr h1.le)⟩
    have hpair : ∀ x y : S, x < y → f x < f y := by
      intro x y hxy
      have h_lt_a : ∀ z : S, z < a → f z < f a := fun z hza => (hstep hza hab).mpr hfab
      have h_gt_b : ∀ z : S, b < z → f b < f z := fun z hbz => (hstep hab hbz).mp hfab
      have h_mid : ∀ z : S, a < z → z < b → f a < f z ∧ f z < f b := by
        intro z haz hzb
        rcases hbetween haz hzb with h | ⟨h1, h2⟩
        · exact h
        · linarith
      have h_all_gt_a : ∀ z : S, a < z → f a < f z := by
        intro z haz
        rcases lt_trichotomy z b with hzb | rfl | hbz
        · exact (h_mid z haz hzb).1
        · exact hfab
        · exact lt_trans hfab (h_gt_b z hbz)
      rcases lt_trichotomy x a with hxa | rfl | hax
      · rcases lt_trichotomy y a with hya | rfl | hay
        · exact (hstep hxy hya).mpr (h_lt_a y hya)
        · exact h_lt_a x hxa
        · exact lt_trans (h_lt_a x hxa) (h_all_gt_a y hay)
      · exact h_all_gt_a y hxy
      · exact (hstep hax hxy).mp (h_all_gt_a x hax)
    exact fun x y hxy => hpair x y hxy
  · right
    intro x y hxy
    push Not at hmono
    exact lt_of_le_of_ne (hmono x y hxy) (fun h => hxy.ne (hinj h.symm))

/-! ## Section 3: `Circle.exp` homeomorphism on open intervals of length `≤ 2π` -/

lemma circleExp_eq_iff (x y : ℝ) :
    Circle.exp x = Circle.exp y ↔ ∃ k : ℤ, x - y = k * (2 * Real.pi) := by
  constructor
  · intro h
    have h' : Complex.exp (x * Complex.I) = Complex.exp (y * Complex.I) := by
      have := congrArg (fun z : Circle => (z : ℂ)) h
      simpa [Circle.coe_exp] using this
    rcases (Complex.exp_eq_exp_iff_exists_int).mp h' with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hk' : ((x - y : ℝ) : ℂ) * Complex.I = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination hk
    have hreal : ((x - y : ℝ) : ℂ) = ((k * (2 * Real.pi) : ℝ) : ℂ) :=
      mul_right_cancel₀ Complex.I_ne_zero hk'
    exact Complex.ofReal_injective hreal
  · rintro ⟨k, hk⟩
    apply Subtype.ext
    simp only [Circle.coe_exp]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨k, ?_⟩
    have hreal : ((x - y : ℝ) : ℂ) = ((k * (2 * Real.pi) : ℝ) : ℂ) := by exact_mod_cast hk
    have hk' : ((x - y : ℝ) : ℂ) * Complex.I = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I :=
      congrArg (· * Complex.I) hreal
    push_cast at hk'
    linear_combination hk'

lemma circleExp_injOn_Ioo {α β : ℝ} (hlen : β - α ≤ 2 * Real.pi) :
    InjOn Circle.exp (Ioo α β) := by
  intro x hx y hy hxy
  rcases (circleExp_eq_iff x y).mp hxy with ⟨k, hk⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 : -(2 * Real.pi) < x - y := by linarith [hx.1, hy.2, hlen]
  have h2 : x - y < 2 * Real.pi := by linarith [hx.2, hy.1, hlen]
  rw [hk] at h1 h2
  have hk1 : (-1 : ℝ) < k := by nlinarith
  have hk2 : (k : ℝ) < 1 := by nlinarith
  have hk0 : k = 0 := by
    have h1' : (-1 : ℤ) < k := by exact_mod_cast hk1
    have h2' : k < 1 := by exact_mod_cast hk2
    omega
  subst hk0
  simp at hk
  linarith

lemma circleExp_surjOn_Icc (α : ℝ) : Circle.exp '' Icc α (α + 2 * Real.pi) = univ := by
  ext z
  simp only [mem_image, mem_Icc, mem_univ, iff_true]
  rcases Circle.exp_surjective z with ⟨t, rfl⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(t - α) / (2 * Real.pi)⌋
  refine ⟨t - k * (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · have hle : (k : ℝ) ≤ (t - α) / (2 * Real.pi) := Int.floor_le _
    have := (le_div_iff₀ hpi).mp hle
    linarith
  · have hlt : (t - α) / (2 * Real.pi) < k + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ hpi).mp hlt
    linarith
  · rw [circleExp_eq_iff]
    exact ⟨-k, by push_cast; ring⟩

lemma isOpen_circleExp_image_Ioo {α β : ℝ} (hlen : β - α ≤ 2 * Real.pi) :
    IsOpen (Circle.exp '' Ioo α β) := by
  by_cases hab : α < β
  · have hcompl : Circle.exp '' Ioo α β = (Circle.exp '' Icc β (α + 2 * Real.pi))ᶜ := by
      ext z
      simp only [mem_compl_iff, mem_image, mem_Ioo, mem_Icc]
      constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩ ⟨y, ⟨hy1, hy2⟩, hxy⟩
        rcases (circleExp_eq_iff y x).mp hxy with ⟨k, hk⟩
        have hpi : 0 < 2 * Real.pi := by positivity
        have h1 : 0 < y - x := by linarith
        have h2 : y - x < 2 * Real.pi := by linarith
        rw [hk] at h1 h2
        have hk1 : (0 : ℝ) < k := by nlinarith
        have hk2 : (k : ℝ) < 1 := by nlinarith
        have hk1' : (0 : ℤ) < k := by exact_mod_cast hk1
        have hk2' : k < 1 := by exact_mod_cast hk2
        omega
      · intro hnot
        have hz : z ∈ Circle.exp '' Icc α (α + 2 * Real.pi) := by
          rw [circleExp_surjOn_Icc]; trivial
        rcases hz with ⟨t, ⟨ht1, ht2⟩, rfl⟩
        by_cases hta : t = α
        · exfalso
          apply hnot
          refine ⟨α + 2 * Real.pi, ⟨by linarith, le_rfl⟩, ?_⟩
          rw [hta, circleExp_eq_iff]
          exact ⟨1, by ring⟩
        · by_cases htb : β ≤ t
          · exfalso
            exact hnot ⟨t, ⟨htb, ht2⟩, rfl⟩
          · exact ⟨t, ⟨lt_of_le_of_ne ht1 (Ne.symm hta), not_le.mp htb⟩, rfl⟩
    rw [hcompl]
    exact (isCompact_Icc.image Circle.exp.continuous).isClosed.isOpen_compl
  · have hemp : Ioo α β = ∅ := Ioo_eq_empty hab
    rw [hemp, image_empty]
    exact isOpen_empty

/-- `Circle.exp` restricts to a homeomorphism `Ioo α β ≃ₜ (Circle.exp '' Ioo α β)` whenever
`β - α ≤ 2 * π`. -/
noncomputable def circleExpIooHomeomorph {α β : ℝ} (hlen : β - α ≤ 2 * Real.pi) :
    Ioo α β ≃ₜ (Circle.exp '' Ioo α β) := by
  let e : Ioo α β ≃ (Circle.exp '' Ioo α β) :=
    Equiv.ofBijective (fun x => ⟨Circle.exp x.1, ⟨x.1, x.2, rfl⟩⟩)
      ⟨fun x y h => Subtype.ext (circleExp_injOn_Ioo hlen x.2 y.2 (congrArg Subtype.val h)),
       fun ⟨z, x, hx, hz⟩ => ⟨⟨x, hx⟩, Subtype.ext hz⟩⟩
  refine
    { toEquiv := e
      continuous_toFun := Continuous.subtype_mk (Circle.exp.continuous.comp continuous_subtype_val) _
      continuous_invFun := by
        rw [continuous_def]
        intro U hU
        change IsOpen (e.symm ⁻¹' U)
        rw [← e.image_eq_preimage_symm]
        rw [isOpen_induced_iff] at hU ⊢
        rcases hU with ⟨V, hVopen, rfl⟩
        refine ⟨Circle.exp '' (V ∩ Ioo α β), ?_, ?_⟩
        · rw [isOpen_iff_forall_mem_open]
          rintro z ⟨x, ⟨hxV, hxI⟩, rfl⟩
          rcases Metric.isOpen_iff.mp (hVopen.inter isOpen_Ioo) x ⟨hxV, hxI⟩ with ⟨ε, hε, hball⟩
          have hsub : Ioo (x - ε) (x + ε) ⊆ V ∩ Ioo α β := by
            intro t ht
            exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
          have hlen' : (x + ε) - (x - ε) ≤ 2 * Real.pi := by
            have h1 : α ≤ x - ε := by
              by_contra hlt
              push Not at hlt
              have hmem := hsub (show α ∈ Ioo (x - ε) (x + ε) from ⟨hlt, by linarith [hxI.1]⟩)
              exact lt_irrefl α hmem.2.1
            have h2 : x + ε ≤ β := by
              by_contra hlt
              push Not at hlt
              have hmem := hsub (show β ∈ Ioo (x - ε) (x + ε) from ⟨by linarith [hxI.2], hlt⟩)
              exact lt_irrefl β hmem.2.2
            linarith
          exact ⟨Circle.exp '' Ioo (x - ε) (x + ε), image_mono hsub, isOpen_circleExp_image_Ioo hlen',
            ⟨x, ⟨by linarith, by linarith⟩, rfl⟩⟩
        · ext ⟨z, hz⟩
          simp only [mem_preimage, mem_image, Subtype.exists]
          constructor
          · rintro ⟨x, ⟨hxV, hxI⟩, hxz⟩
            exact ⟨x, hxI, hxV, Subtype.ext hxz⟩
          · rintro ⟨x, hxI, hxV, hxz⟩
            exact ⟨x, ⟨hxV, hxI⟩, congrArg Subtype.val hxz⟩ }

/-! ## Section 4: Gluing open charts into a homeomorphism -/

/-- If a bijection `e : X ≃ Y` restricts to homeomorphisms between open covers `{Uᵢ}` of `X`
and `{Vᵢ}` of `Y`, then `e` is a homeomorphism `X ≃ₜ Y`. -/
noncomputable def homeomorphOfOpenCover {ι : Type*} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ Y) (U : ι → Set X) (V : ι → Set Y)
    (hUopen : ∀ i, IsOpen (U i)) (hVopen : ∀ i, IsOpen (V i))
    (hUcov : ⋃ i, U i = univ) (hVcov : ⋃ i, V i = univ)
    (f : ∀ i, U i ≃ₜ V i)
    (hcompat : ∀ i (x : U i), ((f i x : V i) : Y) = e x.1) :
    X ≃ₜ Y where
  toEquiv := e
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    have hx : x ∈ ⋃ i, U i := hUcov.symm ▸ mem_univ x
    rcases mem_iUnion.mp hx with ⟨i, hxi⟩
    have hcont : ContinuousOn e (U i) := by
      have h1 : Continuous (fun u : U i => ((f i u : V i) : Y)) :=
        continuous_subtype_val.comp (f i).continuous
      rw [continuousOn_iff_continuous_domRestrict]
      exact h1.congr (fun u => hcompat i u)
    exact hcont.continuousAt ((hUopen i).mem_nhds hxi)
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro y
    have hy : y ∈ ⋃ i, V i := hVcov.symm ▸ mem_univ y
    rcases mem_iUnion.mp hy with ⟨i, hyi⟩
    have hinv_compat : ∀ v : V i, (((f i).symm v : U i) : X) = e.symm v.1 := by
      intro v
      apply e.injective
      rw [e.apply_symm_apply, ← hcompat i ((f i).symm v), (f i).apply_symm_apply]
    have hcont : ContinuousOn e.symm (V i) := by
      have h1 : Continuous (fun v : V i => (((f i).symm v : U i) : X)) :=
        continuous_subtype_val.comp (f i).symm.continuous
      rw [continuousOn_iff_continuous_domRestrict]
      exact h1.congr (fun v => hinv_compat v)
    exact hcont.continuousAt ((hVopen i).mem_nhds hyi)

/-! ## Section 5: Gluing Lemma for two interval-like open sets -/

section Gluing

/-- One-sided limit of a `StrictMono` function at a finite left endpoint. -/
lemma tendsto_sInf_of_strictMono_right {C : Set ℝ} {c : ℝ} {f : C → ℝ}
    (hf : StrictMono f) (hc_le : ∀ x : C, c < x.1)
    (hright : ∃ δ > 0, Ioo c (c + δ) ⊆ C)
    (hbl : BddBelow (range f)) :
    Tendsto f (comap Subtype.val (𝓝[>] c)) (𝓝 (sInf (range f))) := by
  rcases hright with ⟨δ, hδ, hIoo⟩
  have hne : (range f).Nonempty := ⟨f ⟨c + δ / 2, hIoo ⟨by linarith, by linarith⟩⟩, mem_range_self _⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases exists_lt_of_csInf_lt hne (by linarith : sInf (range f) < sInf (range f) + ε) with
    ⟨_, ⟨x₀, rfl⟩, hx₀⟩
  have hmem : Ioo c x₀.1 ∈ 𝓝[>] c := Ioo_mem_nhdsGT (hc_le x₀)
  refine Filter.mem_comap.mpr ⟨Ioo c x₀.1, hmem, ?_⟩
  intro x hx
  have h1 : sInf (range f) ≤ f x := csInf_le hbl (mem_range_self x)
  have h2 : f x < f x₀ := hf hx.2
  change dist (f x) (sInf (range f)) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- One-sided limit of a `StrictAnti` function at a finite left endpoint. -/
lemma tendsto_sSup_of_strictAnti_right {C : Set ℝ} {c : ℝ} {f : C → ℝ}
    (hf : StrictAnti f) (hc_le : ∀ x : C, c < x.1)
    (hright : ∃ δ > 0, Ioo c (c + δ) ⊆ C)
    (hbu : BddAbove (range f)) :
    Tendsto f (comap Subtype.val (𝓝[>] c)) (𝓝 (sSup (range f))) := by
  rcases hright with ⟨δ, hδ, hIoo⟩
  have hne : (range f).Nonempty := ⟨f ⟨c + δ / 2, hIoo ⟨by linarith, by linarith⟩⟩, mem_range_self _⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases exists_lt_of_lt_csSup hne (by linarith : sSup (range f) - ε < sSup (range f)) with
    ⟨_, ⟨x₀, rfl⟩, hx₀⟩
  have hmem : Ioo c x₀.1 ∈ 𝓝[>] c := Ioo_mem_nhdsGT (hc_le x₀)
  refine Filter.mem_comap.mpr ⟨Ioo c x₀.1, hmem, ?_⟩
  intro x hx
  have h1 : f x ≤ sSup (range f) := le_csSup hbu (mem_range_self x)
  have h2 : f x₀ < f x := hf hx.2
  change dist (f x) (sSup (range f)) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- One-sided limit of a `StrictMono` function at a finite right endpoint. -/
lemma tendsto_sSup_of_strictMono_left {C : Set ℝ} {d : ℝ} {f : C → ℝ}
    (hf : StrictMono f) (hd_ge : ∀ x : C, x.1 < d)
    (hleft : ∃ δ > 0, Ioo (d - δ) d ⊆ C)
    (hbu : BddAbove (range f)) :
    Tendsto f (comap Subtype.val (𝓝[<] d)) (𝓝 (sSup (range f))) := by
  rcases hleft with ⟨δ, hδ, hIoo⟩
  have hne : (range f).Nonempty := ⟨f ⟨d - δ / 2, hIoo ⟨by linarith, by linarith⟩⟩, mem_range_self _⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases exists_lt_of_lt_csSup hne (by linarith : sSup (range f) - ε < sSup (range f)) with
    ⟨_, ⟨x₀, rfl⟩, hx₀⟩
  have hmem : Ioo x₀.1 d ∈ 𝓝[<] d := Ioo_mem_nhdsLT (hd_ge x₀)
  refine Filter.mem_comap.mpr ⟨Ioo x₀.1 d, hmem, ?_⟩
  intro x hx
  have h1 : f x ≤ sSup (range f) := le_csSup hbu (mem_range_self x)
  have h2 : f x₀ < f x := hf hx.1
  change dist (f x) (sSup (range f)) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- One-sided limit of a `StrictAnti` function at a finite right endpoint. -/
lemma tendsto_sInf_of_strictAnti_left {C : Set ℝ} {d : ℝ} {f : C → ℝ}
    (hf : StrictAnti f) (hd_ge : ∀ x : C, x.1 < d)
    (hleft : ∃ δ > 0, Ioo (d - δ) d ⊆ C)
    (hbl : BddBelow (range f)) :
    Tendsto f (comap Subtype.val (𝓝[<] d)) (𝓝 (sInf (range f))) := by
  rcases hleft with ⟨δ, hδ, hIoo⟩
  have hne : (range f).Nonempty := ⟨f ⟨d - δ / 2, hIoo ⟨by linarith, by linarith⟩⟩, mem_range_self _⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases exists_lt_of_csInf_lt hne (by linarith : sInf (range f) < sInf (range f) + ε) with
    ⟨_, ⟨x₀, rfl⟩, hx₀⟩
  have hmem : Ioo x₀.1 d ∈ 𝓝[<] d := Ioo_mem_nhdsLT (hd_ge x₀)
  refine Filter.mem_comap.mpr ⟨Ioo x₀.1 d, hmem, ?_⟩
  intro x hx
  have h1 : sInf (range f) ≤ f x := csInf_le hbl (mem_range_self x)
  have h2 : f x < f x₀ := hf hx.1
  change dist (f x) (sInf (range f)) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma comap_nhdsGT_neBot {C : Set ℝ} {c : ℝ} (hright : ∃ δ > 0, Ioo c (c + δ) ⊆ C) :
    (comap (Subtype.val : C → ℝ) (𝓝[>] c)).NeBot := by
  rcases hright with ⟨δ, hδ, hIoo⟩
  rw [Filter.comap_neBot_iff]
  intro t ht
  have h1 : t ∩ Ioo c (c + δ) ∈ 𝓝[>] c := Filter.inter_mem ht (Ioo_mem_nhdsGT (by linarith))
  rcases Filter.nonempty_of_mem h1 with ⟨x, hxt, hxI⟩
  exact ⟨⟨x, hIoo hxI⟩, hxt⟩

lemma comap_nhdsLT_neBot {C : Set ℝ} {d : ℝ} (hleft : ∃ δ > 0, Ioo (d - δ) d ⊆ C) :
    (comap (Subtype.val : C → ℝ) (𝓝[<] d)).NeBot := by
  rcases hleft with ⟨δ, hδ, hIoo⟩
  rw [Filter.comap_neBot_iff]
  intro t ht
  have h1 : t ∩ Ioo (d - δ) d ∈ 𝓝[<] d := Filter.inter_mem ht (Ioo_mem_nhdsLT (by linarith))
  rcases Filter.nonempty_of_mem h1 with ⟨x, hxt, hxI⟩
  exact ⟨⟨x, hIoo hxI⟩, hxt⟩

/-- Single half-line gluing: `A = Ioi 0`, `B = Iio 0`, `h : Ioi 0 ≃o Iio 0` gives `U ∪ V ≃ₜ ℝ`. -/
lemma gluing_single_half_line {M : Type*} [TopologicalSpace M]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (φ : U ≃ₜ ℝ) (ψ : V ≃ₜ ℝ)
    (hA : φ '' {u : U | u.1 ∈ V} = Ioi (0 : ℝ))
    (hB : ψ '' {v : V | v.1 ∈ U} = Iio (0 : ℝ))
    (h_mono : ∀ (x y : M) (hxU : x ∈ U) (hxV : x ∈ V) (hyU : y ∈ U) (hyV : y ∈ V),
      φ ⟨x, hxU⟩ < φ ⟨y, hyU⟩ → ψ ⟨x, hxV⟩ < ψ ⟨y, hyV⟩) :
    Nonempty ((U ∪ V : Set M) ≃ₜ ℝ) := by
  have hU_mem_V : ∀ u : U, u.1 ∈ V ↔ 0 < φ u := by
    intro u
    constructor
    · intro hv
      have : φ u ∈ φ '' {u : U | u.1 ∈ V} := ⟨u, hv, rfl⟩
      rwa [hA] at this
    · intro hpos
      have : φ u ∈ φ '' {u : U | u.1 ∈ V} := by rw [hA]; exact hpos
      rcases this with ⟨u', hu'V, heq⟩
      have : u' = u := φ.injective heq
      rwa [← this]
  have hV_mem_U : ∀ v : V, v.1 ∈ U ↔ ψ v < 0 := by
    intro v
    constructor
    · intro hu
      have : ψ v ∈ ψ '' {v : V | v.1 ∈ U} := ⟨v, hu, rfl⟩
      rwa [hB] at this
    · intro hneg
      have : ψ v ∈ ψ '' {v : V | v.1 ∈ U} := by rw [hB]; exact hneg
      rcases this with ⟨v', hv'U, heq⟩
      have : v' = v := ψ.injective heq
      rwa [← this]
  -- Transition order isomorphism h : Ioi 0 ≃o Iio 0
  let h : Ioi (0 : ℝ) ≃o Iio (0 : ℝ) :=
    { toFun := fun t =>
        let u := φ.symm t.1
        have huV : u.1 ∈ V := (hU_mem_V u).mpr (by dsimp only [u]; rw [φ.apply_symm_apply]; exact t.2)
        ⟨ψ ⟨u.1, huV⟩, (hV_mem_U ⟨u.1, huV⟩).mp u.2⟩
      invFun := fun s =>
        let v := ψ.symm s.1
        have hvU : v.1 ∈ U := (hV_mem_U v).mpr (by dsimp only [v]; rw [ψ.apply_symm_apply]; exact s.2)
        ⟨φ ⟨v.1, hvU⟩, (hU_mem_V ⟨v.1, hvU⟩).mp v.2⟩
      left_inv := fun t => by
        ext
        dsimp only
        simp only [ψ.symm_apply_apply, Subtype.coe_eta, φ.apply_symm_apply]
      right_inv := fun s => by
        ext
        dsimp only
        simp only [φ.symm_apply_apply, Subtype.coe_eta, ψ.apply_symm_apply]
      map_rel_iff' := by
        intro t₁ t₂
        change ψ ⟨(φ.symm t₁.1).1, _⟩ ≤ ψ ⟨(φ.symm t₂.1).1, _⟩ ↔ t₁.1 ≤ t₂.1
        constructor
        · intro hle
          by_contra hlt
          push Not at hlt
          have hv1 : (φ.symm t₁.1).1 ∈ V := (hU_mem_V _).mpr (by rw [φ.apply_symm_apply]; exact t₁.2)
          have hv2 : (φ.symm t₂.1).1 ∈ V := (hU_mem_V _).mpr (by rw [φ.apply_symm_apply]; exact t₂.2)
          have := h_mono (φ.symm t₂.1).1 (φ.symm t₁.1).1 (φ.symm t₂.1).2 hv2 (φ.symm t₁.1).2 hv1
            (by rw [φ.apply_symm_apply, φ.apply_symm_apply]; exact hlt)
          linarith
        · intro hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · have : t₁ = t₂ := Subtype.ext heq; subst this; exact le_rfl
          · exact (h_mono (φ.symm t₁.1).1 (φ.symm t₂.1).1 (φ.symm t₁.1).2 _ (φ.symm t₂.1).2 _
              (by rw [φ.apply_symm_apply, φ.apply_symm_apply]; exact hlt)).le }
  -- Order iso g : ℝ ≃o Iio 1
  let g : ℝ ≃o Iio (1 : ℝ) :=
    { toFun := fun t => ⟨if t ≤ 0 then t else t / (1 + t), by
        change (if t ≤ 0 then t else t / (1 + t)) < 1
        by_cases ht : t ≤ 0
        · simp only [ht, ↓reduceIte]; linarith
        · simp only [ht, ↓reduceIte]
          have ht' : 0 < t := not_le.mp ht
          rw [div_lt_one (by linarith)]; linarith⟩
      invFun := fun u => if u.1 ≤ 0 then u.1 else u.1 / (1 - u.1)
      left_inv := fun t => by
        dsimp only
        by_cases ht : t ≤ 0
        · simp only [ht, ↓reduceIte]
        · have ht' : 0 < t := not_le.mp ht
          have hpos : 0 < t / (1 + t) := by positivity
          have hnot : ¬ t / (1 + t) ≤ 0 := not_le.mpr hpos
          simp only [ht, hnot, ↓reduceIte]
          have hne1 : 1 + t ≠ 0 := by linarith
          field_simp; ring
      right_inv := fun u => by
        ext
        dsimp only
        have hu1 : u.1 < 1 := u.2
        by_cases hu : u.1 ≤ 0
        · simp only [hu, ↓reduceIte]
        · have hu' : 0 < u.1 := not_le.mp hu
          have hpos : 0 < u.1 / (1 - u.1) := div_pos hu' (by linarith)
          have hnot : ¬ u.1 / (1 - u.1) ≤ 0 := not_le.mpr hpos
          simp only [hu, hnot, ↓reduceIte]
          have hne1 : 1 - u.1 ≠ 0 := by linarith
          field_simp; ring
      map_rel_iff' := by
        intro t₁ t₂
        change (if t₁ ≤ 0 then t₁ else t₁ / (1 + t₁)) ≤ (if t₂ ≤ 0 then t₂ else t₂ / (1 + t₂)) ↔ t₁ ≤ t₂
        by_cases h1 : t₁ ≤ 0 <;> by_cases h2 : t₂ ≤ 0
        · simp only [h1, h2, ↓reduceIte]
        · simp only [h1, h2, ↓reduceIte]
          have h2' : 0 < t₂ := not_le.mp h2
          have : 0 < t₂ / (1 + t₂) := by positivity
          constructor <;> intro _ <;> linarith
        · simp only [h1, h2, ↓reduceIte]
          have h1' : 0 < t₁ := not_le.mp h1
          have : 0 < t₁ / (1 + t₁) := by positivity
          constructor <;> intro hle <;> linarith
        · simp only [h1, h2, ↓reduceIte]
          have h1' : 0 < t₁ := not_le.mp h1
          have h2' : 0 < t₂ := not_le.mp h2
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          constructor <;> intro hle <;> nlinarith }
  -- Order iso k : ℝ ≃o Ioi 0
  let k : ℝ ≃o Ioi (0 : ℝ) :=
    { toFun := fun s =>
        ⟨if hs : s < 0 then (h.symm ⟨s, hs⟩).1 / (1 + (h.symm ⟨s, hs⟩).1) else 1 + s, by
          change 0 < if hs : s < 0 then (h.symm ⟨s, hs⟩).1 / (1 + (h.symm ⟨s, hs⟩).1) else 1 + s
          by_cases hs : s < 0
          · simp only [hs, ↓reduceDIte]
            have hp : 0 < (h.symm ⟨s, hs⟩).1 := (h.symm ⟨s, hs⟩).2
            positivity
          · simp only [hs, ↓reduceDIte]
            linarith [not_lt.mp hs]⟩
      invFun := fun u =>
        if hu : u.1 < 1 then
          (h ⟨u.1 / (1 - u.1), by change 0 < u.1 / (1 - u.1); exact div_pos u.2 (by linarith)⟩).1
        else u.1 - 1
      left_inv := fun s => by
        dsimp only
        by_cases hs : s < 0
        · have hp : 0 < (h.symm ⟨s, hs⟩).1 := (h.symm ⟨s, hs⟩).2
          have hlt1 : (h.symm ⟨s, hs⟩).1 / (1 + (h.symm ⟨s, hs⟩).1) < 1 := by
            rw [div_lt_one (by linarith)]; linarith
          simp only [hs, hlt1, ↓reduceDIte]
          have hsimp : (h.symm ⟨s, hs⟩).1 / (1 + (h.symm ⟨s, hs⟩).1) /
              (1 - (h.symm ⟨s, hs⟩).1 / (1 + (h.symm ⟨s, hs⟩).1)) = (h.symm ⟨s, hs⟩).1 := by
            have hne1 : 1 + (h.symm ⟨s, hs⟩).1 ≠ 0 := by linarith
            field_simp; ring
          have harg : (⟨(h.symm ⟨s, hs⟩).1 / (1 + (h.symm ⟨s, hs⟩).1) /
              (1 - (h.symm ⟨s, hs⟩).1 / (1 + (h.symm ⟨s, hs⟩).1)),
              by rw [mem_Ioi, hsimp]; exact hp⟩ : Ioi (0 : ℝ)) = h.symm ⟨s, hs⟩ := Subtype.ext hsimp
          have hgoal : (h ⟨(h.symm ⟨s, hs⟩).1 / (1 + (h.symm ⟨s, hs⟩).1) /
              (1 - (h.symm ⟨s, hs⟩).1 / (1 + (h.symm ⟨s, hs⟩).1)), _⟩).1 = (h (h.symm ⟨s, hs⟩)).1 :=
            congrArg (fun z => (h z).1) harg
          rw [hgoal, h.apply_symm_apply]
        · have hnot : ¬ 1 + s < 1 := by linarith [not_lt.mp hs]
          simp only [hs, hnot, ↓reduceDIte]
          ring
      right_inv := fun u => by
        ext
        dsimp only
        by_cases hu : u.1 < 1
        · have hneg : (h ⟨u.1 / (1 - u.1), by change 0 < u.1 / (1 - u.1); exact div_pos u.2 (by linarith)⟩).1 < 0 :=
            (h _).2
          simp only [hu, hneg, ↓reduceDIte]
          have hsub : (⟨(h ⟨u.1 / (1 - u.1), _⟩).1, hneg⟩ : Iio (0 : ℝ)) =
              h ⟨u.1 / (1 - u.1), _⟩ := rfl
          rw [hsub, h.symm_apply_apply]
          have hne1 : 1 - u.1 ≠ 0 := by linarith
          field_simp; ring
        · have hnot : ¬ u.1 - 1 < 0 := by linarith [not_lt.mp hu]
          simp only [hu, hnot, ↓reduceDIte]
          ring
      map_rel_iff' := by
        intro s₁ s₂
        change (if hs₁ : s₁ < 0 then (h.symm ⟨s₁, hs₁⟩).1 / (1 + (h.symm ⟨s₁, hs₁⟩).1) else 1 + s₁) ≤
          (if hs₂ : s₂ < 0 then (h.symm ⟨s₂, hs₂⟩).1 / (1 + (h.symm ⟨s₂, hs₂⟩).1) else 1 + s₂) ↔ s₁ ≤ s₂
        by_cases hs₁ : s₁ < 0 <;> by_cases hs₂ : s₂ < 0
        · simp only [hs₁, hs₂, ↓reduceDIte]
          have hp₁ : 0 < (h.symm ⟨s₁, hs₁⟩).1 := (h.symm ⟨s₁, hs₁⟩).2
          have hp₂ : 0 < (h.symm ⟨s₂, hs₂⟩).1 := (h.symm ⟨s₂, hs₂⟩).2
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          have hiff : (h.symm ⟨s₁, hs₁⟩).1 ≤ (h.symm ⟨s₂, hs₂⟩).1 ↔ s₁ ≤ s₂ := h.symm.le_iff_le
          rw [← hiff]
          constructor <;> intro hle <;> nlinarith
        · simp only [hs₁, hs₂, ↓reduceDIte]
          have hp₁ : 0 < (h.symm ⟨s₁, hs₁⟩).1 := (h.symm ⟨s₁, hs₁⟩).2
          have hlt1 : (h.symm ⟨s₁, hs₁⟩).1 / (1 + (h.symm ⟨s₁, hs₁⟩).1) < 1 := by
            rw [div_lt_one (by linarith)]; linarith
          have hs₂' : 0 ≤ s₂ := not_lt.mp hs₂
          constructor <;> intro _ <;> linarith
        · simp only [hs₁, hs₂, ↓reduceDIte]
          have hp₂ : 0 < (h.symm ⟨s₂, hs₂⟩).1 := (h.symm ⟨s₂, hs₂⟩).2
          have hlt2 : (h.symm ⟨s₂, hs₂⟩).1 / (1 + (h.symm ⟨s₂, hs₂⟩).1) < 1 := by
            rw [div_lt_one (by linarith)]; linarith
          have hs₁' : 0 ≤ s₁ := not_lt.mp hs₁
          constructor <;> intro hle <;> linarith
        · simp only [hs₁, hs₂, ↓reduceDIte]
          constructor <;> intro hle <;> linarith }
  -- Agreement of g ∘ φ and k ∘ ψ on U ∩ V
  have hagree : ∀ (x : M) (hxU : x ∈ U) (hxV : x ∈ V),
      (g (φ ⟨x, hxU⟩)).1 = (k (ψ ⟨x, hxV⟩)).1 := by
    intro x hxU hxV
    have hpos : 0 < φ ⟨x, hxU⟩ := (hU_mem_V ⟨x, hxU⟩).mp hxV
    have hneg : ψ ⟨x, hxV⟩ < 0 := (hV_mem_U ⟨x, hxV⟩).mp hxU
    have hinv : (h.symm ⟨ψ ⟨x, hxV⟩, hneg⟩).1 = φ ⟨x, hxU⟩ := by
      change φ ⟨(ψ.symm (ψ ⟨x, hxV⟩)).1, _⟩ = φ ⟨x, hxU⟩
      congr 1; apply Subtype.ext; exact congrArg (Subtype.val : V → M) (ψ.symm_apply_apply ⟨x, hxV⟩)
    change (if φ ⟨x, hxU⟩ ≤ 0 then φ ⟨x, hxU⟩ else φ ⟨x, hxU⟩ / (1 + φ ⟨x, hxU⟩)) =
      (if hs : ψ ⟨x, hxV⟩ < 0 then (h.symm ⟨ψ ⟨x, hxV⟩, hs⟩).1 / (1 + (h.symm ⟨ψ ⟨x, hxV⟩, hs⟩).1)
        else 1 + ψ ⟨x, hxV⟩)
    simp only [not_le.mpr hpos, hneg, ↓reduceIte, ↓reduceDIte, hinv]
  -- Build global bijection e : (U ∪ V) ≃ ℝ
  classical
  let e : (U ∪ V : Set M) ≃ ℝ :=
    { toFun := fun x =>
        if hx : x.1 ∈ U then (g (φ ⟨x.1, hx⟩)).1
        else (k (ψ ⟨x.1, x.2.resolve_left hx⟩)).1
      invFun := fun u =>
        if hu : u < 1 then ⟨(φ.symm (g.symm ⟨u, hu⟩)).1, Or.inl (φ.symm _).2⟩
        else ⟨(ψ.symm (k.symm ⟨u, by change 0 < u; linarith [not_lt.mp hu]⟩)).1, Or.inr (ψ.symm _).2⟩
      left_inv := fun x => by
        ext
        dsimp only
        by_cases hx : x.1 ∈ U
        · have hlt : (g (φ ⟨x.1, hx⟩)).1 < 1 := (g (φ ⟨x.1, hx⟩)).2
          simp only [hx, hlt, ↓reduceDIte, g.symm_apply_apply, φ.symm_apply_apply]
        · have hxV : x.1 ∈ V := x.2.resolve_left hx
          have hge : 0 ≤ ψ ⟨x.1, hxV⟩ := by
            by_contra hlt; push Not at hlt; exact hx ((hV_mem_U ⟨x.1, hxV⟩).mpr hlt)
          have h1 : 1 ≤ (k (ψ ⟨x.1, hxV⟩)).1 := by
            change 1 ≤ if hs : ψ ⟨x.1, hxV⟩ < 0 then _ else 1 + ψ ⟨x.1, hxV⟩
            simp only [not_lt.mpr hge, ↓reduceDIte]; linarith
          have hnot : ¬ (k (ψ ⟨x.1, hxV⟩)).1 < 1 := not_lt.mpr h1
          simp only [hx, hnot, ↓reduceDIte]
          have hsub : (⟨(k (ψ ⟨x.1, hxV⟩)).1, _⟩ : Ioi (0 : ℝ)) = k (ψ ⟨x.1, hxV⟩) := rfl
          rw [hsub, k.symm_apply_apply, ψ.symm_apply_apply]
      right_inv := fun u => by
        dsimp only
        by_cases hu : u < 1
        · have hx : (φ.symm (g.symm ⟨u, hu⟩)).1 ∈ U := (φ.symm _).2
          simp only [hu, hx, ↓reduceDIte]
          have hsub : (⟨(φ.symm (g.symm ⟨u, hu⟩)).1, hx⟩ : U) = φ.symm (g.symm ⟨u, hu⟩) := rfl
          rw [hsub, φ.apply_symm_apply, g.apply_symm_apply]
        · simp only [hu, ↓reduceDIte]
          have hv := (ψ.symm (k.symm ⟨u, by change 0 < u; linarith [not_lt.mp hu]⟩)).2
          by_cases hx : (ψ.symm (k.symm ⟨u, by change 0 < u; linarith [not_lt.mp hu]⟩)).1 ∈ U
          · simp only [hx, ↓reduceDIte]
            rw [hagree _ hx hv]
            have hsub : (⟨(ψ.symm (k.symm ⟨u, _⟩)).1, hv⟩ : V) = ψ.symm (k.symm ⟨u, _⟩) := rfl
            rw [hsub, ψ.apply_symm_apply, k.apply_symm_apply]
          · simp only [hx, ↓reduceDIte]
            have hsub : (⟨(ψ.symm (k.symm ⟨u, _⟩)).1, hv⟩ : V) = ψ.symm (k.symm ⟨u, _⟩) := rfl
            rw [hsub, ψ.apply_symm_apply, k.apply_symm_apply] }
  let Ucov : Bool → Set (U ∪ V : Set M) := fun b =>
    if b then {x | x.1 ∈ U} else {x | x.1 ∈ V}
  let Vcov : Bool → Set ℝ := fun b =>
    if b then Iio 1 else Ioi 0
  have hUcov_open : ∀ b, IsOpen (Ucov b) := by
    intro b; cases b
    · exact isOpen_induced hV
    · exact isOpen_induced hU
  have hVcov_open : ∀ b, IsOpen (Vcov b) := by
    intro b; cases b
    · exact isOpen_Ioi
    · exact isOpen_Iio
  have hUcov_eq : ⋃ b, Ucov b = univ := by
    ext ⟨x, hx⟩; simp only [mem_iUnion, mem_univ, iff_true]
    rcases hx with hxU | hxV
    · exact ⟨true, hxU⟩
    · exact ⟨false, hxV⟩
  have hVcov_eq : ⋃ b, Vcov b = univ := by
    ext u; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hu : u < 1
    · exact ⟨true, hu⟩
    · exact ⟨false, by change 0 < u; linarith [not_lt.mp hu]⟩
  let fcov : ∀ b, Ucov b ≃ₜ Vcov b := fun b =>
    match b with
    | true =>
      ({ toFun := fun x => ⟨x.1.1, x.2⟩
         invFun := fun u => ⟨⟨u.1, Or.inl u.2⟩, u.2⟩
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl
         continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
         continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ } :
        Ucov true ≃ₜ U).trans (φ.trans g.toHomeomorph)
    | false =>
      ({ toFun := fun x => ⟨x.1.1, x.2⟩
         invFun := fun v => ⟨⟨v.1, Or.inr v.2⟩, v.2⟩
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl
         continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
         continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ } :
        Ucov false ≃ₜ V).trans (ψ.trans k.toHomeomorph)
  have hcompat : ∀ b (x : Ucov b), ((fcov b x : Vcov b) : ℝ) = e x.1 := by
    intro b x
    cases b
    · change (k (ψ ⟨x.1.1, x.2⟩)).1 =
        if hx : x.1.1 ∈ U then (g (φ ⟨x.1.1, hx⟩)).1 else (k (ψ ⟨x.1.1, x.1.2.resolve_left hx⟩)).1
      by_cases hx : x.1.1 ∈ U
      · simp only [hx, ↓reduceDIte]; exact (hagree x.1.1 hx x.2).symm
      · simp only [hx, ↓reduceDIte]
    · change (g (φ ⟨x.1.1, x.2⟩)).1 =
        if hx : x.1.1 ∈ U then (g (φ ⟨x.1.1, hx⟩)).1 else (k (ψ ⟨x.1.1, x.1.2.resolve_left hx⟩)).1
      have hxU : x.1.1 ∈ U := x.2
      simp only [hxU, ↓reduceDIte]
  exact ⟨homeomorphOfOpenCover e Ucov Vcov hUcov_open hVcov_open hUcov_eq hVcov_eq fcov hcompat⟩

/-- Two half-lines gluing: `A = Iio a₁ ∪ Ioi a₂` (`a₁ ≤ a₂`), `B = Iio b₁ ∪ Ioi b₂` (`b₁ ≤ b₂`),
with `Iio a₁ ↦ Ioi b₂` and `Ioi a₂ ↦ Iio b₁` both `StrictMono`, gives `U ∪ V ≃ₜ Circle`. -/
lemma gluing_two_half_lines {M : Type*} [TopologicalSpace M]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (φ : U ≃ₜ ℝ) (ψ : V ≃ₜ ℝ)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (hA : φ '' {u : U | u.1 ∈ V} = Iio a₁ ∪ Ioi a₂)
    (hB : ψ '' {v : V | v.1 ∈ U} = Iio b₁ ∪ Ioi b₂)
    (h_left_map : ∀ (u : U) (huV : u.1 ∈ V), φ u < a₁ → b₂ < ψ ⟨u.1, huV⟩)
    (h_right_map : ∀ (u : U) (huV : u.1 ∈ V), a₂ < φ u → ψ ⟨u.1, huV⟩ < b₁)
    (h_left_mono : ∀ (x y : M) (hxU : x ∈ U) (hxV : x ∈ V) (hyU : y ∈ U) (hyV : y ∈ V),
      φ ⟨x, hxU⟩ < a₁ → φ ⟨y, hyU⟩ < a₁ → φ ⟨x, hxU⟩ < φ ⟨y, hyU⟩ → ψ ⟨x, hxV⟩ < ψ ⟨y, hyV⟩)
    (h_right_mono : ∀ (x y : M) (hxU : x ∈ U) (hxV : x ∈ V) (hyU : y ∈ U) (hyV : y ∈ V),
      a₂ < φ ⟨x, hxU⟩ → a₂ < φ ⟨y, hyU⟩ → φ ⟨x, hxU⟩ < φ ⟨y, hyU⟩ → ψ ⟨x, hxV⟩ < ψ ⟨y, hyV⟩) :
    Nonempty ((U ∪ V : Set M) ≃ₜ Circle) := by
  have hU_mem_V : ∀ u : U, u.1 ∈ V ↔ φ u < a₁ ∨ a₂ < φ u := by
    intro u
    constructor
    · intro hv
      have : φ u ∈ φ '' {u : U | u.1 ∈ V} := ⟨u, hv, rfl⟩
      rwa [hA] at this
    · intro h
      have : φ u ∈ φ '' {u : U | u.1 ∈ V} := by rw [hA]; exact h
      rcases this with ⟨u', hu'V, heq⟩
      have : u' = u := φ.injective heq
      rwa [← this]
  have hV_mem_U : ∀ v : V, v.1 ∈ U ↔ ψ v < b₁ ∨ b₂ < ψ v := by
    intro v
    constructor
    · intro hu
      have : ψ v ∈ ψ '' {v : V | v.1 ∈ U} := ⟨v, hu, rfl⟩
      rwa [hB] at this
    · intro h
      have : ψ v ∈ ψ '' {v : V | v.1 ∈ U} := by rw [hB]; exact h
      rcases this with ⟨v', hv'U, heq⟩
      have : v' = v := ψ.injective heq
      rwa [← this]
  have h_inv_gt : ∀ (v : V) (hvU : v.1 ∈ U), b₂ < ψ v → φ ⟨v.1, hvU⟩ < a₁ := by
    intro v hvU hgt
    rcases (hU_mem_V ⟨v.1, hvU⟩).mp v.2 with h1 | h2
    · exact h1
    · exfalso; have := h_right_map ⟨v.1, hvU⟩ v.2 h2; linarith
  have h_inv_lt : ∀ (v : V) (hvU : v.1 ∈ U), ψ v < b₁ → a₂ < φ ⟨v.1, hvU⟩ := by
    intro v hvU hlt
    rcases (hU_mem_V ⟨v.1, hvU⟩).mp v.2 with h1 | h2
    · exfalso; have := h_left_map ⟨v.1, hvU⟩ v.2 h1; linarith
    · exact h2
  -- Order isos h₁ : Iio a₁ ≃o Ioi b₂ and h₂ : Ioi a₂ ≃o Iio b₁
  let h₁ : Iio a₁ ≃o Ioi b₂ :=
    { toFun := fun t =>
        let u := φ.symm t.1
        have hu_lt : φ u < a₁ := by dsimp only [u]; rw [φ.apply_symm_apply]; exact t.2
        have huV : u.1 ∈ V := (hU_mem_V u).mpr (Or.inl hu_lt)
        ⟨ψ ⟨u.1, huV⟩, h_left_map u huV hu_lt⟩
      invFun := fun s =>
        let v := ψ.symm s.1
        have hv_gt : b₂ < ψ v := by dsimp only [v]; rw [ψ.apply_symm_apply]; exact s.2
        have hvU : v.1 ∈ U := (hV_mem_U v).mpr (Or.inr hv_gt)
        ⟨φ ⟨v.1, hvU⟩, h_inv_gt v hvU hv_gt⟩
      left_inv := fun t => by
        ext
        dsimp only
        simp only [ψ.symm_apply_apply, Subtype.coe_eta, φ.apply_symm_apply]
      right_inv := fun s => by
        ext
        dsimp only
        simp only [φ.symm_apply_apply, Subtype.coe_eta, ψ.apply_symm_apply]
      map_rel_iff' := by
        intro t₁ t₂
        change ψ ⟨(φ.symm t₁.1).1, _⟩ ≤ ψ ⟨(φ.symm t₂.1).1, _⟩ ↔ t₁.1 ≤ t₂.1
        constructor
        · intro hle
          by_contra hlt; push Not at hlt
          have hv1 : (φ.symm t₁.1).1 ∈ V := (hU_mem_V _).mpr (Or.inl (by rw [φ.apply_symm_apply]; exact t₁.2))
          have hv2 : (φ.symm t₂.1).1 ∈ V := (hU_mem_V _).mpr (Or.inl (by rw [φ.apply_symm_apply]; exact t₂.2))
          have := h_left_mono (φ.symm t₂.1).1 (φ.symm t₁.1).1 (φ.symm t₂.1).2 hv2 (φ.symm t₁.1).2 hv1
            (by rw [φ.apply_symm_apply]; exact t₂.2)
            (by rw [φ.apply_symm_apply]; exact t₁.2)
            (by rw [φ.apply_symm_apply, φ.apply_symm_apply]; exact hlt)
          linarith
        · intro hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · have : t₁ = t₂ := Subtype.ext heq; subst this; exact le_rfl
          · exact (h_left_mono (φ.symm t₁.1).1 (φ.symm t₂.1).1 (φ.symm t₁.1).2 _ (φ.symm t₂.1).2 _
              (by rw [φ.apply_symm_apply]; exact t₁.2)
              (by rw [φ.apply_symm_apply]; exact t₂.2)
              (by rw [φ.apply_symm_apply, φ.apply_symm_apply]; exact hlt)).le }
  let h₂ : Ioi a₂ ≃o Iio b₁ :=
    { toFun := fun t =>
        let u := φ.symm t.1
        have hu_gt : a₂ < φ u := by dsimp only [u]; rw [φ.apply_symm_apply]; exact t.2
        have huV : u.1 ∈ V := (hU_mem_V u).mpr (Or.inr hu_gt)
        ⟨ψ ⟨u.1, huV⟩, h_right_map u huV hu_gt⟩
      invFun := fun s =>
        let v := ψ.symm s.1
        have hv_lt : ψ v < b₁ := by dsimp only [v]; rw [ψ.apply_symm_apply]; exact s.2
        have hvU : v.1 ∈ U := (hV_mem_U v).mpr (Or.inl hv_lt)
        ⟨φ ⟨v.1, hvU⟩, h_inv_lt v hvU hv_lt⟩
      left_inv := fun t => by
        ext
        dsimp only
        simp only [ψ.symm_apply_apply, Subtype.coe_eta, φ.apply_symm_apply]
      right_inv := fun s => by
        ext
        dsimp only
        simp only [φ.symm_apply_apply, Subtype.coe_eta, ψ.apply_symm_apply]
      map_rel_iff' := by
        intro t₁ t₂
        change ψ ⟨(φ.symm t₁.1).1, _⟩ ≤ ψ ⟨(φ.symm t₂.1).1, _⟩ ↔ t₁.1 ≤ t₂.1
        constructor
        · intro hle
          by_contra hlt; push Not at hlt
          have hv1 : (φ.symm t₁.1).1 ∈ V := (hU_mem_V _).mpr (Or.inr (by rw [φ.apply_symm_apply]; exact t₁.2))
          have hv2 : (φ.symm t₂.1).1 ∈ V := (hU_mem_V _).mpr (Or.inr (by rw [φ.apply_symm_apply]; exact t₂.2))
          have := h_right_mono (φ.symm t₂.1).1 (φ.symm t₁.1).1 (φ.symm t₂.1).2 hv2 (φ.symm t₁.1).2 hv1
            (by rw [φ.apply_symm_apply]; exact t₂.2)
            (by rw [φ.apply_symm_apply]; exact t₁.2)
            (by rw [φ.apply_symm_apply, φ.apply_symm_apply]; exact hlt)
          linarith
        · intro hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · have : t₁ = t₂ := Subtype.ext heq; subst this; exact le_rfl
          · exact (h_right_mono (φ.symm t₁.1).1 (φ.symm t₂.1).1 (φ.symm t₁.1).2 _ (φ.symm t₂.1).2 _
              (by rw [φ.apply_symm_apply]; exact t₁.2)
              (by rw [φ.apply_symm_apply]; exact t₂.2)
              (by rw [φ.apply_symm_apply, φ.apply_symm_apply]; exact hlt)).le }
  let L : ℝ := if b₁ < b₂ then 3 * Real.pi / 2 else 2 * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL_pos : 0 < L := by dsimp only [L]; split_ifs <;> linarith
  have hL_le : L ≤ 2 * Real.pi := by dsimp only [L]; split_ifs <;> linarith
  let g : ℝ ≃o Ioo (0 : ℝ) L := realOrderIsoIoo hL_pos
  let θ₁ : ℝ := (g a₁).1
  let θ₂ : ℝ := (g a₂).1
  have hθ₁_pos : 0 < θ₁ := (g a₁).2.1
  have hθ₁₂ : θ₁ ≤ θ₂ := g.monotone ha
  have hθ₂_lt : θ₂ < L := (g a₂).2.2
  -- Build k : ℝ ≃o Ioo θ₂ (2 * π + θ₁)
  let kFun : ℝ → ℝ := fun s =>
    if hs1 : s < b₁ then (g (h₂.symm ⟨s, hs1⟩).1).1
    else if hs2 : b₂ < s then (g (h₁.symm ⟨s, hs2⟩).1).1 + 2 * Real.pi
    else if hb' : b₁ < b₂ then L + (2 * Real.pi - L) * ((s - b₁) / (b₂ - b₁))
    else 2 * Real.pi
  have hk_mem : ∀ s, kFun s ∈ Ioo θ₂ (2 * Real.pi + θ₁) := by
    intro s
    dsimp only [kFun]
    by_cases hs1 : s < b₁
    · simp only [hs1, ↓reduceDIte]
      have ha2 : a₂ < (h₂.symm ⟨s, hs1⟩).1 := (h₂.symm ⟨s, hs1⟩).2
      have hgt : θ₂ < (g (h₂.symm ⟨s, hs1⟩).1).1 := g.strictMono ha2
      have hlt : (g (h₂.symm ⟨s, hs1⟩).1).1 < L := (g _).2.2
      exact ⟨hgt, by linarith⟩
    · by_cases hs2 : b₂ < s
      · simp only [hs1, hs2, ↓reduceDIte]
        have ha1 : (h₁.symm ⟨s, hs2⟩).1 < a₁ := (h₁.symm ⟨s, hs2⟩).2
        have hlt : (g (h₁.symm ⟨s, hs2⟩).1).1 < θ₁ := g.strictMono ha1
        have hpos : 0 < (g (h₁.symm ⟨s, hs2⟩).1).1 := (g _).2.1
        exact ⟨by linarith, by linarith⟩
      · by_cases hb' : b₁ < b₂
        · simp only [hs1, hs2, hb', ↓reduceDIte]
          have hs1' : b₁ ≤ s := not_lt.mp hs1
          have hs2' : s ≤ b₂ := not_lt.mp hs2
          have hfrac_ge : 0 ≤ (s - b₁) / (b₂ - b₁) := div_nonneg (by linarith) (by linarith)
          have hfrac_le : (s - b₁) / (b₂ - b₁) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          constructor <;> nlinarith
        · simp only [hs1, hs2, hb', ↓reduceDIte]
          exact ⟨by linarith, by linarith⟩
  let kInv : Ioo θ₂ (2 * Real.pi + θ₁) → ℝ := fun u =>
    if hu1 : u.1 < L then (h₂ ⟨g.symm ⟨u.1, ⟨by linarith [u.2.1], hu1⟩⟩,
      by
        change a₂ < g.symm ⟨u.1, _⟩
        rw [← g.lt_iff_lt, g.apply_symm_apply]
        exact u.2.1⟩).1
    else if hu2 : 2 * Real.pi < u.1 then (h₁ ⟨g.symm ⟨u.1 - 2 * Real.pi,
      ⟨by linarith, by linarith [u.2.2]⟩⟩,
      by
        change g.symm ⟨u.1 - 2 * Real.pi, _⟩ < a₁
        rw [← g.lt_iff_lt, g.apply_symm_apply]
        exact by change u.1 - 2 * Real.pi < θ₁; linarith [u.2.2]⟩).1
    else if hb' : b₁ < b₂ then b₁ + (b₂ - b₁) * ((u.1 - L) / (2 * Real.pi - L))
    else b₁
  have hk_strictMono : StrictMono kFun := by
    intro s₁ s₂ hs
    dsimp only [kFun]
    have hL_lt_of : b₁ < b₂ → L < 2 * Real.pi := fun h => by
      dsimp only [L]; simp only [h, ↓reduceIte]; linarith
    by_cases h1 : s₁ < b₁
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : s₂ < b₁
      · simp only [h2, ↓reduceDIte]
        exact g.strictMono (h₂.symm.strictMono (show (⟨s₁, h1⟩ : Iio b₁) < ⟨s₂, h2⟩ from hs))
      · have hgt : (g (h₂.symm ⟨s₁, h1⟩).1).1 < L := (g _).2.2
        by_cases h3 : b₂ < s₂
        · simp only [h2, h3, ↓reduceDIte]
          have hpos : 0 < (g (h₁.symm ⟨s₂, h3⟩).1).1 := (g _).2.1
          linarith
        · by_cases hb' : b₁ < b₂
          · simp only [h2, h3, hb', ↓reduceDIte]
            have hge : 0 ≤ (s₂ - b₁) / (b₂ - b₁) := div_nonneg (by linarith [not_lt.mp h2]) (by linarith)
            nlinarith
          · simp only [h2, h3, hb', ↓reduceDIte]
            linarith
    · by_cases h2 : b₂ < s₁
      · have h3 : ¬ s₂ < b₁ := by linarith
        have h4 : b₂ < s₂ := by linarith
        simp only [h1, h2, h3, h4, ↓reduceDIte]
        have hlt : (g (h₁.symm ⟨s₁, h2⟩).1).1 < (g (h₁.symm ⟨s₂, h4⟩).1).1 :=
          g.strictMono (h₁.symm.strictMono (show (⟨s₁, h2⟩ : Ioi b₂) < ⟨s₂, h4⟩ from hs))
        linarith
      · have h3 : ¬ s₂ < b₁ := by linarith [not_lt.mp h1]
        by_cases hb' : b₁ < b₂
        · by_cases h4 : b₂ < s₂
          · simp only [h1, h2, h3, h4, hb', ↓reduceDIte]
            have hle : (s₁ - b₁) / (b₂ - b₁) ≤ 1 := by
              rw [div_le_one (by linarith)]; linarith [not_lt.mp h2]
            have hpos : 0 < (g (h₁.symm ⟨s₂, h4⟩).1).1 := (g _).2.1
            nlinarith
          · simp only [h1, h2, h3, h4, hb', ↓reduceDIte]
            have hLlt : 0 < 2 * Real.pi - L := by linarith [hL_lt_of hb']
            have : (s₁ - b₁) / (b₂ - b₁) < (s₂ - b₁) / (b₂ - b₁) :=
              div_lt_div_of_pos_right (by linarith) (by linarith)
            nlinarith
        · have hb_eq : b₁ = b₂ := le_antisymm hb (not_lt.mp hb')
          have hs1_eq : s₁ = b₁ := le_antisymm (by linarith [not_lt.mp h2]) (not_lt.mp h1)
          have h4 : b₂ < s₂ := by linarith
          simp only [h1, h2, h3, h4, hb', ↓reduceDIte]
          have hpos : 0 < (g (h₁.symm ⟨s₂, h4⟩).1).1 := (g _).2.1
          linarith
  have hk_right_inv : ∀ u : Ioo θ₂ (2 * Real.pi + θ₁), kFun (kInv u) = u.1 := by
    intro u
    dsimp only [kInv]
    by_cases hu1 : u.1 < L
    · simp only [hu1, ↓reduceDIte]
      let a_u : Ioi a₂ := ⟨g.symm ⟨u.1, ⟨by linarith [u.2.1], hu1⟩⟩, by
        change a₂ < g.symm ⟨u.1, _⟩; rw [← g.lt_iff_lt, g.apply_symm_apply]; exact u.2.1⟩
      have hlt : (h₂ a_u).1 < b₁ := (h₂ a_u).2
      change (if hs1 : (h₂ a_u).1 < b₁ then (g (h₂.symm ⟨(h₂ a_u).1, hs1⟩).1).1 else _) = u.1
      split_ifs
      have hsub : (⟨(h₂ a_u).1, hlt⟩ : Iio b₁) = h₂ a_u := rfl
      rw [hsub, h₂.symm_apply_apply]
      exact congrArg Subtype.val (g.apply_symm_apply ⟨u.1, ⟨by linarith [u.2.1], hu1⟩⟩)
    · by_cases hu2 : 2 * Real.pi < u.1
      · simp only [hu1, hu2, ↓reduceDIte]
        let a_u : Iio a₁ := ⟨g.symm ⟨u.1 - 2 * Real.pi, ⟨by linarith, by linarith [u.2.2]⟩⟩, by
          change g.symm ⟨u.1 - 2 * Real.pi, _⟩ < a₁
          rw [← g.lt_iff_lt, g.apply_symm_apply]
          exact show u.1 - 2 * Real.pi < θ₁ by linarith [u.2.2]⟩
        have hgt : b₂ < (h₁ a_u).1 := (h₁ a_u).2
        have hnot1 : ¬ (h₁ a_u).1 < b₁ := by linarith
        change (if hs1 : (h₁ a_u).1 < b₁ then _ else if hs2 : b₂ < (h₁ a_u).1 then (g (h₁.symm ⟨(h₁ a_u).1, hs2⟩).1).1 + 2 * Real.pi else _) = u.1
        split_ifs
        have hsub : (⟨(h₁ a_u).1, hgt⟩ : Ioi b₂) = h₁ a_u := rfl
        rw [hsub, h₁.symm_apply_apply]
        have := congrArg Subtype.val (g.apply_symm_apply ⟨u.1 - 2 * Real.pi, ⟨by linarith, by linarith [u.2.2]⟩⟩)
        dsimp only at this
        linarith
      · by_cases hb' : b₁ < b₂
        · simp only [hu1, hu2, hb', ↓reduceDIte]
          have hLval : L = 3 * Real.pi / 2 := by dsimp only [L]; simp only [hb', ↓reduceIte]
          have h2piL : 0 < 2 * Real.pi - L := by linarith
          have hu1' : L ≤ u.1 := not_lt.mp hu1
          have hu2' : u.1 ≤ 2 * Real.pi := not_lt.mp hu2
          have hfrac0 : 0 ≤ (u.1 - L) / (2 * Real.pi - L) := div_nonneg (by linarith) h2piL.le
          have hfrac1 : (u.1 - L) / (2 * Real.pi - L) ≤ 1 := by rw [div_le_one h2piL]; linarith
          have hs1 : ¬ b₁ + (b₂ - b₁) * ((u.1 - L) / (2 * Real.pi - L)) < b₁ := by
            push Not; nlinarith
          have hs2 : ¬ b₂ < b₁ + (b₂ - b₁) * ((u.1 - L) / (2 * Real.pi - L)) := by
            push Not; nlinarith
          dsimp only [kFun]
          simp only [hs1, hs2, hb', ↓reduceDIte]
          have hne1 : b₂ - b₁ ≠ 0 := by linarith
          have hne2 : 2 * Real.pi - L ≠ 0 := by linarith
          field_simp; ring
        · simp only [hu1, hu2, hb', ↓reduceDIte]
          have hLval : L = 2 * Real.pi := by dsimp only [L]; simp only [hb', ↓reduceIte]
          have hu_eq : u.1 = 2 * Real.pi := le_antisymm (not_lt.mp hu2) (by linarith [not_lt.mp hu1])
          have hb_eq : b₁ = b₂ := le_antisymm hb (not_lt.mp hb')
          dsimp only [kFun]
          have hnot1 : ¬ b₁ < b₁ := lt_irrefl b₁
          have hnot2 : ¬ b₂ < b₁ := by linarith
          simp only [hnot1, hnot2, hb', ↓reduceDIte, hu_eq]
  have hk_left_inv : ∀ s : ℝ, kInv ⟨kFun s, hk_mem s⟩ = s := by
    intro s
    apply hk_strictMono.injective
    exact hk_right_inv ⟨kFun s, hk_mem s⟩
  let k : ℝ ≃o Ioo θ₂ (2 * Real.pi + θ₁) :=
    { toFun := fun s => ⟨kFun s, hk_mem s⟩
      invFun := kInv
      left_inv := hk_left_inv
      right_inv := fun u => Subtype.ext (hk_right_inv u)
      map_rel_iff' := fun {s₁ s₂} => hk_strictMono.le_iff_le }
  have hlen1 : L - 0 ≤ 2 * Real.pi := by linarith
  have hlen2 : (2 * Real.pi + θ₁) - θ₂ ≤ 2 * Real.pi := by linarith
  let e1 : U ≃ₜ (Circle.exp '' Ioo (0 : ℝ) L) :=
    φ.trans (g.toHomeomorph.trans (circleExpIooHomeomorph hlen1))
  let e2 : V ≃ₜ (Circle.exp '' Ioo θ₂ (2 * Real.pi + θ₁)) :=
    ψ.trans (k.toHomeomorph.trans (circleExpIooHomeomorph hlen2))
  have hagree : ∀ (x : M) (hxU : x ∈ U) (hxV : x ∈ V),
      (e1 ⟨x, hxU⟩ : Circle) = (e2 ⟨x, hxV⟩ : Circle) := by
    intro x hxU hxV
    change Circle.exp (g (φ ⟨x, hxU⟩)).1 = Circle.exp (kFun (ψ ⟨x, hxV⟩))
    rcases (hU_mem_V ⟨x, hxU⟩).mp hxV with hlt | hgt
    · have hpsi : b₂ < ψ ⟨x, hxV⟩ := h_left_map ⟨x, hxU⟩ hxV hlt
      have hnot1 : ¬ ψ ⟨x, hxV⟩ < b₁ := by linarith
      have hkval : kFun (ψ ⟨x, hxV⟩) = (g (φ ⟨x, hxU⟩)).1 + 2 * Real.pi := by
        dsimp only [kFun]
        simp only [hnot1, hpsi, ↓reduceDIte]
        have hinv : (h₁.symm ⟨ψ ⟨x, hxV⟩, hpsi⟩).1 = φ ⟨x, hxU⟩ := by
          change φ ⟨(ψ.symm (ψ ⟨x, hxV⟩)).1, _⟩ = φ ⟨x, hxU⟩
          congr 1; apply Subtype.ext; exact congrArg (Subtype.val : V → M) (ψ.symm_apply_apply ⟨x, hxV⟩)
        rw [hinv]
      rw [hkval, circleExp_eq_iff]
      exact ⟨-1, by push_cast; ring⟩
    · have hpsi : ψ ⟨x, hxV⟩ < b₁ := h_right_map ⟨x, hxU⟩ hxV hgt
      have hkval : kFun (ψ ⟨x, hxV⟩) = (g (φ ⟨x, hxU⟩)).1 := by
        dsimp only [kFun]
        simp only [hpsi, ↓reduceDIte]
        have hinv : (h₂.symm ⟨ψ ⟨x, hxV⟩, hpsi⟩).1 = φ ⟨x, hxU⟩ := by
          change φ ⟨(ψ.symm (ψ ⟨x, hxV⟩)).1, _⟩ = φ ⟨x, hxU⟩
          congr 1; apply Subtype.ext; exact congrArg (Subtype.val : V → M) (ψ.symm_apply_apply ⟨x, hxV⟩)
        rw [hinv]
      rw [hkval]
  classical
  let F : (U ∪ V : Set M) → Circle := fun x =>
    if hx : x.1 ∈ U then (e1 ⟨x.1, hx⟩ : Circle) else (e2 ⟨x.1, x.2.resolve_left hx⟩ : Circle)
  have hF_U : ∀ (x : (U ∪ V : Set M)) (hx : x.1 ∈ U), F x = (e1 ⟨x.1, hx⟩ : Circle) := by
    intro x hx; dsimp only [F]; simp only [hx, ↓reduceDIte]
  have hF_V : ∀ (x : (U ∪ V : Set M)) (hx : x.1 ∈ V), F x = (e2 ⟨x.1, hx⟩ : Circle) := by
    intro x hx; dsimp only [F]
    by_cases hxU : x.1 ∈ U
    · simp only [hxU, ↓reduceDIte]; exact hagree x.1 hxU hx
    · simp only [hxU, ↓reduceDIte]
  -- Helper: if x ∈ U \ V and y ∈ V \ U, then e1 x ≠ e2 y
  have hdisj : ∀ (x y : M) (hxU : x ∈ U) (hxV : x ∉ V) (hyV : y ∈ V) (hyU : y ∉ U),
      (e1 ⟨x, hxU⟩ : Circle) ≠ (e2 ⟨y, hyV⟩ : Circle) := by
    intro x y hxU hxV hyV hyU hxy
    have hx_int : a₁ ≤ φ ⟨x, hxU⟩ ∧ φ ⟨x, hxU⟩ ≤ a₂ := by
      have hnot := mt (hU_mem_V ⟨x, hxU⟩).mpr hxV
      push Not at hnot; exact hnot
    have hy_int : b₁ ≤ ψ ⟨y, hyV⟩ ∧ ψ ⟨y, hyV⟩ ≤ b₂ := by
      have hnot := mt (hV_mem_U ⟨y, hyV⟩).mpr hyU
      push Not at hnot; exact hnot
    have hgx : θ₁ ≤ (g (φ ⟨x, hxU⟩)).1 ∧ (g (φ ⟨x, hxU⟩)).1 ≤ θ₂ :=
      ⟨g.monotone hx_int.1, g.monotone hx_int.2⟩
    have hky : L ≤ kFun (ψ ⟨y, hyV⟩) ∧ kFun (ψ ⟨y, hyV⟩) ≤ 2 * Real.pi := by
      dsimp only [kFun]
      simp only [not_lt.mpr hy_int.1, not_lt.mpr hy_int.2, ↓reduceDIte]
      by_cases hb' : b₁ < b₂
      · simp only [hb', ↓reduceDIte]
        have hfrac0 : 0 ≤ (ψ ⟨y, hyV⟩ - b₁) / (b₂ - b₁) := div_nonneg (by linarith) (by linarith)
        have hfrac1 : (ψ ⟨y, hyV⟩ - b₁) / (b₂ - b₁) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        constructor <;> nlinarith
      · simp only [hb', ↓reduceDIte]
        exact ⟨hL_le, le_rfl⟩
    rcases (circleExp_eq_iff (kFun (ψ ⟨y, hyV⟩)) (g (φ ⟨x, hxU⟩)).1).mp hxy.symm with ⟨m, hm⟩
    have h1 : 0 < kFun (ψ ⟨y, hyV⟩) - (g (φ ⟨x, hxU⟩)).1 := by linarith
    have h2 : kFun (ψ ⟨y, hyV⟩) - (g (φ ⟨x, hxU⟩)).1 < 2 * Real.pi := by linarith
    rw [hm] at h1 h2
    have hm1 : (0 : ℝ) < m := by nlinarith
    have hm2 : (m : ℝ) < 1 := by nlinarith
    have hm1' : (0 : ℤ) < m := by exact_mod_cast hm1
    have hm2' : m < 1 := by exact_mod_cast hm2
    omega
  have hF_inj : Function.Injective F := by
    intro x y hxy
    by_cases hxU : x.1 ∈ U <;> by_cases hyU : y.1 ∈ U
    · rw [hF_U x hxU, hF_U y hyU] at hxy
      have hsub := e1.injective (Subtype.ext hxy)
      exact Subtype.ext (congrArg (Subtype.val : U → M) hsub)
    · have hyV : y.1 ∈ V := y.2.resolve_left hyU
      by_cases hxV : x.1 ∈ V
      · rw [hF_V x hxV, hF_V y hyV] at hxy
        have hsub := e2.injective (Subtype.ext hxy)
        exact Subtype.ext (congrArg (Subtype.val : V → M) hsub)
      · rw [hF_U x hxU, hF_V y hyV] at hxy
        exact absurd hxy (hdisj x.1 y.1 hxU hxV hyV hyU)
    · have hxV : x.1 ∈ V := x.2.resolve_left hxU
      by_cases hyV : y.1 ∈ V
      · rw [hF_V x hxV, hF_V y hyV] at hxy
        have hsub := e2.injective (Subtype.ext hxy)
        exact Subtype.ext (congrArg (Subtype.val : V → M) hsub)
      · rw [hF_V x hxV, hF_U y hyU] at hxy
        exact absurd hxy.symm (hdisj y.1 x.1 hyU hyV hxV hxU)
    · have hxV : x.1 ∈ V := x.2.resolve_left hxU
      have hyV : y.1 ∈ V := y.2.resolve_left hyU
      rw [hF_V x hxV, hF_V y hyV] at hxy
      have hsub := e2.injective (Subtype.ext hxy)
      exact Subtype.ext (congrArg (Subtype.val : V → M) hsub)
  have hArcCov : Circle.exp '' Ioo (0 : ℝ) L ∪ Circle.exp '' Ioo θ₂ (2 * Real.pi + θ₁) = univ := by
    ext z
    simp only [mem_union, mem_univ, iff_true]
    have hz : z ∈ Circle.exp '' Icc θ₁ (θ₁ + 2 * Real.pi) := by
      rw [circleExp_surjOn_Icc]; trivial
    rcases hz with ⟨t, ⟨ht1, ht2⟩, rfl⟩
    by_cases htL : t < L
    · exact Or.inl ⟨t, ⟨by linarith, htL⟩, rfl⟩
    · by_cases hteq : t = θ₁ + 2 * Real.pi
      · refine Or.inl ⟨θ₁, ⟨hθ₁_pos, by linarith⟩, ?_⟩
        rw [hteq, circleExp_eq_iff]
        exact ⟨-1, by push_cast; ring⟩
      · exact Or.inr ⟨t, ⟨by linarith [not_lt.mp htL], by linarith [lt_of_le_of_ne ht2 hteq]⟩, rfl⟩
  have hF_surj : Function.Surjective F := by
    intro z
    have hz : z ∈ Circle.exp '' Ioo (0 : ℝ) L ∪ Circle.exp '' Ioo θ₂ (2 * Real.pi + θ₁) := by
      rw [hArcCov]; trivial
    rcases hz with hz1 | hz2
    · let u := e1.symm ⟨z, hz1⟩
      refine ⟨⟨u.1, Or.inl u.2⟩, ?_⟩
      rw [hF_U _ u.2]
      exact congrArg Subtype.val (e1.apply_symm_apply ⟨z, hz1⟩)
    · let v := e2.symm ⟨z, hz2⟩
      refine ⟨⟨v.1, Or.inr v.2⟩, ?_⟩
      rw [hF_V _ v.2]
      exact congrArg Subtype.val (e2.apply_symm_apply ⟨z, hz2⟩)
  let e : (U ∪ V : Set M) ≃ Circle := Equiv.ofBijective F ⟨hF_inj, hF_surj⟩
  let Ucov : Bool → Set (U ∪ V : Set M) := fun b =>
    if b then {x | x.1 ∈ U} else {x | x.1 ∈ V}
  let Vcov : Bool → Set Circle := fun b =>
    if b then Circle.exp '' Ioo (0 : ℝ) L else Circle.exp '' Ioo θ₂ (2 * Real.pi + θ₁)
  have hUcov_open : ∀ b, IsOpen (Ucov b) := by
    intro b; cases b
    · exact isOpen_induced hV
    · exact isOpen_induced hU
  have hVcov_open : ∀ b, IsOpen (Vcov b) := by
    intro b; cases b
    · exact isOpen_circleExp_image_Ioo hlen2
    · exact isOpen_circleExp_image_Ioo hlen1
  have hUcov_eq : ⋃ b, Ucov b = univ := by
    ext ⟨x, hx⟩; simp only [mem_iUnion, mem_univ, iff_true]
    rcases hx with hxU | hxV
    · exact ⟨true, hxU⟩
    · exact ⟨false, hxV⟩
  have hVcov_eq : ⋃ b, Vcov b = univ := by
    ext z; simp only [mem_iUnion, mem_univ, iff_true]
    have hz : z ∈ Circle.exp '' Ioo (0 : ℝ) L ∪ Circle.exp '' Ioo θ₂ (2 * Real.pi + θ₁) := by
      rw [hArcCov]; trivial
    rcases hz with hz1 | hz2
    · exact ⟨true, hz1⟩
    · exact ⟨false, hz2⟩
  let fcov : ∀ b, Ucov b ≃ₜ Vcov b := fun b =>
    match b with
    | true =>
      ({ toFun := fun x => ⟨x.1.1, x.2⟩
         invFun := fun u => ⟨⟨u.1, Or.inl u.2⟩, u.2⟩
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl
         continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
         continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ } :
        Ucov true ≃ₜ U).trans e1
    | false =>
      ({ toFun := fun x => ⟨x.1.1, x.2⟩
         invFun := fun v => ⟨⟨v.1, Or.inr v.2⟩, v.2⟩
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl
         continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
         continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ } :
        Ucov false ≃ₜ V).trans e2
  have hcompat : ∀ b (x : Ucov b), ((fcov b x : Vcov b) : Circle) = e x.1 := by
    intro b x; cases b
    · exact (hF_V x.1 x.2).symm
    · exact (hF_U x.1 x.2).symm
  exact ⟨homeomorphOfOpenCover e Ucov Vcov hUcov_open hVcov_open hUcov_eq hVcov_eq fcov hcompat⟩


/-- **Gluing Lemma for two interval-like open sets**: If `U, V ⊆ M` are open in a Hausdorff space
`M`, `U ≃ₜ ℝ`, `V ≃ₜ ℝ`, and `(U ∩ V).Nonempty`, then `U ∪ V` is homeomorphic to either `ℝ` or
`Circle`. -/
lemma gluing_two_interval_open_sets {M : Type*} [TopologicalSpace M] [T2Space M]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (φ : U ≃ₜ ℝ) (ψ : V ≃ₜ ℝ) (hne : (U ∩ V).Nonempty) :
    Nonempty ((U ∪ V : Set M) ≃ₜ ℝ) ∨ Nonempty ((U ∪ V : Set M) ≃ₜ Circle) := by
  let A : Set ℝ := φ '' {u : U | u.1 ∈ V}
  let B : Set ℝ := ψ '' {v : V | v.1 ∈ U}
  -- Case 1: A = univ (so U ⊆ V and U ∪ V = V)
  by_cases hA_univ : A = univ
  · left
    have hUV : U ⊆ V := by
      intro x hxU
      have : φ ⟨x, hxU⟩ ∈ A := by rw [hA_univ]; trivial
      rcases this with ⟨u, huV, heq⟩
      have : u.1 = x := congrArg Subtype.val (φ.injective heq)
      rwa [← this]
    have heq : U ∪ V = V := union_eq_right.mpr hUV
    exact ⟨(Homeomorph.setCongr heq).trans ψ⟩
  -- Case 2: B = univ (so V ⊆ U and U ∪ V = U)
  by_cases hB_univ : B = univ
  · left
    have hVU : V ⊆ U := by
      intro x hxV
      have : ψ ⟨x, hxV⟩ ∈ B := by rw [hB_univ]; trivial
      rcases this with ⟨v, hvU, heq⟩
      have : v.1 = x := congrArg Subtype.val (ψ.injective heq)
      rwa [← this]
    have heq : U ∪ V = U := union_eq_left.mpr hVU
    exact ⟨(Homeomorph.setCongr heq).trans φ⟩
  -- General case: A ≠ univ and B ≠ univ
  have hU_mem_V : ∀ u : U, u.1 ∈ V ↔ φ u ∈ A := by
    intro u
    constructor
    · intro hv; exact ⟨u, hv, rfl⟩
    · rintro ⟨u', hu'V, heq⟩; have := φ.injective heq; rwa [← this]
  have hV_mem_U : ∀ v : V, v.1 ∈ U ↔ ψ v ∈ B := by
    intro v
    constructor
    · intro hu; exact ⟨v, hu, rfl⟩
    · rintro ⟨v', hv'U, heq⟩; have := ψ.injective heq; rwa [← this]
  have hA_open : IsOpen A := by
    have h1 : IsOpen {u : U | u.1 ∈ V} := isOpen_induced hV
    exact φ.isOpenMap _ h1
  have hB_open : IsOpen B := by
    have h1 : IsOpen {v : V | v.1 ∈ U} := isOpen_induced hU
    exact ψ.isOpenMap _ h1
  have hA_ne : A.Nonempty := by
    rcases hne with ⟨x, hxU, hxV⟩
    exact ⟨φ ⟨x, hxU⟩, ⟨⟨x, hxU⟩, hxV, rfl⟩⟩
  have hB_ne : B.Nonempty := by
    rcases hne with ⟨x, hxU, hxV⟩
    exact ⟨ψ ⟨x, hxV⟩, ⟨⟨x, hxV⟩, hxU, rfl⟩⟩
  -- Transition homeomorphism h : A ≃ₜ B
  let h : A ≃ₜ B :=
    { toFun := fun a =>
        let u := φ.symm a.1
        have huV : u.1 ∈ V := (hU_mem_V u).mpr (by dsimp only [u]; rw [φ.apply_symm_apply]; exact a.2)
        ⟨ψ ⟨u.1, huV⟩, (hV_mem_U ⟨u.1, huV⟩).mp u.2⟩
      invFun := fun b =>
        let v := ψ.symm b.1
        have hvU : v.1 ∈ U := (hV_mem_U v).mpr (by dsimp only [v]; rw [ψ.apply_symm_apply]; exact b.2)
        ⟨φ ⟨v.1, hvU⟩, (hU_mem_V ⟨v.1, hvU⟩).mp v.2⟩
      left_inv := fun a => by
        ext; dsimp only; simp only [ψ.symm_apply_apply, Subtype.coe_eta, φ.apply_symm_apply]
      right_inv := fun b => by
        ext; dsimp only; simp only [φ.symm_apply_apply, Subtype.coe_eta, ψ.apply_symm_apply]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine ψ.continuous.comp ?_
        exact Continuous.subtype_mk
          (continuous_subtype_val.comp (φ.symm.continuous.comp continuous_subtype_val)) _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine φ.continuous.comp ?_
        exact Continuous.subtype_mk
          (continuous_subtype_val.comp (ψ.symm.continuous.comp continuous_subtype_val)) _ }
  -- Key Hausdorff property: no simultaneous finite limit at a boundary point of A
  have no_limit_A : ∀ {a b : ℝ} (_ha : a ∉ A) {C : Set ℝ} (hCA : C ⊆ A)
      {l : Filter C} [l.NeBot],
      Tendsto (fun x : C => x.1) l (𝓝 a) →
      Tendsto (fun x : C => (h ⟨x.1, hCA x.2⟩).1) l (𝓝 b) → False := by
    intro a b ha C hCA l _ hla hlb
    have h1 : Tendsto (fun x : C => (φ.symm x.1 : M)) l (𝓝 (φ.symm a : M)) :=
      (continuous_subtype_val.comp φ.symm.continuous).continuousAt.tendsto.comp hla
    have h2 : Tendsto (fun x : C => (ψ.symm (h ⟨x.1, hCA x.2⟩).1 : M)) l (𝓝 (ψ.symm b : M)) :=
      (continuous_subtype_val.comp ψ.symm.continuous).continuousAt.tendsto.comp hlb
    have heq_fn : (fun x : C => (φ.symm x.1 : M)) = (fun x : C => (ψ.symm (h ⟨x.1, hCA x.2⟩).1 : M)) := by
      funext x
      have hxV : (φ.symm x.1).1 ∈ V := (hU_mem_V _).mpr (by rw [φ.apply_symm_apply]; exact hCA x.2)
      change (φ.symm x.1 : M) = (ψ.symm (ψ ⟨(φ.symm x.1).1, hxV⟩) : M)
      exact (congrArg (Subtype.val : V → M) (ψ.symm_apply_apply ⟨(φ.symm x.1).1, hxV⟩)).symm
    rw [heq_fn] at h1
    have hpt : (φ.symm a : M) = (ψ.symm b : M) := tendsto_nhds_unique h1 h2
    have haV : (φ.symm a : M) ∈ V := hpt ▸ (ψ.symm b).2
    have haA : a ∈ A := by
      have := (hU_mem_V (φ.symm a)).mp haV
      rwa [φ.apply_symm_apply] at this
    exact ha haA
  -- Symmetric Hausdorff property for B
  have no_limit_B : ∀ {b a : ℝ} (_hb : b ∉ B) {D : Set ℝ} (hDB : D ⊆ B)
      {l : Filter D} [l.NeBot],
      Tendsto (fun y : D => y.1) l (𝓝 b) →
      Tendsto (fun y : D => (h.symm ⟨y.1, hDB y.2⟩).1) l (𝓝 a) → False := by
    intro b a hb D hDB l _ hlb hla
    have h1 : Tendsto (fun y : D => (ψ.symm y.1 : M)) l (𝓝 (ψ.symm b : M)) :=
      (continuous_subtype_val.comp ψ.symm.continuous).continuousAt.tendsto.comp hlb
    have h2 : Tendsto (fun y : D => (φ.symm (h.symm ⟨y.1, hDB y.2⟩).1 : M)) l (𝓝 (φ.symm a : M)) :=
      (continuous_subtype_val.comp φ.symm.continuous).continuousAt.tendsto.comp hla
    have heq_fn : (fun y : D => (ψ.symm y.1 : M)) = (fun y : D => (φ.symm (h.symm ⟨y.1, hDB y.2⟩).1 : M)) := by
      funext y
      have hyU : (ψ.symm y.1).1 ∈ U := (hV_mem_U _).mpr (by rw [ψ.apply_symm_apply]; exact hDB y.2)
      change (ψ.symm y.1 : M) = (φ.symm (φ ⟨(ψ.symm y.1).1, hyU⟩) : M)
      exact (congrArg (Subtype.val : U → M) (φ.symm_apply_apply ⟨(ψ.symm y.1).1, hyU⟩)).symm
    rw [heq_fn] at h1
    have hpt : (ψ.symm b : M) = (φ.symm a : M) := tendsto_nhds_unique h1 h2
    have hbU : (ψ.symm b : M) ∈ U := hpt ▸ (φ.symm a).2
    have hbB : b ∈ B := by
      have := (hV_mem_U (ψ.symm b)).mp hbU
      rwa [ψ.apply_symm_apply] at this
    exact hb hbB
  -- Helper: any connected component of A is a half-line (Ioi c or Iio d)
  have comp_A_half_line : ∀ a₀ ∈ A,
      (∃ c, connectedComponentIn A a₀ = Ioi c) ∨ (∃ d, connectedComponentIn A a₀ = Iio d) := by
    intro a₀ ha₀
    let C := connectedComponentIn A a₀
    have hCA : C ⊆ A := connectedComponentIn_subset A a₀
    have hC_ne : C.Nonempty := ⟨a₀, mem_connectedComponentIn ha₀⟩
    have hC_conn : IsPreconnected C := isPreconnected_connectedComponentIn
    have hC_open : IsOpen C := hA_open.connectedComponentIn
    -- Boundary points of C are outside A
    have hC_frontier : ∀ x, x ∈ closure C → x ∉ C → x ∉ A := by
      intro x hxcl hxC hxA
      have hconn' : IsPreconnected (C ∪ {x}) :=
        hC_conn.subset_closure subset_union_left (union_subset subset_closure (singleton_subset_iff.mpr hxcl))
      have hsub' : C ∪ {x} ⊆ A := union_subset hCA (singleton_subset_iff.mpr hxA)
      have hinc : C ∪ {x} ⊆ C :=
        hconn'.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn ha₀)) hsub'
      exact hxC (hinc (Or.inr rfl))
    -- Image D = h '' C is open, nonempty, preconnected, and ⊆ B
    let f : C → ℝ := fun x => (h ⟨x.1, hCA x.2⟩).1
    have hf_cont : Continuous f :=
      continuous_subtype_val.comp (h.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have h1 : h ⟨x.1, hCA x.2⟩ = h ⟨y.1, hCA y.2⟩ := Subtype.ext hxy
      have h2 := h.injective h1
      exact Subtype.ext (congrArg (Subtype.val : A → ℝ) h2)
    let D : Set ℝ := range f
    have hDB : D ⊆ B := by rintro _ ⟨x, rfl⟩; exact (h ⟨x.1, hCA x.2⟩).2
    have hD_ne : D.Nonempty := by rcases hC_ne with ⟨x, hx⟩; exact ⟨f ⟨x, hx⟩, mem_range_self _⟩
    have hD_conn : IsPreconnected D := by
      have : D = f '' univ := image_univ.symm
      rw [this]
      have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC_conn
      exact isPreconnected_univ.image f hf_cont.continuousOn
    have hD_open : IsOpen D := by
      have hC_sub_open : IsOpen ((Subtype.val : A → ℝ) ⁻¹' C) := isOpen_induced hC_open
      have himg_open : IsOpen (h '' ((Subtype.val : A → ℝ) ⁻¹' C)) := h.isOpenMap _ hC_sub_open
      have hD_eq : D = (Subtype.val : B → ℝ) '' (h '' ((Subtype.val : A → ℝ) ⁻¹' C)) := by
        ext y
        simp only [D, mem_range, mem_image, mem_preimage, Subtype.exists]
        constructor
        · rintro ⟨x, hxC, rfl⟩
          exact ⟨(h ⟨x, hCA hxC⟩).1, (h ⟨x, hCA hxC⟩).2, ⟨x, hCA hxC, hxC, rfl⟩, rfl⟩
        · rintro ⟨y', hy'B, ⟨x, hxA, hxC, heq⟩, rfl⟩
          exact ⟨x, hxC, congrArg Subtype.val heq⟩
      rw [hD_eq]
      exact hB_open.isOpenMap_subtype_val _ himg_open
    rcases open_preconnected_real_cases hC_open hC_conn hC_ne with hCu | ⟨c, hCc⟩ | ⟨d, hCd⟩ | ⟨c, d, hcd, hCcd⟩
    · exfalso; exact hA_univ (eq_univ_of_univ_subset (hCu ▸ hCA))
    · exact Or.inl ⟨c, hCc⟩
    · exact Or.inr ⟨d, hCd⟩
    · -- C = Ioo c d is impossible because both c, d ∉ A force D = univ, contradicting B ≠ univ
      exfalso
      have hc_cl : c ∈ closure C := by rw [hCcd, closure_Ioo hcd.ne]; exact left_mem_Icc.mpr hcd.le
      have hc_notC : c ∉ C := by rw [hCcd]; simp
      have hc_notA : c ∉ A := hC_frontier c hc_cl hc_notC
      have hd_cl : d ∈ closure C := by rw [hCcd, closure_Ioo hcd.ne]; exact right_mem_Icc.mpr hcd.le
      have hd_notC : d ∉ C := by rw [hCcd]; simp
      have hd_notA : d ∉ A := hC_frontier d hd_cl hd_notC
      have hright : ∃ δ > 0, Ioo c (c + δ) ⊆ C := ⟨d - c, sub_pos.mpr hcd, by rw [hCcd]; intro t ht; exact ⟨ht.1, by linarith [ht.2]⟩⟩
      have hleft : ∃ δ > 0, Ioo (d - δ) d ⊆ C := ⟨d - c, sub_pos.mpr hcd, by rw [hCcd]; intro t ht; exact ⟨by linarith [ht.1], ht.2⟩⟩
      have : (comap (Subtype.val : C → ℝ) (𝓝[>] c)).NeBot := comap_nhdsGT_neBot hright
      have : (comap (Subtype.val : C → ℝ) (𝓝[<] d)).NeBot := comap_nhdsLT_neBot hleft
      have h_tendsto_c : Tendsto (fun x : C => x.1) (comap Subtype.val (𝓝[>] c)) (𝓝 c) :=
        tendsto_comap.mono_right nhdsWithin_le_nhds
      have h_tendsto_d : Tendsto (fun x : C => x.1) (comap Subtype.val (𝓝[<] d)) (𝓝 d) :=
        tendsto_comap.mono_right nhdsWithin_le_nhds
      have hD_not_bl : ¬ BddBelow D := by
        intro hbl
        rcases strictMono_or_strictAnti_of_continuous_injective hC_conn hf_cont hf_inj with hm | ha
        · exact no_limit_A hc_notA hCA h_tendsto_c
            (tendsto_sInf_of_strictMono_right hm (fun x => (by rw [← hCcd]; exact x.2 : x.1 ∈ Ioo c d).1) hright hbl)
        · exact no_limit_A hd_notA hCA h_tendsto_d
            (tendsto_sInf_of_strictAnti_left ha (fun x => (by rw [← hCcd]; exact x.2 : x.1 ∈ Ioo c d).2) hleft hbl)
      have hD_not_bu : ¬ BddAbove D := by
        intro hbu
        rcases strictMono_or_strictAnti_of_continuous_injective hC_conn hf_cont hf_inj with hm | ha
        · exact no_limit_A hd_notA hCA h_tendsto_d
            (tendsto_sSup_of_strictMono_left hm (fun x => (by rw [← hCcd]; exact x.2 : x.1 ∈ Ioo c d).2) hleft hbu)
        · exact no_limit_A hc_notA hCA h_tendsto_c
            (tendsto_sSup_of_strictAnti_right ha (fun x => (by rw [← hCcd]; exact x.2 : x.1 ∈ Ioo c d).1) hright hbu)
      rcases open_preconnected_real_cases hD_open hD_conn hD_ne with hDu | ⟨a, hDa⟩ | ⟨b, hDb⟩ | ⟨a, b, _, hDab⟩
      · exact hB_univ (eq_univ_of_univ_subset (hDu ▸ hDB))
      · exact hD_not_bl (hDa ▸ bddBelow_Ioi)
      · exact hD_not_bu (hDb ▸ bddAbove_Iio)
      · exact hD_not_bl (hDab ▸ bddBelow_Ioo)
  -- Symmetrically, every connected component of B is a half-line
  have comp_B_half_line : ∀ b₀ ∈ B,
      (∃ c, connectedComponentIn B b₀ = Ioi c) ∨ (∃ d, connectedComponentIn B b₀ = Iio d) := by
    intro b₀ hb₀
    let D := connectedComponentIn B b₀
    have hDB : D ⊆ B := connectedComponentIn_subset B b₀
    have hD_ne : D.Nonempty := ⟨b₀, mem_connectedComponentIn hb₀⟩
    have hD_conn : IsPreconnected D := isPreconnected_connectedComponentIn
    have hD_open : IsOpen D := hB_open.connectedComponentIn
    have hD_frontier : ∀ y, y ∈ closure D → y ∉ D → y ∉ B := by
      intro y hycl hyD hyB
      have hconn' : IsPreconnected (D ∪ {y}) :=
        hD_conn.subset_closure subset_union_left (union_subset subset_closure (singleton_subset_iff.mpr hycl))
      have hsub' : D ∪ {y} ⊆ B := union_subset hDB (singleton_subset_iff.mpr hyB)
      have hinc : D ∪ {y} ⊆ D :=
        hconn'.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hb₀)) hsub'
      exact hyD (hinc (Or.inr rfl))
    let f : D → ℝ := fun y => (h.symm ⟨y.1, hDB y.2⟩).1
    have hf_cont : Continuous f :=
      continuous_subtype_val.comp (h.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have h1 : h.symm ⟨x.1, hDB x.2⟩ = h.symm ⟨y.1, hDB y.2⟩ := Subtype.ext hxy
      have h2 := h.symm.injective h1
      exact Subtype.ext (congrArg (Subtype.val : B → ℝ) h2)
    let C : Set ℝ := range f
    have hCA : C ⊆ A := by rintro _ ⟨y, rfl⟩; exact (h.symm ⟨y.1, hDB y.2⟩).2
    have hC_ne : C.Nonempty := by rcases hD_ne with ⟨y, hy⟩; exact ⟨f ⟨y, hy⟩, mem_range_self _⟩
    have hC_conn : IsPreconnected C := by
      have : C = f '' univ := image_univ.symm
      rw [this]
      have : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hD_conn
      exact isPreconnected_univ.image f hf_cont.continuousOn
    have hC_open : IsOpen C := by
      have hD_sub_open : IsOpen ((Subtype.val : B → ℝ) ⁻¹' D) := isOpen_induced hD_open
      have himg_open : IsOpen (h.symm '' ((Subtype.val : B → ℝ) ⁻¹' D)) := h.symm.isOpenMap _ hD_sub_open
      have hC_eq : C = (Subtype.val : A → ℝ) '' (h.symm '' ((Subtype.val : B → ℝ) ⁻¹' D)) := by
        ext x
        simp only [C, mem_range, mem_image, mem_preimage, Subtype.exists]
        constructor
        · rintro ⟨y, hyD, rfl⟩
          exact ⟨(h.symm ⟨y, hDB hyD⟩).1, (h.symm ⟨y, hDB hyD⟩).2, ⟨y, hDB hyD, hyD, rfl⟩, rfl⟩
        · rintro ⟨x', hx'A, ⟨y, hyB, hyD, heq⟩, rfl⟩
          exact ⟨y, hyD, congrArg Subtype.val heq⟩
      rw [hC_eq]
      exact hA_open.isOpenMap_subtype_val _ himg_open
    rcases open_preconnected_real_cases hD_open hD_conn hD_ne with hDu | ⟨c, hDc⟩ | ⟨d, hDd⟩ | ⟨c, d, hcd, hDcd⟩
    · exfalso; exact hB_univ (eq_univ_of_univ_subset (hDu ▸ hDB))
    · exact Or.inl ⟨c, hDc⟩
    · exact Or.inr ⟨d, hDd⟩
    · exfalso
      have hc_cl : c ∈ closure D := by rw [hDcd, closure_Ioo hcd.ne]; exact left_mem_Icc.mpr hcd.le
      have hc_notD : c ∉ D := by rw [hDcd]; simp
      have hc_notB : c ∉ B := hD_frontier c hc_cl hc_notD
      have hd_cl : d ∈ closure D := by rw [hDcd, closure_Ioo hcd.ne]; exact right_mem_Icc.mpr hcd.le
      have hd_notD : d ∉ D := by rw [hDcd]; simp
      have hd_notB : d ∉ B := hD_frontier d hd_cl hd_notD
      have hright : ∃ δ > 0, Ioo c (c + δ) ⊆ D := ⟨d - c, sub_pos.mpr hcd, by rw [hDcd]; intro t ht; exact ⟨ht.1, by linarith [ht.2]⟩⟩
      have hleft : ∃ δ > 0, Ioo (d - δ) d ⊆ D := ⟨d - c, sub_pos.mpr hcd, by rw [hDcd]; intro t ht; exact ⟨by linarith [ht.1], ht.2⟩⟩
      have : (comap (Subtype.val : D → ℝ) (𝓝[>] c)).NeBot := comap_nhdsGT_neBot hright
      have : (comap (Subtype.val : D → ℝ) (𝓝[<] d)).NeBot := comap_nhdsLT_neBot hleft
      have h_tendsto_c : Tendsto (fun y : D => y.1) (comap Subtype.val (𝓝[>] c)) (𝓝 c) :=
        tendsto_comap.mono_right nhdsWithin_le_nhds
      have h_tendsto_d : Tendsto (fun y : D => y.1) (comap Subtype.val (𝓝[<] d)) (𝓝 d) :=
        tendsto_comap.mono_right nhdsWithin_le_nhds
      have hC_not_bl : ¬ BddBelow C := by
        intro hbl
        rcases strictMono_or_strictAnti_of_continuous_injective hD_conn hf_cont hf_inj with hm | ha
        · exact no_limit_B hc_notB hDB h_tendsto_c
            (tendsto_sInf_of_strictMono_right hm (fun y => (by rw [← hDcd]; exact y.2 : y.1 ∈ Ioo c d).1) hright hbl)
        · exact no_limit_B hd_notB hDB h_tendsto_d
            (tendsto_sInf_of_strictAnti_left ha (fun y => (by rw [← hDcd]; exact y.2 : y.1 ∈ Ioo c d).2) hleft hbl)
      have hC_not_bu : ¬ BddAbove C := by
        intro hbu
        rcases strictMono_or_strictAnti_of_continuous_injective hD_conn hf_cont hf_inj with hm | ha
        · exact no_limit_B hd_notB hDB h_tendsto_d
            (tendsto_sSup_of_strictMono_left hm (fun y => (by rw [← hDcd]; exact y.2 : y.1 ∈ Ioo c d).2) hleft hbu)
        · exact no_limit_B hc_notB hDB h_tendsto_c
            (tendsto_sSup_of_strictAnti_right ha (fun y => (by rw [← hDcd]; exact y.2 : y.1 ∈ Ioo c d).1) hright hbu)
      rcases open_preconnected_real_cases hC_open hC_conn hC_ne with hCu | ⟨a, hCa⟩ | ⟨b, hCb⟩ | ⟨a, b, _, hCab⟩
      · exact hA_univ (eq_univ_of_univ_subset (hCu ▸ hCA))
      · exact hC_not_bl (hCa ▸ bddBelow_Ioi)
      · exact hC_not_bu (hCb ▸ bddAbove_Iio)
      · exact hC_not_bl (hCab ▸ bddBelow_Ioo)
  -- Helper: a nonempty set whose connected components are all half-lines is Ioi, Iio, or Iio ∪ Ioi
  have classify_half_lines : ∀ {S : Set ℝ}, S.Nonempty →
      (∀ x ∈ S, (∃ c, connectedComponentIn S x = Ioi c) ∨ (∃ d, connectedComponentIn S x = Iio d)) →
      (∃ a, S = Ioi a) ∨ (∃ a, S = Iio a) ∨ (∃ a₁ a₂, a₁ ≤ a₂ ∧ S = Iio a₁ ∪ Ioi a₂) := by
    intro S hSne hcomp
    by_cases hL : ∃ x ∈ S, ∃ d, connectedComponentIn S x = Iio d
    · rcases hL with ⟨xL, hxLS, a₁, hcompL⟩
      by_cases hR : ∃ x ∈ S, ∃ c, connectedComponentIn S x = Ioi c
      · rcases hR with ⟨xR, hxRS, a₂, hcompR⟩
        right; right
        -- Check a₁ ≤ a₂ (otherwise Iio a₁ and Ioi a₂ intersect, making S = univ, wait: if they intersect, they are equal, impossible since Iio ≠ Ioi)
        have ha12 : a₁ ≤ a₂ := by
          by_contra hlt; push Not at hlt
          let m := (a₁ + a₂) / 2
          have hmL : m ∈ connectedComponentIn S xL := by rw [hcompL]; change (a₁ + a₂) / 2 < a₁; linarith
          have hmR : m ∈ connectedComponentIn S xR := by rw [hcompR]; change a₂ < (a₁ + a₂) / 2; linarith
          have heq : connectedComponentIn S xL = connectedComponentIn S xR :=
            (connectedComponentIn_eq hmL).trans (connectedComponentIn_eq hmR).symm
          rw [hcompL, hcompR] at heq
          have : a₁ + 1 ∈ Iio a₁ := by rw [heq]; change a₂ < a₁ + 1; linarith
          exact not_lt_of_ge (by linarith : a₁ ≤ a₁ + 1) this
        refine ⟨a₁, a₂, ha12, ?_⟩
        ext x
        constructor
        · intro hxS
          rcases hcomp x hxS with ⟨c, hcx⟩ | ⟨d, hdx⟩
          · -- Intersects Ioi a₂ at max c a₂ + 1, so equals Ioi a₂
            have hm1 : max c a₂ + 1 ∈ connectedComponentIn S x := by rw [hcx]; change c < _; linarith [le_max_left c a₂]
            have hm2 : max c a₂ + 1 ∈ connectedComponentIn S xR := by rw [hcompR]; change a₂ < _; linarith [le_max_right c a₂]
            have heq : connectedComponentIn S x = connectedComponentIn S xR :=
              (connectedComponentIn_eq hm1).trans (connectedComponentIn_eq hm2).symm
            exact Or.inr (by rw [← hcompR, ← heq]; exact mem_connectedComponentIn hxS)
          · have hm1 : min d a₁ - 1 ∈ connectedComponentIn S x := by rw [hdx]; change _ < d; linarith [min_le_left d a₁]
            have hm2 : min d a₁ - 1 ∈ connectedComponentIn S xL := by rw [hcompL]; change _ < a₁; linarith [min_le_right d a₁]
            have heq : connectedComponentIn S x = connectedComponentIn S xL :=
              (connectedComponentIn_eq hm1).trans (connectedComponentIn_eq hm2).symm
            exact Or.inl (by rw [← hcompL, ← heq]; exact mem_connectedComponentIn hxS)
        · rintro (hx | hx)
          · exact connectedComponentIn_subset S xL (hcompL.symm ▸ hx)
          · exact connectedComponentIn_subset S xR (hcompR.symm ▸ hx)
      · right; left
        refine ⟨a₁, ?_⟩
        ext x
        constructor
        · intro hxS
          rcases hcomp x hxS with ⟨c, hcx⟩ | ⟨d, hdx⟩
          · exfalso; exact hR ⟨x, hxS, c, hcx⟩
          · have hm1 : min d a₁ - 1 ∈ connectedComponentIn S x := by rw [hdx]; change _ < d; linarith [min_le_left d a₁]
            have hm2 : min d a₁ - 1 ∈ connectedComponentIn S xL := by rw [hcompL]; change _ < a₁; linarith [min_le_right d a₁]
            have heq : connectedComponentIn S x = connectedComponentIn S xL :=
              (connectedComponentIn_eq hm1).trans (connectedComponentIn_eq hm2).symm
            rw [← hcompL, ← heq]; exact mem_connectedComponentIn hxS
        · intro hx; exact connectedComponentIn_subset S xL (hcompL.symm ▸ hx)
    · left
      rcases hSne with ⟨xR, hxRS⟩
      rcases hcomp xR hxRS with ⟨a₂, hcompR⟩ | ⟨d, hdx⟩
      · refine ⟨a₂, ?_⟩
        ext x
        constructor
        · intro hxS
          rcases hcomp x hxS with ⟨c, hcx⟩ | ⟨d, hdx⟩
          · have hm1 : max c a₂ + 1 ∈ connectedComponentIn S x := by rw [hcx]; change c < _; linarith [le_max_left c a₂]
            have hm2 : max c a₂ + 1 ∈ connectedComponentIn S xR := by rw [hcompR]; change a₂ < _; linarith [le_max_right c a₂]
            have heq : connectedComponentIn S x = connectedComponentIn S xR :=
              (connectedComponentIn_eq hm1).trans (connectedComponentIn_eq hm2).symm
            rw [← hcompR, ← heq]; exact mem_connectedComponentIn hxS
          · exfalso; exact hL ⟨x, hxS, d, hdx⟩
        · intro hx; exact connectedComponentIn_subset S xR (hcompR.symm ▸ hx)
      · exfalso; exact hL ⟨xR, hxRS, d, hdx⟩
  have hA_class := classify_half_lines hA_ne comp_A_half_line
  have hB_class := classify_half_lines hB_ne comp_B_half_line
  -- Check whether A is preconnected
  have hdisconn_two : ∀ {x₁ x₂ : ℝ}, x₁ ≤ x₂ → ¬ IsPreconnected (Iio x₁ ∪ Ioi x₂) := by
    intro x₁ x₂ h12 hc
    have hmem : x₁ ∈ Iio x₁ ∪ Ioi x₂ :=
      hc.Icc_subset (Or.inl (by change x₁ - 1 < x₁; linarith))
        (Or.inr (by change x₂ < x₂ + 1; linarith)) ⟨by linarith, by linarith⟩
    rcases hmem with h1 | h2
    · exact lt_irrefl x₁ h1
    · exact not_lt_of_ge h12 h2
  have hA_iff_B_conn : IsPreconnected A ↔ IsPreconnected B := by
    rw [isPreconnected_iff_preconnectedSpace, isPreconnected_iff_preconnectedSpace]
    constructor
    · intro _
      refine ⟨by rw [← image_univ_of_surjective h.surjective]; exact isPreconnected_univ.image h h.continuous.continuousOn⟩
    · intro _
      refine ⟨by rw [← image_univ_of_surjective h.symm.surjective]; exact isPreconnected_univ.image h.symm h.symm.continuous.continuousOn⟩
  by_cases hA_conn : IsPreconnected A
  · -- Single half-line case: U ∪ V ≃ₜ ℝ
    left
    have hB_conn : IsPreconnected B := hA_iff_B_conn.mp hA_conn
    -- Normalize φ so that φ' '' {u | u ∈ V} = Ioi 0
    have hφ_norm : ∃ φ' : U ≃ₜ ℝ, φ' '' {u : U | u.1 ∈ V} = Ioi (0 : ℝ) := by
      rcases hA_class with ⟨a, hAa⟩ | ⟨a, hAa⟩ | ⟨a₁, a₂, h12, hAa⟩
      · refine ⟨φ.trans (Homeomorph.addRight (-a)), ?_⟩
        ext t; simp only [mem_image, Homeomorph.trans_apply, mem_Ioi]; change (∃ x ∈ {u : U | u.1 ∈ V}, φ x + (-a) = t) ↔ 0 < t
        constructor
        · rintro ⟨u, huV, rfl⟩
          have : φ u ∈ A := ⟨u, huV, rfl⟩
          rw [hAa] at this; linarith [show a < φ u from this]
        · intro ht
          have : t + a ∈ A := by rw [hAa]; change a < t + a; linarith
          rcases this with ⟨u, huV, heq⟩
          exact ⟨u, huV, by linarith⟩
      · refine ⟨φ.trans ((Homeomorph.neg ℝ).trans (Homeomorph.addRight a)), ?_⟩
        ext t; simp only [mem_image, Homeomorph.trans_apply, mem_Ioi]; change (∃ x ∈ {u : U | u.1 ∈ V}, -(φ x) + a = t) ↔ 0 < t
        constructor
        · rintro ⟨u, huV, rfl⟩
          have : φ u ∈ A := ⟨u, huV, rfl⟩
          rw [hAa] at this; linarith [show φ u < a from this]
        · intro ht
          have : a - t ∈ A := by rw [hAa]; change a - t < a; linarith
          rcases this with ⟨u, huV, heq⟩
          exact ⟨u, huV, by linarith⟩
      · exfalso; exact hdisconn_two h12 (hAa ▸ hA_conn)
    -- Normalize ψ so that ψ' '' {v | v ∈ U} = Iio 0
    have hψ_norm : ∃ ψ' : V ≃ₜ ℝ, ψ' '' {v : V | v.1 ∈ U} = Iio (0 : ℝ) := by
      rcases hB_class with ⟨b, hBb⟩ | ⟨b, hBb⟩ | ⟨b₁, b₂, h12, hBb⟩
      · refine ⟨ψ.trans ((Homeomorph.neg ℝ).trans (Homeomorph.addRight b)), ?_⟩
        ext t; simp only [mem_image, Homeomorph.trans_apply, mem_Iio]; change (∃ x ∈ {v : V | v.1 ∈ U}, -(ψ x) + b = t) ↔ t < 0
        constructor
        · rintro ⟨v, hvU, rfl⟩
          have : ψ v ∈ B := ⟨v, hvU, rfl⟩
          rw [hBb] at this; linarith [show b < ψ v from this]
        · intro ht
          have : b - t ∈ B := by rw [hBb]; change b < b - t; linarith
          rcases this with ⟨v, hvU, heq⟩
          exact ⟨v, hvU, by linarith⟩
      · refine ⟨ψ.trans (Homeomorph.addRight (-b)), ?_⟩
        ext t; simp only [mem_image, Homeomorph.trans_apply, mem_Iio]; change (∃ x ∈ {v : V | v.1 ∈ U}, ψ x + (-b) = t) ↔ t < 0
        constructor
        · rintro ⟨v, hvU, rfl⟩
          have : ψ v ∈ B := ⟨v, hvU, rfl⟩
          rw [hBb] at this; linarith [show ψ v < b from this]
        · intro ht
          have : t + b ∈ B := by rw [hBb]; change t + b < b; linarith
          rcases this with ⟨v, hvU, heq⟩
          exact ⟨v, hvU, by linarith⟩
      · exfalso; exact hdisconn_two h12 (hBb ▸ hB_conn)
    rcases hφ_norm with ⟨φ', hA'⟩
    rcases hψ_norm with ⟨ψ', hB'⟩
    -- Prove transition map ψ' ∘ φ'⁻¹ : Ioi 0 → Iio 0 is StrictMono
    have hU_mem_V' : ∀ u : U, u.1 ∈ V ↔ 0 < φ' u := by
      intro u; constructor
      · intro hv; have : φ' u ∈ Ioi (0 : ℝ) := hA' ▸ ⟨u, hv, rfl⟩; exact this
      · intro hp; have : φ' u ∈ φ' '' {u : U | u.1 ∈ V} := hA'.symm ▸ hp
        rcases this with ⟨u', hu'V, heq⟩; have := φ'.injective heq; rwa [← this]
    let f' : Ioi (0 : ℝ) → ℝ := fun t =>
      ψ' ⟨(φ'.symm t.1).1, (hU_mem_V' _).mpr (by rw [φ'.apply_symm_apply]; exact t.2)⟩
    have hf'_cont : Continuous f' :=
      ψ'.continuous.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp (φ'.symm.continuous.comp continuous_subtype_val)) _)
    have hf'_inj : Function.Injective f' := by
      intro t₁ t₂ ht
      have h1 := ψ'.injective ht
      have h2 : φ'.symm t₁.1 = φ'.symm t₂.1 := Subtype.ext (congrArg (Subtype.val : V → M) h1)
      exact Subtype.ext (φ'.symm.injective h2)
    have hf'_mono : StrictMono f' := by
      rcases strictMono_or_strictAnti_of_continuous_injective isPreconnected_Ioi hf'_cont hf'_inj with hm | ha
      · exact hm
      · exfalso
        have hbu : BddAbove (range f') := ⟨0, by
          rintro _ ⟨t, rfl⟩
          have : f' t ∈ Iio (0 : ℝ) := hB' ▸ ⟨⟨(φ'.symm t.1).1, _⟩, (φ'.symm t.1).2, rfl⟩
          exact (show f' t < 0 from this).le⟩
        have hright : ∃ δ > 0, Ioo (0 : ℝ) (0 + δ) ⊆ Ioi (0 : ℝ) := ⟨1, one_pos, fun _ ht => ht.1⟩
        have : (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] 0)).NeBot := comap_nhdsGT_neBot hright
        have h1 : Tendsto (fun t : Ioi (0 : ℝ) => (φ'.symm t.1 : M))
            (comap Subtype.val (𝓝[>] 0)) (𝓝 (φ'.symm 0 : M)) :=
          (continuous_subtype_val.comp φ'.symm.continuous).continuousAt.tendsto.comp
            (tendsto_comap.mono_right nhdsWithin_le_nhds)
        have h2 : Tendsto (fun t : Ioi (0 : ℝ) => (ψ'.symm (f' t) : M))
            (comap Subtype.val (𝓝[>] 0)) (𝓝 (ψ'.symm (sSup (range f')) : M)) :=
          (continuous_subtype_val.comp ψ'.symm.continuous).continuousAt.tendsto.comp
            (tendsto_sSup_of_strictAnti_right ha (fun t => t.2) hright hbu)
        have heq_fn : (fun t : Ioi (0 : ℝ) => (φ'.symm t.1 : M)) =
            (fun t : Ioi (0 : ℝ) => (ψ'.symm (f' t) : M)) := by
          funext t; dsimp only [f']; simp only [ψ'.symm_apply_apply]
        rw [heq_fn] at h1
        have hpt : (φ'.symm 0 : M) = (ψ'.symm (sSup (range f')) : M) := tendsto_nhds_unique h1 h2
        have h0V : (φ'.symm 0 : M) ∈ V := hpt ▸ (ψ'.symm _).2
        have h0pos : 0 < φ' (φ'.symm 0) := (hU_mem_V' _).mp h0V
        rw [φ'.apply_symm_apply] at h0pos
        exact lt_irrefl 0 h0pos
    refine gluing_single_half_line hU hV φ' ψ' hA' hB' ?_
    intro x y hxU hxV hyU hyV hlt
    have hxpos : 0 < φ' ⟨x, hxU⟩ := (hU_mem_V' ⟨x, hxU⟩).mp hxV
    have hypos : 0 < φ' ⟨y, hyU⟩ := (hU_mem_V' ⟨y, hyU⟩).mp hyV
    have hstep := hf'_mono (show (⟨φ' ⟨x, hxU⟩, hxpos⟩ : Ioi (0 : ℝ)) < ⟨φ' ⟨y, hyU⟩, hypos⟩ from hlt)
    dsimp only [f'] at hstep
    simpa only [φ'.symm_apply_apply] using hstep
  · -- Two half-lines case: U ∪ V ≃ₜ Circle
    right
    have hB_disconn : ¬ IsPreconnected B := mt hA_iff_B_conn.mpr hA_conn
    rcases hA_class with ⟨a, hAa⟩ | ⟨a, hAa⟩ | ⟨a₁, a₂, ha12, hAa⟩
    · exact absurd (hAa ▸ isPreconnected_Ioi) hA_conn
    · exact absurd (hAa ▸ isPreconnected_Iio) hA_conn
    rcases hB_class with ⟨b, hBb⟩ | ⟨b, hBb⟩ | ⟨b₁, b₂, hb12, hBb⟩
    · exact absurd (hBb ▸ isPreconnected_Ioi) hB_disconn
    · exact absurd (hBb ▸ isPreconnected_Iio) hB_disconn
    -- Determine which component of B receives Iio a₁ under h
    have h_img_left_conn : IsPreconnected ((Subtype.val : B → ℝ) '' (h '' ((Subtype.val : A → ℝ) ⁻¹' Iio a₁))) := by
      have h1 : IsPreconnected ((Subtype.val : A → ℝ) ⁻¹' Iio a₁) := by
        rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
        have himg : (Subtype.val : A → ℝ) '' ((Subtype.val : A → ℝ) ⁻¹' Iio a₁) = Iio a₁ := by
          rw [image_preimage_eq_inter_range, Subtype.range_coe]
          exact inter_eq_left.mpr (by rw [hAa]; exact subset_union_left)
        rw [himg]; exact isPreconnected_Iio
      exact (h1.image h h.continuous.continuousOn).image Subtype.val continuous_subtype_val.continuousOn
    have h_left_sub : (Subtype.val : B → ℝ) '' (h '' ((Subtype.val : A → ℝ) ⁻¹' Iio a₁)) ⊆ Iio b₁ ∪ Ioi b₂ := by
      rintro _ ⟨y, _, rfl⟩; rw [← hBb]; exact y.2
    have h_left_or : (Subtype.val : B → ℝ) '' (h '' ((Subtype.val : A → ℝ) ⁻¹' Iio a₁)) ⊆ Iio b₁ ∨
        (Subtype.val : B → ℝ) '' (h '' ((Subtype.val : A → ℝ) ⁻¹' Iio a₁)) ⊆ Ioi b₂ := by
      have hdisj : Disjoint (Iio b₁) (Ioi b₂) := disjoint_left.mpr fun t h1 h2 => not_lt_of_ge hb12 (lt_trans h2 h1)
      by_cases h1 : (((Subtype.val : B → ℝ) '' (h '' ((Subtype.val : A → ℝ) ⁻¹' Iio a₁))) ∩ Iio b₁).Nonempty
      · left
        intro y hy
        rcases h_left_sub hy with hy1 | hy2
        · exact hy1
        · exfalso
          rcases h_img_left_conn (Iio b₁) (Ioi b₂) isOpen_Iio isOpen_Ioi h_left_sub h1 ⟨y, hy, hy2⟩ with ⟨z, _, hz1, hz2⟩
          exact disjoint_left.mp hdisj hz1 hz2
      · right
        intro y hy
        rcases h_left_sub hy with hy1 | hy2
        · exfalso; exact h1 ⟨y, hy, hy1⟩
        · exact hy2
    -- Possibly negate ψ so that Iio a₁ maps into Ioi b₂'
    have hψ_orient : ∃ (ψ' : V ≃ₜ ℝ) (b₁' b₂' : ℝ), b₁' ≤ b₂' ∧
        ψ' '' {v : V | v.1 ∈ U} = Iio b₁' ∪ Ioi b₂' ∧
        (∀ (u : U) (huV : u.1 ∈ V), φ u < a₁ → b₂' < ψ' ⟨u.1, huV⟩) ∧
        (∀ (u : U) (huV : u.1 ∈ V), a₂ < φ u → ψ' ⟨u.1, huV⟩ < b₁') := by
      -- First show Ioi a₂ also maps into one component of B, and it must be the OTHER component
      have h_img_right_conn : IsPreconnected ((Subtype.val : B → ℝ) '' (h '' ((Subtype.val : A → ℝ) ⁻¹' Ioi a₂))) := by
        have h1 : IsPreconnected ((Subtype.val : A → ℝ) ⁻¹' Ioi a₂) := by
          rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
          have himg : (Subtype.val : A → ℝ) '' ((Subtype.val : A → ℝ) ⁻¹' Ioi a₂) = Ioi a₂ := by
            rw [image_preimage_eq_inter_range, Subtype.range_coe]
            exact inter_eq_left.mpr (by rw [hAa]; exact subset_union_right)
          rw [himg]; exact isPreconnected_Ioi
        exact (h1.image h h.continuous.continuousOn).image Subtype.val continuous_subtype_val.continuousOn
      have h_right_sub : (Subtype.val : B → ℝ) '' (h '' ((Subtype.val : A → ℝ) ⁻¹' Ioi a₂)) ⊆ Iio b₁ ∪ Ioi b₂ := by
        rintro _ ⟨y, _, rfl⟩; rw [← hBb]; exact y.2
      have h_right_or : (Subtype.val : B → ℝ) '' (h '' ((Subtype.val : A → ℝ) ⁻¹' Ioi a₂)) ⊆ Iio b₁ ∨
          (Subtype.val : B → ℝ) '' (h '' ((Subtype.val : A → ℝ) ⁻¹' Ioi a₂)) ⊆ Ioi b₂ := by
        have hdisj : Disjoint (Iio b₁) (Ioi b₂) := disjoint_left.mpr fun t h1 h2 => not_lt_of_ge hb12 (lt_trans h2 h1)
        by_cases h1 : (((Subtype.val : B → ℝ) '' (h '' ((Subtype.val : A → ℝ) ⁻¹' Ioi a₂))) ∩ Iio b₁).Nonempty
        · left
          intro y hy
          rcases h_right_sub hy with hy1 | hy2
          · exact hy1
          · exfalso
            rcases h_img_right_conn (Iio b₁) (Ioi b₂) isOpen_Iio isOpen_Ioi h_right_sub h1 ⟨y, hy, hy2⟩ with ⟨z, _, hz1, hz2⟩
            exact disjoint_left.mp hdisj hz1 hz2
        · right
          intro y hy
          rcases h_right_sub hy with hy1 | hy2
          · exfalso; exact h1 ⟨y, hy, hy1⟩
          · exact hy2
      rcases h_left_or with hl1 | hl2
      · -- Iio a₁ ⊆ Iio b₁, so Ioi a₂ MUST be ⊆ Ioi b₂; negate ψ!
        have hr2 : (Subtype.val : B → ℝ) '' (h '' ((Subtype.val : A → ℝ) ⁻¹' Ioi a₂)) ⊆ Ioi b₂ := by
          rcases h_right_or with hr1 | hr2
          · exfalso
            have hb_mem : b₂ + 1 ∈ B := by rw [hBb]; exact Or.inr (by change b₂ < b₂ + 1; linarith)
            let a_pre := h.symm ⟨b₂ + 1, hb_mem⟩
            have ha_mem : a_pre.1 ∈ Iio a₁ ∪ Ioi a₂ := hAa ▸ a_pre.2
            have hval : (h a_pre).1 = b₂ + 1 := congrArg Subtype.val (h.apply_symm_apply ⟨b₂ + 1, hb_mem⟩)
            rcases ha_mem with ha1 | ha2
            · have : b₂ + 1 ∈ Iio b₁ := hval ▸ hl1 ⟨h a_pre, ⟨a_pre, ha1, rfl⟩, rfl⟩
              linarith [show b₂ + 1 < b₁ from this]
            · have : b₂ + 1 ∈ Iio b₁ := hval ▸ hr1 ⟨h a_pre, ⟨a_pre, ha2, rfl⟩, rfl⟩
              linarith [show b₂ + 1 < b₁ from this]
          · exact hr2
        refine ⟨ψ.trans (Homeomorph.neg ℝ), -b₂, -b₁, by linarith, ?_, ?_, ?_⟩
        · ext t; simp only [mem_image, Homeomorph.trans_apply, mem_union, mem_Iio, mem_Ioi]; change (∃ x ∈ {v : V | v.1 ∈ U}, -(ψ x) = t) ↔ t < -b₂ ∨ -b₁ < t
          constructor
          · rintro ⟨v, hvU, rfl⟩
            have : ψ v ∈ Iio b₁ ∪ Ioi b₂ := hBb ▸ ⟨v, hvU, rfl⟩
            rcases this with h1 | h2
            · exact Or.inr (by linarith [show ψ v < b₁ from h1])
            · exact Or.inl (by linarith [show b₂ < ψ v from h2])
          · rintro (h1 | h2)
            · have : -t ∈ B := by rw [hBb]; exact Or.inr (by change b₂ < -t; linarith)
              rcases this with ⟨v, hvU, heq⟩; exact ⟨v, hvU, by linarith⟩
            · have : -t ∈ B := by rw [hBb]; exact Or.inl (by change -t < b₁; linarith)
              rcases this with ⟨v, hvU, heq⟩; exact ⟨v, hvU, by linarith⟩
        · intro u huV hlt
          have hmem : ψ ⟨u.1, huV⟩ ∈ Iio b₁ := by
            have haA : φ u ∈ A := (hU_mem_V u).mp huV
            have h1 := hl1 ⟨h ⟨φ u, haA⟩, ⟨⟨φ u, haA⟩, hlt, rfl⟩, rfl⟩
            have hval : (h ⟨φ u, haA⟩).1 = ψ ⟨u.1, huV⟩ := by
              change ψ ⟨(φ.symm (φ u)).1, _⟩ = ψ ⟨u.1, huV⟩
              congr 1; apply Subtype.ext; exact congrArg (Subtype.val : U → M) (φ.symm_apply_apply u)
            rwa [hval] at h1
          change -b₁ < -(ψ ⟨u.1, huV⟩)
          linarith [show ψ ⟨u.1, huV⟩ < b₁ from hmem]
        · intro u huV hgt
          have hmem : ψ ⟨u.1, huV⟩ ∈ Ioi b₂ := by
            have haA : φ u ∈ A := (hU_mem_V u).mp huV
            have h1 := hr2 ⟨h ⟨φ u, haA⟩, ⟨⟨φ u, haA⟩, hgt, rfl⟩, rfl⟩
            have hval : (h ⟨φ u, haA⟩).1 = ψ ⟨u.1, huV⟩ := by
              change ψ ⟨(φ.symm (φ u)).1, _⟩ = ψ ⟨u.1, huV⟩
              congr 1; apply Subtype.ext; exact congrArg (Subtype.val : U → M) (φ.symm_apply_apply u)
            rwa [hval] at h1
          change -(ψ ⟨u.1, huV⟩) < -b₂
          linarith [show b₂ < ψ ⟨u.1, huV⟩ from hmem]
      · -- Iio a₁ ⊆ Ioi b₂, so Ioi a₂ MUST be ⊆ Iio b₁; keep ψ!
        have hr1 : (Subtype.val : B → ℝ) '' (h '' ((Subtype.val : A → ℝ) ⁻¹' Ioi a₂)) ⊆ Iio b₁ := by
          rcases h_right_or with hr1 | hr2
          · exact hr1
          · exfalso
            have hb_mem : b₁ - 1 ∈ B := by rw [hBb]; exact Or.inl (by change b₁ - 1 < b₁; linarith)
            let a_pre := h.symm ⟨b₁ - 1, hb_mem⟩
            have ha_mem : a_pre.1 ∈ Iio a₁ ∪ Ioi a₂ := hAa ▸ a_pre.2
            have hval : (h a_pre).1 = b₁ - 1 := congrArg Subtype.val (h.apply_symm_apply ⟨b₁ - 1, hb_mem⟩)
            rcases ha_mem with ha1 | ha2
            · have : b₁ - 1 ∈ Ioi b₂ := hval ▸ hl2 ⟨h a_pre, ⟨a_pre, ha1, rfl⟩, rfl⟩
              linarith [show b₂ < b₁ - 1 from this]
            · have : b₁ - 1 ∈ Ioi b₂ := hval ▸ hr2 ⟨h a_pre, ⟨a_pre, ha2, rfl⟩, rfl⟩
              linarith [show b₂ < b₁ - 1 from this]
        refine ⟨ψ, b₁, b₂, hb12, hBb, ?_, ?_⟩
        · intro u huV hlt
          have haA : φ u ∈ A := (hU_mem_V u).mp huV
          have h1 := hl2 ⟨h ⟨φ u, haA⟩, ⟨⟨φ u, haA⟩, hlt, rfl⟩, rfl⟩
          have hval : (h ⟨φ u, haA⟩).1 = ψ ⟨u.1, huV⟩ := by
            change ψ ⟨(φ.symm (φ u)).1, _⟩ = ψ ⟨u.1, huV⟩
            congr 1; apply Subtype.ext; exact congrArg (Subtype.val : U → M) (φ.symm_apply_apply u)
          rwa [hval] at h1
        · intro u huV hgt
          have haA : φ u ∈ A := (hU_mem_V u).mp huV
          have h1 := hr1 ⟨h ⟨φ u, haA⟩, ⟨⟨φ u, haA⟩, hgt, rfl⟩, rfl⟩
          have hval : (h ⟨φ u, haA⟩).1 = ψ ⟨u.1, huV⟩ := by
            change ψ ⟨(φ.symm (φ u)).1, _⟩ = ψ ⟨u.1, huV⟩
            congr 1; apply Subtype.ext; exact congrArg (Subtype.val : U → M) (φ.symm_apply_apply u)
          rwa [hval] at h1
    rcases hψ_orient with ⟨ψ', b₁', b₂', hb12', hB', h_left_map, h_right_map⟩
    -- Prove both branches are StrictMono
    let fL : Iio a₁ → ℝ := fun t =>
      ψ' ⟨(φ.symm t.1).1, (hU_mem_V _).mpr (by rw [φ.apply_symm_apply, hAa]; exact Or.inl t.2)⟩
    have hfL_cont : Continuous fL :=
      ψ'.continuous.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp (φ.symm.continuous.comp continuous_subtype_val)) _)
    have hfL_inj : Function.Injective fL := by
      intro t₁ t₂ ht
      have h1 := ψ'.injective ht
      exact Subtype.ext (φ.symm.injective (Subtype.ext (congrArg (Subtype.val : V → M) h1)))
    have hfL_mono : StrictMono fL := by
      rcases strictMono_or_strictAnti_of_continuous_injective isPreconnected_Iio hfL_cont hfL_inj with hm | ha
      · exact hm
      · exfalso
        have hbl : BddBelow (range fL) := ⟨b₂', by
          rintro _ ⟨t, rfl⟩
          exact (h_left_map (φ.symm t.1) _ (by rw [φ.apply_symm_apply]; exact t.2)).le⟩
        have hleft : ∃ δ > 0, Ioo (a₁ - δ) a₁ ⊆ Iio a₁ := ⟨1, one_pos, fun _ ht => ht.2⟩
        have : (comap (Subtype.val : Iio a₁ → ℝ) (𝓝[<] a₁)).NeBot := comap_nhdsLT_neBot hleft
        have h1 : Tendsto (fun t : Iio a₁ => (φ.symm t.1 : M))
            (comap Subtype.val (𝓝[<] a₁)) (𝓝 (φ.symm a₁ : M)) :=
          (continuous_subtype_val.comp φ.symm.continuous).continuousAt.tendsto.comp
            (tendsto_comap.mono_right nhdsWithin_le_nhds)
        have h2 : Tendsto (fun t : Iio a₁ => (ψ'.symm (fL t) : M))
            (comap Subtype.val (𝓝[<] a₁)) (𝓝 (ψ'.symm (sInf (range fL)) : M)) :=
          (continuous_subtype_val.comp ψ'.symm.continuous).continuousAt.tendsto.comp
            (tendsto_sInf_of_strictAnti_left ha (fun t => t.2) hleft hbl)
        have heq_fn : (fun t : Iio a₁ => (φ.symm t.1 : M)) =
            (fun t : Iio a₁ => (ψ'.symm (fL t) : M)) := by
          funext t; dsimp only [fL]; simp only [ψ'.symm_apply_apply]
        rw [heq_fn] at h1
        have hpt : (φ.symm a₁ : M) = (ψ'.symm (sInf (range fL)) : M) := tendsto_nhds_unique h1 h2
        have ha1A : a₁ ∈ A := by
          have := (hU_mem_V (φ.symm a₁)).mp (hpt ▸ (ψ'.symm _).2)
          rwa [φ.apply_symm_apply] at this
        rw [hAa] at ha1A
        rcases ha1A with h1 | h2
        · exact lt_irrefl a₁ h1
        · exact not_lt_of_ge ha12 h2
    let fR : Ioi a₂ → ℝ := fun t =>
      ψ' ⟨(φ.symm t.1).1, (hU_mem_V _).mpr (by rw [φ.apply_symm_apply, hAa]; exact Or.inr t.2)⟩
    have hfR_cont : Continuous fR :=
      ψ'.continuous.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp (φ.symm.continuous.comp continuous_subtype_val)) _)
    have hfR_inj : Function.Injective fR := by
      intro t₁ t₂ ht
      have h1 := ψ'.injective ht
      exact Subtype.ext (φ.symm.injective (Subtype.ext (congrArg (Subtype.val : V → M) h1)))
    have hfR_mono : StrictMono fR := by
      rcases strictMono_or_strictAnti_of_continuous_injective isPreconnected_Ioi hfR_cont hfR_inj with hm | ha
      · exact hm
      · exfalso
        have hbu : BddAbove (range fR) := ⟨b₁', by
          rintro _ ⟨t, rfl⟩
          exact (h_right_map (φ.symm t.1) _ (by rw [φ.apply_symm_apply]; exact t.2)).le⟩
        have hright : ∃ δ > 0, Ioo a₂ (a₂ + δ) ⊆ Ioi a₂ := ⟨1, one_pos, fun _ ht => ht.1⟩
        have : (comap (Subtype.val : Ioi a₂ → ℝ) (𝓝[>] a₂)).NeBot := comap_nhdsGT_neBot hright
        have h1 : Tendsto (fun t : Ioi a₂ => (φ.symm t.1 : M))
            (comap Subtype.val (𝓝[>] a₂)) (𝓝 (φ.symm a₂ : M)) :=
          (continuous_subtype_val.comp φ.symm.continuous).continuousAt.tendsto.comp
            (tendsto_comap.mono_right nhdsWithin_le_nhds)
        have h2 : Tendsto (fun t : Ioi a₂ => (ψ'.symm (fR t) : M))
            (comap Subtype.val (𝓝[>] a₂)) (𝓝 (ψ'.symm (sSup (range fR)) : M)) :=
          (continuous_subtype_val.comp ψ'.symm.continuous).continuousAt.tendsto.comp
            (tendsto_sSup_of_strictAnti_right ha (fun t => t.2) hright hbu)
        have heq_fn : (fun t : Ioi a₂ => (φ.symm t.1 : M)) =
            (fun t : Ioi a₂ => (ψ'.symm (fR t) : M)) := by
          funext t; dsimp only [fR]; simp only [ψ'.symm_apply_apply]
        rw [heq_fn] at h1
        have hpt : (φ.symm a₂ : M) = (ψ'.symm (sSup (range fR)) : M) := tendsto_nhds_unique h1 h2
        have ha2A : a₂ ∈ A := by
          have := (hU_mem_V (φ.symm a₂)).mp (hpt ▸ (ψ'.symm _).2)
          rwa [φ.apply_symm_apply] at this
        rw [hAa] at ha2A
        rcases ha2A with h1 | h2
        · exact not_lt_of_ge ha12 h1
        · exact lt_irrefl a₂ h2
    refine gluing_two_half_lines hU hV φ ψ' ha12 hb12' hAa hB' h_left_map h_right_map ?_ ?_
    · intro x y hxU hxV hyU hyV hxlt hylt hlt
      have hstep := hfL_mono (show (⟨φ ⟨x, hxU⟩, hxlt⟩ : Iio a₁) < ⟨φ ⟨y, hyU⟩, hylt⟩ from hlt)
      dsimp only [fL] at hstep
      simpa only [φ.symm_apply_apply] using hstep
    · intro x y hxU hxV hyU hyV hxgt hygt hlt
      have hstep := hfR_mono (show (⟨φ ⟨x, hxU⟩, hxgt⟩ : Ioi a₂) < ⟨φ ⟨y, hyU⟩, hygt⟩ from hlt)
      dsimp only [fR] at hstep
      simpa only [φ.symm_apply_apply] using hstep

end Gluing


/-! ## Section 6: Monotone union of interval-like open sets is homeomorphic to `ℝ` -/

section MonotoneUnion

/-- Given open subsets `U ⊆ V` of `M`, a homeomorphism `φ : U ≃ₜ Ioo a b` (`a < b`), and a
homeomorphism `ψ : V ≃ₜ ℝ`, there exist `a' ≤ a < b ≤ b'` and a homeomorphism
`φ' : V ≃ₜ Ioo a' b'` extending `φ` on `U`. -/
lemma extend_interval_homeomorph {M : Type*} [TopologicalSpace M]
    {U V : Set M} (hU : IsOpen U) (hUV : U ⊆ V)
    {a b : ℝ} (hab : a < b) (φ : U ≃ₜ Ioo a b) (ψ : V ≃ₜ ℝ) :
    ∃ (a' b' : ℝ) (_ : a' < b') (φ' : V ≃ₜ Ioo a' b'),
      a' ≤ a ∧ b ≤ b' ∧ ∀ u : U, (φ' ⟨u.1, hUV u.2⟩ : ℝ) = (φ u : ℝ) := by
  -- First orient ψ so that the transition map is StrictMono
  let A₀ : Set ℝ := ψ '' {v : V | v.1 ∈ U}
  have hU_mem_A₀ : ∀ v : V, v.1 ∈ U ↔ ψ v ∈ A₀ := by
    intro v; constructor
    · intro hu; exact ⟨v, hu, rfl⟩
    · rintro ⟨v', hv'U, heq⟩; have := ψ.injective heq; rwa [← this]
  have hA₀_conn : IsPreconnected A₀ := by
    have hU_conn : IsPreconnected (univ : Set U) := by
      have : PreconnectedSpace (Ioo a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
      rw [← image_univ_of_surjective φ.symm.surjective]
      exact isPreconnected_univ.image φ.symm φ.symm.continuous.continuousOn
    let gU : U → ℝ := fun u => ψ ⟨u.1, hUV u.2⟩
    have hgU_cont : Continuous gU :=
      ψ.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
    have hA₀_eq : A₀ = gU '' univ := by
      ext t; simp only [A₀, gU, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨v, hvU, rfl⟩; exact ⟨⟨v.1, hvU⟩, rfl⟩
      · rintro ⟨u, rfl⟩; exact ⟨⟨u.1, hUV u.2⟩, u.2, rfl⟩
    rw [hA₀_eq]
    exact hU_conn.image gU hgU_cont.continuousOn
  let f₀ : A₀ → ℝ := fun t =>
    (φ ⟨(ψ.symm t.1).1, (hU_mem_A₀ _).mpr (by rw [ψ.apply_symm_apply]; exact t.2)⟩).1
  have hf₀_cont : Continuous f₀ :=
    continuous_subtype_val.comp (φ.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.comp (ψ.symm.continuous.comp continuous_subtype_val)) _))
  have hf₀_inj : Function.Injective f₀ := by
    intro t₁ t₂ ht
    have h1 := φ.injective (Subtype.ext ht)
    exact Subtype.ext (ψ.symm.injective (Subtype.ext (congrArg (Subtype.val : U → M) h1)))
  -- Obtain an oriented chart ψ' : V ≃ₜ ℝ whose transition map is StrictMono
  have hψ_orient : ∃ ψ' : V ≃ₜ ℝ,
      ∀ (x y : M) (hxU : x ∈ U) (hyU : y ∈ U),
        ψ' ⟨x, hUV hxU⟩ < ψ' ⟨y, hUV hyU⟩ → (φ ⟨x, hxU⟩ : ℝ) < (φ ⟨y, hyU⟩ : ℝ) := by
    rcases strictMono_or_strictAnti_of_continuous_injective hA₀_conn hf₀_cont hf₀_inj with hm | ha
    · refine ⟨ψ, fun x y hxU hyU hlt => ?_⟩
      have hxA : ψ ⟨x, hUV hxU⟩ ∈ A₀ := (hU_mem_A₀ _).mp hxU
      have hyA : ψ ⟨y, hUV hyU⟩ ∈ A₀ := (hU_mem_A₀ _).mp hyU
      have hstep := hm (show (⟨ψ ⟨x, hUV hxU⟩, hxA⟩ : A₀) < ⟨ψ ⟨y, hUV hyU⟩, hyA⟩ from hlt)
      dsimp only [f₀] at hstep
      have hsubx : (⟨(ψ.symm (ψ ⟨x, hUV hxU⟩)).1, (hU_mem_A₀ _).mpr (by rw [ψ.apply_symm_apply]; exact hxA)⟩ : U) = ⟨x, hxU⟩ := by
        ext; exact congrArg (Subtype.val : V → M) (ψ.symm_apply_apply _)
      have hsuby : (⟨(ψ.symm (ψ ⟨y, hUV hyU⟩)).1, (hU_mem_A₀ _).mpr (by rw [ψ.apply_symm_apply]; exact hyA)⟩ : U) = ⟨y, hyU⟩ := by
        ext; exact congrArg (Subtype.val : V → M) (ψ.symm_apply_apply _)
      rwa [hsubx, hsuby] at hstep
    · refine ⟨ψ.trans (Homeomorph.neg ℝ), fun x y hxU hyU hlt => ?_⟩
      change -(ψ ⟨x, hUV hxU⟩) < -(ψ ⟨y, hUV hyU⟩) at hlt
      have hlt' : ψ ⟨y, hUV hyU⟩ < ψ ⟨x, hUV hxU⟩ := by linarith
      have hxA : ψ ⟨x, hUV hxU⟩ ∈ A₀ := (hU_mem_A₀ _).mp hxU
      have hyA : ψ ⟨y, hUV hyU⟩ ∈ A₀ := (hU_mem_A₀ _).mp hyU
      have hstep := ha (show (⟨ψ ⟨y, hUV hyU⟩, hyA⟩ : A₀) < ⟨ψ ⟨x, hUV hxU⟩, hxA⟩ from hlt')
      dsimp only [f₀] at hstep
      have hsubx : (⟨(ψ.symm (ψ ⟨x, hUV hxU⟩)).1, (hU_mem_A₀ _).mpr (by rw [ψ.apply_symm_apply]; exact hxA)⟩ : U) = ⟨x, hxU⟩ := by
        ext; exact congrArg (Subtype.val : V → M) (ψ.symm_apply_apply _)
      have hsuby : (⟨(ψ.symm (ψ ⟨y, hUV hyU⟩)).1, (hU_mem_A₀ _).mpr (by rw [ψ.apply_symm_apply]; exact hyA)⟩ : U) = ⟨y, hyU⟩ := by
        ext; exact congrArg (Subtype.val : V → M) (ψ.symm_apply_apply _)
      rwa [hsubx, hsuby] at hstep
  rcases hψ_orient with ⟨ψ', hmono⟩
  let A : Set ℝ := ψ' '' {v : V | v.1 ∈ U}
  have hU_mem_A : ∀ v : V, v.1 ∈ U ↔ ψ' v ∈ A := by
    intro v; constructor
    · intro hu; exact ⟨v, hu, rfl⟩
    · rintro ⟨v', hv'U, heq⟩; have := ψ'.injective heq; rwa [← this]
  have hA_open : IsOpen A := ψ'.isOpenMap _ (isOpen_induced hU)
  have hA_ne : A.Nonempty := by
    let u₀ := φ.symm ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩
    exact ⟨ψ' ⟨u₀.1, hUV u₀.2⟩, ⟨⟨u₀.1, hUV u₀.2⟩, u₀.2, rfl⟩⟩
  have hA_conn : IsPreconnected A := by
    have hU_conn : IsPreconnected (univ : Set U) := by
      have : PreconnectedSpace (Ioo a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
      rw [← image_univ_of_surjective φ.symm.surjective]
      exact isPreconnected_univ.image φ.symm φ.symm.continuous.continuousOn
    let gU : U → ℝ := fun u => ψ' ⟨u.1, hUV u.2⟩
    have hgU_cont : Continuous gU :=
      ψ'.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
    have hA_eq : A = gU '' univ := by
      ext t; simp only [A, gU, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨v, hvU, rfl⟩; exact ⟨⟨v.1, hvU⟩, rfl⟩
      · rintro ⟨u, rfl⟩; exact ⟨⟨u.1, hUV u.2⟩, u.2, rfl⟩
    rw [hA_eq]
    exact hU_conn.image gU hgU_cont.continuousOn
  -- Build order iso h : A ≃o Ioo a b
  let h : A ≃o Ioo a b :=
    { toFun := fun t =>
        let v := ψ'.symm t.1
        have hvU : v.1 ∈ U := (hU_mem_A v).mpr (by dsimp only [v]; rw [ψ'.apply_symm_apply]; exact t.2)
        φ ⟨v.1, hvU⟩
      invFun := fun y =>
        let u := φ.symm y
        ⟨ψ' ⟨u.1, hUV u.2⟩, (hU_mem_A ⟨u.1, hUV u.2⟩).mp u.2⟩
      left_inv := fun t => by
        ext; dsimp only; simp only [φ.symm_apply_apply, Subtype.coe_eta, ψ'.apply_symm_apply]
      right_inv := fun y => by
        ext; dsimp only; simp only [ψ'.symm_apply_apply, Subtype.coe_eta, φ.apply_symm_apply]
      map_rel_iff' := by
        intro t₁ t₂
        have hv1 : (ψ'.symm t₁.1).1 ∈ U := (hU_mem_A _).mpr (by rw [ψ'.apply_symm_apply]; exact t₁.2)
        have hv2 : (ψ'.symm t₂.1).1 ∈ U := (hU_mem_A _).mpr (by rw [ψ'.apply_symm_apply]; exact t₂.2)
        change (φ ⟨(ψ'.symm t₁.1).1, hv1⟩ : ℝ) ≤ (φ ⟨(ψ'.symm t₂.1).1, hv2⟩ : ℝ) ↔ t₁.1 ≤ t₂.1
        constructor
        · intro hle
          by_contra hlt; push Not at hlt
          have h1 := hmono (ψ'.symm t₂.1).1 (ψ'.symm t₁.1).1 hv2 hv1
            (by rw [ψ'.apply_symm_apply, ψ'.apply_symm_apply]; exact hlt)
          linarith
        · intro hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · have : t₁ = t₂ := Subtype.ext heq; subst this; exact le_rfl
          · exact (hmono (ψ'.symm t₁.1).1 (ψ'.symm t₂.1).1 hv1 hv2
              (by rw [ψ'.apply_symm_apply, ψ'.apply_symm_apply]; exact hlt)).le }
  have h_eval : ∀ u : U, (h ⟨ψ' ⟨u.1, hUV u.2⟩, (hU_mem_A _).mp u.2⟩ : ℝ) = (φ u : ℝ) := by
    intro u
    change (φ ⟨(ψ'.symm (ψ' ⟨u.1, hUV u.2⟩)).1, _⟩ : ℝ) = (φ u : ℝ)
    congr 2; ext; exact congrArg (Subtype.val : V → M) (ψ'.symm_apply_apply _)
  -- Helper: given an OrderIso H : ℝ ≃o Ioo a' b' extending h on A, we are done!
  have finish : ∀ {a' b' : ℝ} (hab' : a' < b') (_ha' : a' ≤ a) (_hb' : b ≤ b')
      (H : ℝ ≃o Ioo a' b') (_hH : ∀ t : A, (H t.1 : ℝ) = (h t : ℝ)),
      ∃ (a' b' : ℝ) (_ : a' < b') (φ' : V ≃ₜ Ioo a' b'),
        a' ≤ a ∧ b ≤ b' ∧ ∀ u : U, (φ' ⟨u.1, hUV u.2⟩ : ℝ) = (φ u : ℝ) := by
    intro a' b' hab' ha' hb' H hH
    refine ⟨a', b', hab', ψ'.trans H.toHomeomorph, ha', hb', fun u => ?_⟩
    change (H (ψ' ⟨u.1, hUV u.2⟩) : ℝ) = (φ u : ℝ)
    rw [hH ⟨ψ' ⟨u.1, hUV u.2⟩, (hU_mem_A _).mp u.2⟩, h_eval u]
  -- Now split on the 4 cases of open_preconnected_real_cases for A
  rcases open_preconnected_real_cases hA_open hA_conn hA_ne with hAu | ⟨c, hAc⟩ | ⟨d, hAd⟩ | ⟨c, d, hcd, hAcd⟩
  · -- Case 1: A = univ
    let H : ℝ ≃o Ioo a b :=
      { toFun := fun t => h ⟨t, (Set.ext_iff.mp hAu t).mpr (mem_univ t)⟩
        invFun := fun y => (h.symm y).1
        left_inv := fun t => by simp [h.symm_apply_apply]
        right_inv := fun y => by
          dsimp only
          have : (⟨(h.symm y).1, (Set.ext_iff.mp hAu _).mpr (mem_univ _)⟩ : A) = h.symm y := Subtype.ext rfl
          rw [this, h.apply_symm_apply]
        map_rel_iff' := fun {t₁ t₂} => h.le_iff_le }
    exact finish hab le_rfl le_rfl H (fun t => by simp [H])
  · -- Case 2: A = Ioi c -> extend to Ioo (a - 1) b
    let HFun : ℝ → ℝ := fun t =>
      if ht : c < t then (h ⟨t, (Set.ext_iff.mp hAc t).mpr ht⟩).1
      else a - (c - t) / (1 + (c - t))
    have hH_mem : ∀ t, HFun t ∈ Ioo (a - 1) b := by
      intro t; dsimp only [HFun]
      by_cases ht : c < t
      · simp only [ht, ↓reduceDIte]
        have := (h ⟨t, (Set.ext_iff.mp hAc t).mpr ht⟩).2
        exact ⟨by linarith [this.1], this.2⟩
      · simp only [ht, ↓reduceDIte]
        have hct : 0 ≤ c - t := by linarith [not_lt.mp ht]
        have hlt1 : (c - t) / (1 + (c - t)) < 1 := by rw [div_lt_one (by linarith)]; linarith
        have hge0 : 0 ≤ (c - t) / (1 + (c - t)) := div_nonneg hct (by linarith)
        exact ⟨by linarith, by linarith⟩
    have hH_mono : StrictMono HFun := by
      intro t₁ t₂ ht
      dsimp only [HFun]
      by_cases h1 : c < t₁ <;> by_cases h2 : c < t₂
      · simp only [h1, h2, ↓reduceDIte]
        exact h.strictMono (show (⟨t₁, (Set.ext_iff.mp hAc t₁).mpr h1⟩ : A) < ⟨t₂, (Set.ext_iff.mp hAc t₂).mpr h2⟩ from ht)
      · exfalso; linarith [not_lt.mp h2]
      · simp only [h1, h2, ↓reduceDIte]
        have hge0 : 0 ≤ (c - t₁) / (1 + (c - t₁)) := div_nonneg (by linarith [not_lt.mp h1]) (by linarith [not_lt.mp h1])
        have hgt : a < (h ⟨t₂, (Set.ext_iff.mp hAc t₂).mpr h2⟩).1 := (h _).2.1
        linarith
      · simp only [h1, h2, ↓reduceDIte]
        have hc1 : 0 ≤ c - t₁ := by linarith [not_lt.mp h1]
        have hc2 : 0 ≤ c - t₂ := by linarith [not_lt.mp h2]
        have : (c - t₂) / (1 + (c - t₂)) < (c - t₁) / (1 + (c - t₁)) := by
          rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
        linarith
    let HInv : Ioo (a - 1) b → ℝ := fun u =>
      if hu : a < u.1 then (h.symm ⟨u.1, ⟨hu, u.2.2⟩⟩).1
      else c - (a - u.1) / (1 - (a - u.1))
    have hH_right : ∀ u : Ioo (a - 1) b, HFun (HInv u) = u.1 := by
      intro u; dsimp only [HInv]
      by_cases hu : a < u.1
      · simp only [hu, ↓reduceDIte]
        have hc : c < (h.symm ⟨u.1, ⟨hu, u.2.2⟩⟩).1 :=
          (Set.ext_iff.mp hAc _).mp (h.symm ⟨u.1, ⟨hu, u.2.2⟩⟩).2
        dsimp only [HFun]; simp only [hc, ↓reduceDIte]
        have hsub : (⟨(h.symm ⟨u.1, ⟨hu, u.2.2⟩⟩).1, (Set.ext_iff.mp hAc _).mpr hc⟩ : A) =
            h.symm ⟨u.1, ⟨hu, u.2.2⟩⟩ := Subtype.ext rfl
        rw [hsub, h.apply_symm_apply]
      · simp only [hu, ↓reduceDIte]
        have hau : 0 ≤ a - u.1 := by linarith [not_lt.mp hu]
        have hlt1 : a - u.1 < 1 := by linarith [u.2.1]
        have hpos : 0 ≤ (a - u.1) / (1 - (a - u.1)) := div_nonneg hau (by linarith)
        have hnot : ¬ c < c - (a - u.1) / (1 - (a - u.1)) := by linarith
        dsimp only [HFun]; simp only [hnot, ↓reduceDIte]
        have hne : 1 - (a - u.1) ≠ 0 := by linarith
        field_simp; ring
    let H : ℝ ≃o Ioo (a - 1) b :=
      { toFun := fun t => ⟨HFun t, hH_mem t⟩
        invFun := HInv
        left_inv := fun t => hH_mono.injective (hH_right ⟨HFun t, hH_mem t⟩)
        right_inv := fun u => Subtype.ext (hH_right u)
        map_rel_iff' := fun {t₁ t₂} => hH_mono.le_iff_le }
    exact finish (by linarith) (by linarith) le_rfl H (fun t => by
      have ht : c < t.1 := (Set.ext_iff.mp hAc t.1).mp t.2
      change HFun t.1 = (h t).1
      dsimp only [HFun]; simp only [ht, ↓reduceDIte])
  · -- Case 3: A = Iio d -> extend to Ioo a (b + 1)
    let HFun : ℝ → ℝ := fun t =>
      if ht : t < d then (h ⟨t, (Set.ext_iff.mp hAd t).mpr ht⟩).1
      else b + (t - d) / (1 + (t - d))
    have hH_mem : ∀ t, HFun t ∈ Ioo a (b + 1) := by
      intro t; dsimp only [HFun]
      by_cases ht : t < d
      · simp only [ht, ↓reduceDIte]
        have := (h ⟨t, (Set.ext_iff.mp hAd t).mpr ht⟩).2
        exact ⟨this.1, by linarith [this.2]⟩
      · simp only [ht, ↓reduceDIte]
        have htd : 0 ≤ t - d := by linarith [not_lt.mp ht]
        have hlt1 : (t - d) / (1 + (t - d)) < 1 := by rw [div_lt_one (by linarith)]; linarith
        have hge0 : 0 ≤ (t - d) / (1 + (t - d)) := div_nonneg htd (by linarith)
        exact ⟨by linarith, by linarith⟩
    have hH_mono : StrictMono HFun := by
      intro t₁ t₂ ht
      dsimp only [HFun]
      by_cases h1 : t₁ < d <;> by_cases h2 : t₂ < d
      · simp only [h1, h2, ↓reduceDIte]
        exact h.strictMono (show (⟨t₁, (Set.ext_iff.mp hAd t₁).mpr h1⟩ : A) < ⟨t₂, (Set.ext_iff.mp hAd t₂).mpr h2⟩ from ht)
      · simp only [h1, h2, ↓reduceDIte]
        have hge0 : 0 ≤ (t₂ - d) / (1 + (t₂ - d)) := div_nonneg (by linarith [not_lt.mp h2]) (by linarith [not_lt.mp h2])
        have hlt : (h ⟨t₁, (Set.ext_iff.mp hAd t₁).mpr h1⟩).1 < b := (h _).2.2
        linarith
      · exfalso; linarith [not_lt.mp h1]
      · simp only [h1, h2, ↓reduceDIte]
        have hd1 : 0 ≤ t₁ - d := by linarith [not_lt.mp h1]
        have hd2 : 0 ≤ t₂ - d := by linarith [not_lt.mp h2]
        have : (t₁ - d) / (1 + (t₁ - d)) < (t₂ - d) / (1 + (t₂ - d)) := by
          rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
        linarith
    let HInv : Ioo a (b + 1) → ℝ := fun u =>
      if hu : u.1 < b then (h.symm ⟨u.1, ⟨u.2.1, hu⟩⟩).1
      else d + (u.1 - b) / (1 - (u.1 - b))
    have hH_right : ∀ u : Ioo a (b + 1), HFun (HInv u) = u.1 := by
      intro u; dsimp only [HInv]
      by_cases hu : u.1 < b
      · simp only [hu, ↓reduceDIte]
        have hd : (h.symm ⟨u.1, ⟨u.2.1, hu⟩⟩).1 < d :=
          (Set.ext_iff.mp hAd _).mp (h.symm ⟨u.1, ⟨u.2.1, hu⟩⟩).2
        dsimp only [HFun]; simp only [hd, ↓reduceDIte]
        have hsub : (⟨(h.symm ⟨u.1, ⟨u.2.1, hu⟩⟩).1, (Set.ext_iff.mp hAd _).mpr hd⟩ : A) =
            h.symm ⟨u.1, ⟨u.2.1, hu⟩⟩ := Subtype.ext rfl
        rw [hsub, h.apply_symm_apply]
      · simp only [hu, ↓reduceDIte]
        have hub : 0 ≤ u.1 - b := by linarith [not_lt.mp hu]
        have hlt1 : u.1 - b < 1 := by linarith [u.2.2]
        have hpos : 0 ≤ (u.1 - b) / (1 - (u.1 - b)) := div_nonneg hub (by linarith)
        have hnot : ¬ d + (u.1 - b) / (1 - (u.1 - b)) < d := by linarith
        dsimp only [HFun]; simp only [hnot, ↓reduceDIte]
        have hne : 1 - (u.1 - b) ≠ 0 := by linarith
        field_simp; ring
    let H : ℝ ≃o Ioo a (b + 1) :=
      { toFun := fun t => ⟨HFun t, hH_mem t⟩
        invFun := HInv
        left_inv := fun t => hH_mono.injective (hH_right ⟨HFun t, hH_mem t⟩)
        right_inv := fun u => Subtype.ext (hH_right u)
        map_rel_iff' := fun {t₁ t₂} => hH_mono.le_iff_le }
    exact finish (by linarith) le_rfl (by linarith) H (fun t => by
      have ht : t.1 < d := (Set.ext_iff.mp hAd t.1).mp t.2
      change HFun t.1 = (h t).1
      dsimp only [HFun]; simp only [ht, ↓reduceDIte])
  · -- Case 4: A = Ioo c d -> extend to Ioo (a - 1) (b + 1)
    let HFun : ℝ → ℝ := fun t =>
      if ht1 : t ≤ c then a - (c - t) / (1 + (c - t))
      else if ht2 : t < d then (h ⟨t, (Set.ext_iff.mp hAcd t).mpr ⟨not_le.mp ht1, ht2⟩⟩).1
      else b + (t - d) / (1 + (t - d))
    have hH_mem : ∀ t, HFun t ∈ Ioo (a - 1) (b + 1) := by
      intro t; dsimp only [HFun]
      by_cases ht1 : t ≤ c
      · simp only [ht1, ↓reduceDIte]
        have hct : 0 ≤ c - t := by linarith
        have hlt1 : (c - t) / (1 + (c - t)) < 1 := by rw [div_lt_one (by linarith)]; linarith
        have hge0 : 0 ≤ (c - t) / (1 + (c - t)) := div_nonneg hct (by linarith)
        exact ⟨by linarith, by linarith⟩
      · by_cases ht2 : t < d
        · simp only [ht1, ht2, ↓reduceDIte]
          have := (h ⟨t, (Set.ext_iff.mp hAcd t).mpr ⟨not_le.mp ht1, ht2⟩⟩).2
          exact ⟨by linarith [this.1], by linarith [this.2]⟩
        · simp only [ht1, ht2, ↓reduceDIte]
          have htd : 0 ≤ t - d := by linarith [not_lt.mp ht2]
          have hlt1 : (t - d) / (1 + (t - d)) < 1 := by rw [div_lt_one (by linarith)]; linarith
          have hge0 : 0 ≤ (t - d) / (1 + (t - d)) := div_nonneg htd (by linarith)
          exact ⟨by linarith, by linarith⟩
    have hH_mono : StrictMono HFun := by
      intro t₁ t₂ ht
      dsimp only [HFun]
      by_cases h1 : t₁ ≤ c
      · simp only [h1, ↓reduceDIte]
        have hge0 : 0 ≤ (c - t₁) / (1 + (c - t₁)) := div_nonneg (by linarith) (by linarith)
        by_cases h2 : t₂ ≤ c
        · simp only [h2, ↓reduceDIte]
          have : (c - t₂) / (1 + (c - t₂)) < (c - t₁) / (1 + (c - t₁)) := by
            rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
          linarith
        · by_cases h3 : t₂ < d
          · simp only [h2, h3, ↓reduceDIte]
            have hgt : a < (h ⟨t₂, (Set.ext_iff.mp hAcd t₂).mpr ⟨not_le.mp h2, h3⟩⟩).1 := (h _).2.1
            linarith
          · simp only [h2, h3, ↓reduceDIte]
            have hge0' : 0 ≤ (t₂ - d) / (1 + (t₂ - d)) := div_nonneg (by linarith [not_lt.mp h3]) (by linarith [not_lt.mp h3])
            linarith
      · have h2 : ¬ t₂ ≤ c := by linarith [not_le.mp h1]
        by_cases h3 : t₁ < d
        · by_cases h4 : t₂ < d
          · simp only [h1, h2, h3, h4, ↓reduceDIte]
            exact h.strictMono (show (⟨t₁, (Set.ext_iff.mp hAcd t₁).mpr ⟨not_le.mp h1, h3⟩⟩ : A) <
              ⟨t₂, (Set.ext_iff.mp hAcd t₂).mpr ⟨not_le.mp h2, h4⟩⟩ from ht)
          · simp only [h1, h2, h3, h4, ↓reduceDIte]
            have hlt : (h ⟨t₁, (Set.ext_iff.mp hAcd t₁).mpr ⟨not_le.mp h1, h3⟩⟩).1 < b := (h _).2.2
            have hge0' : 0 ≤ (t₂ - d) / (1 + (t₂ - d)) := div_nonneg (by linarith [not_lt.mp h4]) (by linarith [not_lt.mp h4])
            linarith
        · have h4 : ¬ t₂ < d := by linarith [not_lt.mp h3]
          simp only [h1, h2, h3, h4, ↓reduceDIte]
          have hd1 : 0 ≤ t₁ - d := by linarith [not_lt.mp h3]
          have hd2 : 0 ≤ t₂ - d := by linarith [not_lt.mp h4]
          have : (t₁ - d) / (1 + (t₁ - d)) < (t₂ - d) / (1 + (t₂ - d)) := by
            rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
          linarith
    let HInv : Ioo (a - 1) (b + 1) → ℝ := fun u =>
      if hu1 : u.1 ≤ a then c - (a - u.1) / (1 - (a - u.1))
      else if hu2 : u.1 < b then (h.symm ⟨u.1, ⟨not_le.mp hu1, hu2⟩⟩).1
      else d + (u.1 - b) / (1 - (u.1 - b))
    have hH_right : ∀ u : Ioo (a - 1) (b + 1), HFun (HInv u) = u.1 := by
      intro u; dsimp only [HInv]
      by_cases hu1 : u.1 ≤ a
      · simp only [hu1, ↓reduceDIte]
        have hau : 0 ≤ a - u.1 := by linarith
        have hlt1 : a - u.1 < 1 := by linarith [u.2.1]
        have hpos : 0 ≤ (a - u.1) / (1 - (a - u.1)) := div_nonneg hau (by linarith)
        have hle : c - (a - u.1) / (1 - (a - u.1)) ≤ c := by linarith
        dsimp only [HFun]; simp only [hle, ↓reduceDIte]
        have hne : 1 - (a - u.1) ≠ 0 := by linarith
        field_simp; ring
      · by_cases hu2 : u.1 < b
        · simp only [hu1, hu2, ↓reduceDIte]
          have hmem : (h.symm ⟨u.1, ⟨not_le.mp hu1, hu2⟩⟩).1 ∈ Ioo c d :=
            (Set.ext_iff.mp hAcd _).mp (h.symm ⟨u.1, ⟨not_le.mp hu1, hu2⟩⟩).2
          have hnot : ¬ (h.symm ⟨u.1, ⟨not_le.mp hu1, hu2⟩⟩).1 ≤ c := not_le.mpr hmem.1
          have hlt : (h.symm ⟨u.1, ⟨not_le.mp hu1, hu2⟩⟩).1 < d := hmem.2
          dsimp only [HFun]; simp only [hnot, hlt, ↓reduceDIte]
          have hsub : (⟨(h.symm ⟨u.1, ⟨not_le.mp hu1, hu2⟩⟩).1,
              (Set.ext_iff.mp hAcd _).mpr ⟨not_le.mp hnot, hlt⟩⟩ : A) =
              h.symm ⟨u.1, ⟨not_le.mp hu1, hu2⟩⟩ := Subtype.ext rfl
          rw [hsub, h.apply_symm_apply]
        · simp only [hu1, hu2, ↓reduceDIte]
          have hub : 0 ≤ u.1 - b := by linarith [not_lt.mp hu2]
          have hlt1 : u.1 - b < 1 := by linarith [u.2.2]
          have hpos : 0 ≤ (u.1 - b) / (1 - (u.1 - b)) := div_nonneg hub (by linarith)
          have hnot1 : ¬ d + (u.1 - b) / (1 - (u.1 - b)) ≤ c := by linarith
          have hnot2 : ¬ d + (u.1 - b) / (1 - (u.1 - b)) < d := by linarith
          dsimp only [HFun]; simp only [hnot1, hnot2, ↓reduceDIte]
          have hne : 1 - (u.1 - b) ≠ 0 := by linarith
          field_simp; ring
    let H : ℝ ≃o Ioo (a - 1) (b + 1) :=
      { toFun := fun t => ⟨HFun t, hH_mem t⟩
        invFun := HInv
        left_inv := fun t => hH_mono.injective (hH_right ⟨HFun t, hH_mem t⟩)
        right_inv := fun u => Subtype.ext (hH_right u)
        map_rel_iff' := fun {t₁ t₂} => hH_mono.le_iff_le }
    exact finish (by linarith) (by linarith) (by linarith) H (fun t => by
      have ht : t.1 ∈ Ioo c d := (Set.ext_iff.mp hAcd t.1).mp t.2
      have hnot : ¬ t.1 ≤ c := not_le.mpr ht.1
      change HFun t.1 = (h t).1
      dsimp only [HFun]; simp only [hnot, ht.2, ↓reduceDIte])

/-- A space `M` that is the increasing union of open sets `W n ≃ₜ ℝ` is homeomorphic to `ℝ`. -/
lemma monotone_union_homeomorph_real {M : Type*} [TopologicalSpace M]
    (W : ℕ → Set M) (hopen : ∀ n, IsOpen (W n)) (hreal : ∀ n, Nonempty (W n ≃ₜ ℝ))
    (hmono : ∀ n, W n ⊆ W (n + 1)) (hcov : ⋃ n, W n = univ) :
    Nonempty (M ≃ₜ ℝ) := by
  -- Helper: W n ⊆ W m for n ≤ m
  have hle_sub : ∀ {n m}, n ≤ m → W n ⊆ W m := by
    intro n m hnm
    induction hnm with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (hmono _)
  -- Recursively construct compatible homeomorphisms φ n : W n ≃ₜ Ioo (a n) (b n)
  let Chart (n : ℕ) := Σ (p : ℝ × ℝ), Σ' (_h : p.1 < p.2), W n ≃ₜ Ioo p.1 p.2
  let step : ∀ (n : ℕ) (prev : Chart n), { c : Chart (n + 1) //
      c.1.1 ≤ prev.1.1 ∧ prev.1.2 ≤ c.1.2 ∧
      ∀ u : W n, (c.2.2 ⟨u.1, hmono n u.2⟩ : ℝ) = (prev.2.2 u : ℝ) } := fun n prev => by
    have hex := extend_interval_homeomorph (hopen n) (hmono n) prev.2.1 prev.2.2
      (Classical.choice (hreal (n + 1)))
    let a' := Classical.choose hex
    let h1 := Classical.choose_spec hex
    let b' := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let hab' := Classical.choose h2
    let h3 := Classical.choose_spec h2
    let φ' := Classical.choose h3
    let h4 := Classical.choose_spec h3
    exact ⟨⟨(a', b'), ⟨hab', φ'⟩⟩, h4⟩
  let seq : ∀ n, Chart n := Nat.rec
    ⟨(0, 1), ⟨zero_lt_one, (Classical.choice (hreal 0)).trans (realHomeomorphIoo zero_lt_one)⟩⟩
    (fun n prev => (step n prev).1)
  let a : ℕ → ℝ := fun n => (seq n).1.1
  let b : ℕ → ℝ := fun n => (seq n).1.2
  have hab : ∀ n, a n < b n := fun n => (seq n).2.1
  let φ : ∀ n, W n ≃ₜ Ioo (a n) (b n) := fun n => (seq n).2.2
  have ha_anti : ∀ n, a (n + 1) ≤ a n := fun n => (step n (seq n)).2.1
  have hb_mono : ∀ n, b n ≤ b (n + 1) := fun n => (step n (seq n)).2.2.1
  have hstep_eq : ∀ n (u : W n), (φ (n + 1) ⟨u.1, hmono n u.2⟩ : ℝ) = (φ n u : ℝ) :=
    fun n u => (step n (seq n)).2.2.2 u
  have hcompat_le : ∀ {n m} (hnm : n ≤ m) (x : M) (hx : x ∈ W n),
      (φ m ⟨x, hle_sub hnm hx⟩ : ℝ) = (φ n ⟨x, hx⟩ : ℝ) := by
    intro n m hnm x hx
    induction hnm with
    | refl => rfl
    | @step k hnk ih =>
      rw [hstep_eq k ⟨x, hle_sub hnk hx⟩, ih]
  have hcompat_any : ∀ {n m} (x : M) (hxn : x ∈ W n) (hxm : x ∈ W m),
      (φ n ⟨x, hxn⟩ : ℝ) = (φ m ⟨x, hxm⟩ : ℝ) := by
    intro n m x hxn hxm
    rcases le_total n m with hnm | hmn
    · exact (hcompat_le hnm x hxn).symm
    · exact hcompat_le hmn x hxm
  -- Target open interval I = ⋃ n, Ioo (a n) (b n)
  let I : Set ℝ := ⋃ n, Ioo (a n) (b n)
  have hI_open : IsOpen I := isOpen_iUnion (fun _ => isOpen_Ioo)
  have hI_ne : I.Nonempty := ⟨(a 0 + b 0) / 2, mem_iUnion.mpr ⟨0, ⟨by linarith [hab 0], by linarith [hab 0]⟩⟩⟩
  have hI_sub : ∀ {n m}, n ≤ m → Ioo (a n) (b n) ⊆ Ioo (a m) (b m) := by
    intro n m hnm
    induction hnm with
    | refl => exact Subset.rfl
    | @step k _ ih =>
      exact ih.trans (Ioo_subset_Ioo (ha_anti k) (hb_mono k))
  have hI_conn : IsPreconnected I := by
    let p₀ : ℝ := (a 0 + b 0) / 2
    have hp₀ : ∀ n, p₀ ∈ Ioo (a n) (b n) := fun n =>
      hI_sub (Nat.zero_le n) ⟨by dsimp only [p₀]; linarith [hab 0], by dsimp only [p₀]; linarith [hab 0]⟩
    exact isPreconnected_iUnion ⟨p₀, mem_iInter.mpr hp₀⟩ (fun _ => isPreconnected_Ioo)
  -- Global map Φ : M → I
  let idx : M → ℕ := fun x => Classical.choose (mem_iUnion.mp (hcov.symm ▸ mem_univ x))
  have hidx : ∀ x, x ∈ W (idx x) := fun x => Classical.choose_spec (mem_iUnion.mp (hcov.symm ▸ mem_univ x))
  let Φ : M → I := fun x =>
    ⟨(φ (idx x) ⟨x, hidx x⟩ : ℝ), mem_iUnion.mpr ⟨idx x, (φ (idx x) ⟨x, hidx x⟩).2⟩⟩
  have hΦ_eq : ∀ n (x : W n), (Φ x.1 : ℝ) = (φ n x : ℝ) := by
    intro n x
    exact hcompat_any x.1 (hidx x.1) x.2
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    let m := max (idx x) (idx y)
    have hxm : x ∈ W m := hle_sub (le_max_left _ _) (hidx x)
    have hym : y ∈ W m := hle_sub (le_max_right _ _) (hidx y)
    have hval : (φ m ⟨x, hxm⟩ : ℝ) = (φ m ⟨y, hym⟩ : ℝ) := by
      rw [← hΦ_eq m ⟨x, hxm⟩, ← hΦ_eq m ⟨y, hym⟩, congrArg Subtype.val hxy]
    have hsub := (φ m).injective (Subtype.ext hval)
    exact congrArg (Subtype.val : W m → M) hsub
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨r, hr⟩
    rcases mem_iUnion.mp hr with ⟨n, hrn⟩
    let u := (φ n).symm ⟨r, hrn⟩
    refine ⟨u.1, Subtype.ext ?_⟩
    rw [hΦ_eq n u]
    exact congrArg Subtype.val ((φ n).apply_symm_apply ⟨r, hrn⟩)
  let e : M ≃ I := Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  let Vcov : ℕ → Set I := fun n => (Subtype.val : I → ℝ) ⁻¹' Ioo (a n) (b n)
  have hVcov_open : ∀ n, IsOpen (Vcov n) := fun _ => isOpen_induced isOpen_Ioo
  have hVcov_eq : ⋃ n, Vcov n = univ := by
    ext ⟨r, hr⟩; simp only [Vcov, mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact mem_iUnion.mp hr
  let fcov : ∀ n, W n ≃ₜ Vcov n := fun n =>
    (φ n).trans
      { toFun := fun y => ⟨⟨y.1, mem_iUnion.mpr ⟨n, y.2⟩⟩, y.2⟩
        invFun := fun z => ⟨z.1.1, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
        continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
  have hcompat : ∀ n (x : W n), ((fcov n x : Vcov n) : I) = e x.1 := by
    intro n x
    apply Subtype.ext
    exact (hΦ_eq n x).symm
  let eMI : M ≃ₜ I := homeomorphOfOpenCover e W Vcov hopen hVcov_open hcov hVcov_eq fcov hcompat
  rcases nonempty_homeomorph_real_of_open_preconnected hI_open hI_conn hI_ne with ⟨eIR⟩
  exact ⟨eMI.trans eIR⟩

end MonotoneUnion

/-! ## Section 7: Classification of Connected 1-Manifolds Without Boundary -/

/-- Every point of a 1-manifold `M` has an open neighborhood homeomorphic to `ℝ`. -/
lemma exists_open_nhd_homeomorph_real {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ ℝ) := by
  let c := chartAt (EuclideanSpace ℝ (Fin 1)) x
  let y : ℝ := euclid1HomeomorphReal (c x)
  have hy_mem : y ∈ euclid1HomeomorphReal '' c.target :=
    ⟨c x, c.map_source (mem_chart_source _ x), rfl⟩
  have htarget_open : IsOpen (euclid1HomeomorphReal '' c.target) :=
    euclid1HomeomorphReal.isOpenMap _ c.open_target
  rcases Metric.isOpen_iff.mp htarget_open y hy_mem with ⟨ε, hε, hball⟩
  have hIoo_sub : Ioo (y - ε) (y + ε) ⊆ euclid1HomeomorphReal '' c.target := by
    intro t ht
    exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  let U : Set M := c.source ∩ c ⁻¹' (euclid1HomeomorphReal ⁻¹' Ioo (y - ε) (y + ε))
  have hU_open : IsOpen U :=
    c.continuousOn_toFun.isOpen_inter_preimage c.open_source
      (isOpen_Ioo.preimage euclid1HomeomorphReal.continuous)
  have hxU : x ∈ U := ⟨mem_chart_source _ x, by change y ∈ Ioo (y - ε) (y + ε); exact ⟨by linarith, by linarith⟩⟩
  have hsymm_mem : ∀ t : Ioo (y - ε) (y + ε), euclid1HomeomorphReal.symm t.1 ∈ c.target := by
    intro t
    rcases hIoo_sub t.2 with ⟨z, hz, heq⟩
    have : euclid1HomeomorphReal.symm t.1 = z := by rw [← heq, euclid1HomeomorphReal.symm_apply_apply]
    rwa [this]
  let eUI : U ≃ₜ Ioo (y - ε) (y + ε) :=
    { toFun := fun u => ⟨euclid1HomeomorphReal (c u.1), u.2.2⟩
      invFun := fun t => ⟨c.symm (euclid1HomeomorphReal.symm t.1),
        ⟨c.map_target (hsymm_mem t), by
          change euclid1HomeomorphReal (c (c.symm (euclid1HomeomorphReal.symm t.1))) ∈ Ioo (y - ε) (y + ε)
          rw [c.right_inv (hsymm_mem t), euclid1HomeomorphReal.apply_symm_apply]
          exact t.2⟩⟩
      left_inv := fun u => by
        ext; dsimp only; rw [euclid1HomeomorphReal.symm_apply_apply, c.left_inv u.2.1]
      right_inv := fun t => by
        ext; dsimp only; rw [c.right_inv (hsymm_mem t), euclid1HomeomorphReal.apply_symm_apply]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine euclid1HomeomorphReal.continuous.comp ?_
        exact c.continuousOn_toFun.comp_continuous continuous_subtype_val (fun u => u.2.1)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact c.continuousOn_invFun.comp_continuous
          (euclid1HomeomorphReal.symm.continuous.comp continuous_subtype_val) hsymm_mem }
  exact ⟨U, hU_open, hxU, ⟨eUI.trans (realHomeomorphIoo (by linarith : y - ε < y + ε)).symm⟩⟩

/-- If an open subset `W ⊆ M` of a connected Hausdorff space `M` is homeomorphic to `Circle`,
then `W = univ` and `M ≃ₜ Circle`. -/
lemma homeomorph_circle_of_open_subset_circle {M : Type*} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] {W : Set M} (hWopen : IsOpen W) (e : W ≃ₜ Circle) :
    Nonempty (M ≃ₜ Circle) := by
  have hWne : W.Nonempty := ⟨(e.symm 1).1, (e.symm 1).2⟩
  have hWcomp : IsCompact W := by
    have h1 : IsCompact (univ : Set Circle) := isCompact_univ
    have h2 : W = (Subtype.val : W → M) '' (e.symm '' univ) := by
      rw [image_univ_of_surjective e.symm.surjective, image_univ, Subtype.range_coe]
    rw [h2]
    exact (h1.image e.symm.continuous).image continuous_subtype_val
  have hWclopen : IsClopen W := ⟨hWcomp.isClosed, hWopen⟩
  have hWuniv : W = univ := hWclopen.eq_univ hWne
  exact ⟨(Homeomorph.Set.univ M).symm.trans ((Homeomorph.setCongr hWuniv.symm).trans e)⟩

end OneManifoldClass

open OneManifoldClass in
open scoped Classical in
/-- **Classification of Connected 1-Manifolds Without Boundary**:
Every connected, second-countable, Hausdorff topological 1-manifold without boundary is
homeomorphic to either `ℝ` or `Circle`. -/
theorem one_manifold_classification
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] :
    Nonempty (M ≃ₜ ℝ) ∨ Nonempty (M ≃ₜ Circle) := by
  -- Step 1: Cover M by a countable family V : ℕ → Set M of open sets each homeomorphic to ℝ
  have hloc : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ ℝ) :=
    exists_open_nhd_homeomorph_real
  choose U_pt hU_open hU_mem hU_real using hloc
  have hcov_all : ⋃ x : M, U_pt x = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]; exact ⟨x, hU_mem x⟩
  rcases TopologicalSpace.isOpen_iUnion_countable U_pt hU_open with ⟨t, ht_count, ht_eq⟩
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have h1 : (univ : Set M) = ∅ := by
      rw [← hcov_all, ← ht_eq, hemp, biUnion_empty]
    rcases ConnectedSpace.toNonempty (α := M) with ⟨x⟩
    exact absurd (h1 ▸ mem_univ x) (notMem_empty x)
  rcases ht_count.exists_eq_range ht_ne with ⟨f, hf⟩
  let V : ℕ → Set M := fun k => U_pt (f k)
  have hV_open : ∀ k, IsOpen (V k) := fun k => hU_open (f k)
  have hV_real : ∀ k, Nonempty (V k ≃ₜ ℝ) := fun k => hU_real (f k)
  have hV_cov : ⋃ k, V k = univ := by
    rw [← hcov_all, ← ht_eq, hf, biUnion_range]
  -- Step 2: Build an increasing chain S : ℕ → Finset ℕ by always picking the least new index meeting W n
  let P : Finset ℕ → ℕ → Prop := fun s k => k ∉ s ∧ ((⋃ i ∈ s, V i) ∩ V k).Nonempty
  let : ∀ s, DecidablePred (P s) := fun s => Classical.decPred (P s)
  let stepS : Finset ℕ → Finset ℕ := fun s =>
    if h : ∃ k, P s k then
      insert (Nat.find h) s
    else s
  let S : ℕ → Finset ℕ := Nat.rec {0} (fun _ s => stepS s)
  let W : ℕ → Set M := fun n => ⋃ i ∈ S n, V i
  have hS_sub : ∀ n, S n ⊆ S (n + 1) := by
    intro n
    change S n ⊆ stepS (S n)
    dsimp only [stepS]
    rcases Classical.em (∃ k, P (S n) k) with h | h
    · simp only [h, ↓reduceDIte]; exact Finset.subset_insert _ _
    · simp only [h, ↓reduceDIte]; exact Finset.Subset.rfl
  have hS_le : ∀ {n m}, n ≤ m → S n ⊆ S m := by
    intro n m hnm
    induction hnm with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact ih.trans (hS_sub _)
  have hW_open : ∀ n, IsOpen (W n) := fun n =>
    isOpen_biUnion (fun i _ => hV_open i)
  have hW_mono : ∀ n, W n ⊆ W (n + 1) := fun n =>
    biUnion_subset_biUnion_left (hS_sub n)
  have hW_le : ∀ {n m}, n ≤ m → W n ⊆ W m := fun hnm =>
    biUnion_subset_biUnion_left (hS_le hnm)
  -- Step 3: Prove ⋃ n, W n = univ via connectedness + least-index pigeonhole
  have hW_cov : ⋃ n, W n = univ := by
    let U_inf : Set M := ⋃ n, W n
    let I_inf : Set ℕ := {k | ∃ n, k ∈ S n}
    have hU_open' : IsOpen U_inf := isOpen_iUnion hW_open
    have hU_ne : U_inf.Nonempty := by
      have h0 : (V 0).Nonempty := by
        rcases hV_real 0 with ⟨e⟩
        exact ⟨(e.symm 0).1, (e.symm 0).2⟩
      rcases h0 with ⟨x, hx⟩
      exact ⟨x, mem_iUnion.mpr ⟨0, mem_biUnion (Finset.mem_singleton_self 0) hx⟩⟩
    -- Any V k with k ∉ I_inf must be disjoint from U_inf
    have hdisj : ∀ k, k ∉ I_inf → Disjoint U_inf (V k) := by
      intro k hk
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hne' : (U_inf ∩ V k).Nonempty := nonempty_iff_ne_empty.mpr hne
      rcases hne' with ⟨x, hxU, hxVk⟩
      rcases mem_iUnion.mp hxU with ⟨n₀, hxWn₀⟩
      -- For every n ≥ n₀, k is a valid candidate, so Nat.find picks some k_n < k not yet in S n
      have hex_step : ∀ n ≥ n₀, ∃ j, P (S n) j := by
        intro n hn
        exact ⟨k, fun hkSn => hk ⟨n, hkSn⟩, ⟨x, hW_le hn hxWn₀, hxVk⟩⟩
      let picked : ℕ → ℕ := fun m => @Nat.find (P (S (n₀ + m))) (Classical.decPred _) (hex_step (n₀ + m) (Nat.le_add_right n₀ m))
      have hpicked_lt : ∀ m, picked m < k := by
        intro m
        have hle : picked m ≤ k := Nat.find_min' (hex_step (n₀ + m) (Nat.le_add_right n₀ m))
          ⟨fun hkSn => hk ⟨n₀ + m, hkSn⟩, ⟨x, hW_le (Nat.le_add_right n₀ m) hxWn₀, hxVk⟩⟩
        have hne_k : picked m ≠ k := by
          intro heq
          have hmem : picked m ∈ S (n₀ + m + 1) := by
            change picked m ∈ stepS (S (n₀ + m))
            dsimp only [stepS]
            have hex := hex_step (n₀ + m) (Nat.le_add_right n₀ m)
            simp only [hex, ↓reduceDIte]
            exact Finset.mem_insert_self _ _
          exact hk ⟨n₀ + m + 1, heq ▸ hmem⟩
        exact lt_of_le_of_ne hle hne_k
      have hpicked_inj : Function.Injective picked := by
        intro m₁ m₂ heq
        wlog hlt : m₁ < m₂ generalizing m₁ m₂
        · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
          · rfl
          · exact (this heq.symm hgt).symm
        exfalso
        have hmem1 : picked m₁ ∈ S (n₀ + m₁ + 1) := by
          change picked m₁ ∈ stepS (S (n₀ + m₁))
          dsimp only [stepS]
          have hex := hex_step (n₀ + m₁) (Nat.le_add_right n₀ m₁)
          simp only [hex, ↓reduceDIte]
          exact Finset.mem_insert_self _ _
        have hmem2 : picked m₁ ∈ S (n₀ + m₂) := hS_le (show n₀ + m₁ + 1 ≤ n₀ + m₂ by omega) hmem1
        have hnot2 : picked m₂ ∉ S (n₀ + m₂) := (Nat.find_spec (hex_step (n₀ + m₂) (Nat.le_add_right n₀ m₂))).1
        exact hnot2 (heq ▸ hmem2)
      -- Pigeonhole: an injection ℕ → Fin k is impossible!
      let g : Fin (k + 1) → Fin k := fun i => ⟨picked i.1, hpicked_lt i.1⟩
      have hg_inj : Function.Injective g := fun i j hij =>
        Fin.ext (hpicked_inj (congrArg Fin.val hij))
      have hcard := Fintype.card_le_of_injective g hg_inj
      simp only [Fintype.card_fin] at hcard
      omega
    -- Complement of U_inf is covered by ⋃ k ∉ I_inf, V k, which is open and disjoint from U_inf
    let U_rem : Set M := ⋃ (k : ℕ) (_ : k ∉ I_inf), V k
    have hU_rem_open : IsOpen U_rem := isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => hV_open _))
    have hdisj_rem : Disjoint U_inf U_rem := by
      rw [disjoint_iUnion_right]; intro k
      rw [disjoint_iUnion_right]; intro hk
      exact hdisj k hk
    have hcov_two : U_inf ∪ U_rem = univ := by
      ext x; simp only [mem_union, mem_univ, iff_true]
      have hx : x ∈ ⋃ k, V k := hV_cov.symm ▸ mem_univ x
      rcases mem_iUnion.mp hx with ⟨k, hxVk⟩
      rcases Classical.em (k ∈ I_inf) with ⟨n, hkSn⟩ | hk
      · exact Or.inl (mem_iUnion.mpr ⟨n, mem_biUnion hkSn hxVk⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk, hxVk⟩⟩)
    have hU_inf_clopen : IsClopen U_inf := by
      refine ⟨?_, hU_open'⟩
      have hcompl : U_infᶜ = U_rem := by
        ext x; constructor
        · intro hx
          have : x ∈ U_inf ∪ U_rem := hcov_two.symm ▸ mem_univ x
          exact this.resolve_left hx
        · intro hx hxU
          exact disjoint_left.mp hdisj_rem hxU hx
      rw [← isOpen_compl_iff, hcompl]
      exact hU_rem_open
    exact hU_inf_clopen.eq_univ hU_ne
  -- Step 4: By induction, every W n is homeomorphic to ℝ or Circle
  have hW_class : ∀ n, Nonempty (W n ≃ₜ ℝ) ∨ Nonempty (W n ≃ₜ Circle) := by
    intro n
    induction n with
    | zero =>
      left
      have hW0 : W 0 = V 0 := by simp [W, S]
      rcases hV_real 0 with ⟨e⟩
      exact ⟨(Homeomorph.setCongr hW0).trans e⟩
    | succ n ih =>
      rcases ih with hR | hC
      · rcases hR with ⟨eR⟩
        rcases Classical.em (∃ k, P (S n) k) with h | h
        · have hS_eq : S (n + 1) = insert (Nat.find h) (S n) := by
            change stepS (S n) = _
            dsimp only [stepS]
            simp only [h, ↓reduceDIte]
          have hspec := Nat.find_spec h
          have hunion : W (n + 1) = W n ∪ V (Nat.find h) := by
            change (⋃ i ∈ S (n + 1), V i) = W n ∪ V (Nat.find h)
            rw [hS_eq]
            ext x; simp only [W, Finset.mem_insert, mem_iUnion, mem_union]
            constructor
            · rintro ⟨i, rfl | hi, hx⟩
              · exact Or.inr hx
              · exact Or.inl ⟨i, hi, hx⟩
            · rintro (⟨i, hi, hx⟩ | hx)
              · exact ⟨i, Or.inr hi, hx⟩
              · exact ⟨Nat.find h, Or.inl rfl, hx⟩
          rcases hV_real (Nat.find h) with ⟨eV⟩
          rcases gluing_two_interval_open_sets (hW_open n) (hV_open (Nat.find h)) eR eV hspec.2 with
            h1 | h2
          · rcases h1 with ⟨e1⟩
            exact Or.inl ⟨(Homeomorph.setCongr hunion).trans e1⟩
          · rcases h2 with ⟨e2⟩
            exact Or.inr ⟨(Homeomorph.setCongr hunion).trans e2⟩
        · have hS_eq : S (n + 1) = S n := by
            change stepS (S n) = _
            dsimp only [stepS]
            simp only [h, ↓reduceDIte]
          have hW_eq : W (n + 1) = W n := by
            change (⋃ i ∈ S (n + 1), V i) = ⋃ i ∈ S n, V i
            rw [hS_eq]
          exact Or.inl ⟨(Homeomorph.setCongr hW_eq).trans eR⟩
      · rcases hC with ⟨eC⟩
        right
        rcases homeomorph_circle_of_open_subset_circle (hW_open n) eC with ⟨eMC⟩
        have hWne : (W n).Nonempty := ⟨(eC.symm 1).1, (eC.symm 1).2⟩
        have hWcomp : IsCompact (W n) := by
          have h1 : IsCompact (univ : Set Circle) := isCompact_univ
          have h2 : W n = (Subtype.val : W n → M) '' (eC.symm '' univ) := by
            rw [image_univ_of_surjective eC.symm.surjective, image_univ, Subtype.range_coe]
          rw [h2]; exact (h1.image eC.symm.continuous).image continuous_subtype_val
        have hWclopen : IsClopen (W n) := ⟨hWcomp.isClosed, hW_open n⟩
        have hWuniv : W n = univ := hWclopen.eq_univ hWne
        have hWsucc : W (n + 1) = univ := eq_univ_of_univ_subset (hWuniv ▸ hW_mono n)
        exact ⟨(Homeomorph.setCongr hWsucc).trans ((Homeomorph.Set.univ M).trans eMC)⟩
  -- Step 5: Either some W n ≃ₜ Circle (so M ≃ₜ Circle) or all W n ≃ₜ ℝ (so M ≃ₜ ℝ)
  by_cases hC : ∃ n, Nonempty (W n ≃ₜ Circle)
  · right
    rcases hC with ⟨n, ⟨eC⟩⟩
    exact homeomorph_circle_of_open_subset_circle (hW_open n) eC
  · left
    have hAllR : ∀ n, Nonempty (W n ≃ₜ ℝ) := fun n =>
      (hW_class n).resolve_right (fun hc => hC ⟨n, hc⟩)
    exact monotone_union_homeomorph_real W hW_open hAllR hW_mono hW_cov

end ScottishBook166
