import ChallengeDefs
import ScottishBook166.OneDimDichotomy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.MetricSpace.Basic

/-!
# Nontrivial Non-Vacuity Sanity Checks

Verifies that the hypotheses of `theorem_1_1` and `theorem_1_2_a` are satisfied by
concrete non-homeomorphic manifolds (`Circle` vs `ℝ`), and that `circleMaxNegSin` agrees
with `max 0 (-Real.sin θ)` on `e^{iθ}`.
-/

namespace ScottishBook166.SanityChecks

/-- `circleMaxNegSin (Circle.exp θ) = max 0 (-Real.sin θ)` for every `θ : ℝ`. -/
lemma circleMaxNegSin_exp (θ : ℝ) :
    circleMaxNegSin (Circle.exp θ) = max 0 (-Real.sin θ) := by
  simp [circleMaxNegSin, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_sin]

/-- `Circle` and `ℝ` are non-homeomorphic (compact vs non-compact). -/
lemma circle_not_homeomorph_real : ¬ Nonempty (Circle ≃ₜ ℝ) := by
  rintro ⟨e⟩
  have hcomp : IsCompact (Set.univ : Set ℝ) := by
    rw [← Set.range_eq_univ.mpr e.surjective]
    exact isCompact_range e.continuous
  exact (not_compactSpace_iff.mpr inferInstance) (isCompact_univ_iff.mp hcomp)

/-- `realSin` has nontrivial invariance group: translation by `2π` preserves `sin`. -/
lemma realSin_invariance_nontrivial :
    ∃ h : InvarianceGroup realSin, h ≠ 1 := by
  let t : ℝ ≃ₜ ℝ := Homeomorph.addRight (2 * Real.pi)
  have ht : t ∈ InvarianceGroup realSin := by
    intro x
    change Real.sin (x + 2 * Real.pi) = Real.sin x
    exact Real.sin_add_two_pi x
  refine ⟨⟨t, ht⟩, ?_⟩
  intro h
  have h0 : (t 0 : ℝ) = (0 : ℝ) := congrArg (fun u : InvarianceGroup realSin => (u : ℝ ≃ₜ ℝ) 0) h
  simp [t] at h0

end ScottishBook166.SanityChecks
