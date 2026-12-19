import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Public Definitions for Scottish Book Problem 166

Minimal Mathlib-native definition required to state Theorem 1.1 of
*Invariance Groups of Continuous Functions on Manifolds*.
-/

namespace ScottishBook166

/-- The invariance group `G^X_f = {h ∈ Homeo(X) : f ∘ h = f}` of a continuous function
`f : C(X, ℝ)` on a topological space `X`, as a subgroup of `X ≃ₜ X`. -/
def InvarianceGroup {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) : Subgroup (X ≃ₜ X) where
  carrier := {h : X ≃ₜ X | ∀ x : X, f (h x) = f x}
  mul_mem' {h₁ h₂} hh₁ hh₂ x := by
    change f (h₁ (h₂ x)) = f x
    rw [hh₁, hh₂]
  one_mem' _ := rfl
  inv_mem' {h} hh x := by
    have h' := hh (h.symm x)
    simpa using h'.symm

end ScottishBook166
