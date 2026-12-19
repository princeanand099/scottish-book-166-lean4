import ChallengeDefs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Main Theorem for Scottish Book Problem 166

Exact, unweakened Lean 4 statement of the main theorem (Theorem 1.1) of
*Invariance Groups of Continuous Functions on Manifolds*.
-/

namespace ScottishBook166

/-- **Theorem 1.1** (Resolution of Scottish Book Problem 166):
Let `M` and `N` be non-homeomorphic connected, second-countable, Hausdorff topological
manifolds without boundary of dimensions `m, n ≥ 1`. Then there exists `f₀ ∈ C(M, ℝ)`
such that `G^M_{f₀} ≇ G^N_g` as abstract groups for every `g ∈ C(N, ℝ)`. -/
theorem theorem_1_1
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (hMN : ¬ Nonempty (M ≃ₜ N)) :
    ∃ f₀ : C(M, ℝ), ∀ g : C(N, ℝ),
      ¬ Nonempty (InvarianceGroup f₀ ≃* InvarianceGroup g) := by
  sorry

end ScottishBook166
