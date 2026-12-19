import ChallengeDefs
import ScottishBook166.MainTheorem

/-!
# Solution Module for Scottish Book Problem 166

Proves the locked main theorem `ScottishBook166.theorem_1_1` from `comparator/Challenge.lean`
with zero `sorry`, zero custom axioms, and only the 3 standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace ScottishBook166

theorem theorem_1_1
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (hMN : ¬ Nonempty (M ≃ₜ N)) :
    ∃ f₀ : C(M, ℝ), ∀ g : C(N, ℝ),
      ¬ Nonempty (InvarianceGroup f₀ ≃* InvarianceGroup g) :=
  theorem_1_1_proved hm hn hMN

end ScottishBook166
