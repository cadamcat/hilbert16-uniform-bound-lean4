import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.OneRateLayers.PathSupply.PathStart
/-!
# Comparison kinds of seed thresholds

The comparisons of the thresholds of seed families are reference logarithms,
rates, gaps between two reference logarithms and gaps between two rates. All of
them diverge on every path with path estimates, and they are uniformly large on
the full estimate ranges of a tail of controlled variations.

Source: `02-flags.tex:366–407`; `04-calculus.tex:704–794`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/-- A comparison of a seed threshold: a reference logarithm, a rate, the gap between
two reference logarithms, or the gap between two rates. -/
def StandardKind (e : RateExpression m) : Prop :=
  (∃ j, e = .logarithm j) ∨ (∃ j, e = .speed j) ∨
    (∃ i j : Fin m, i < j ∧ e = .add (.logarithm i) (.mul (.constant (-1)) (.logarithm j))) ∨
    ∃ i j : Fin m, i < j ∧ e = .add (.speed i) (.mul (.constant (-1)) (.speed j))

/-- Coverage comparisons are seed comparisons. -/
theorem standardKind_of_chartComparison {e : RateExpression m × ℝ} (h : ChartComparison e) :
    StandardKind e.1 := by
  rcases h with ⟨j, hj⟩ | ⟨i, j, hij, hj⟩
  · exact Or.inl ⟨j, hj⟩
  · exact Or.inr (Or.inr (Or.inl ⟨i, j, hij, hj⟩))

/-- Rate expressions only see the reference logarithms of a path. -/
theorem eval_withStart (P : FreePath F) (s : ℝ) (hs : P.start ≤ s) (hsa : s < P.anchor)
    (e : RateExpression m) : e.eval (FreePath.withStart P s hs hsa) = e.eval P := by
  induction e with
  | constant c => rfl
  | logarithm j => rfl
  | scale j => rfl
  | speed j => rfl
  | add a b iha ihb => simp only [RateExpression.eval, iha, ihb]
  | mul a b iha ihb => simp only [RateExpression.eval, iha, ihb]
  | inv a iha => simp only [RateExpression.eval, iha]
  | exp a iha => simp only [RateExpression.eval, iha]
  | log a iha => simp only [RateExpression.eval, iha]
  | sinceAnchor => rfl

end Hilbert16.OneRateLayers.PathSupply
