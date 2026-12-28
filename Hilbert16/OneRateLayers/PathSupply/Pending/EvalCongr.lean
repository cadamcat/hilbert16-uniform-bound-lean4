import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
/-!
# Rate expressions depend only on the reference logarithms
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

/- Proof sketch. Induction on `e`. The base cases `logarithm`, `scale`, `speed`
unfold `RateExpression.eval`, `FreePath.scale`, `FreePath.rate` and rewrite with
`h`; `sinceAnchor` rewrites with `hanchor`; `constant` is `rfl`; the compound cases follow from the induction
hypotheses by `simp only [RateExpression.eval, *]` (or `funext` and `rw`). -/
/-- Two free paths with the same reference logarithms and the same anchor give
every rate expression the same values. -/
theorem rateExpression_eval_eq_of_referenceLog {m k : ℕ} {F : FlagSignature m k}
    {P Q : FreePath F} (h : P.referenceLog = Q.referenceLog) (hanchor : P.anchor = Q.anchor)
    (e : RateExpression m) :
    e.eval P = e.eval Q := by
  funext u
  induction e with
  | constant c => rfl
  | logarithm j =>
      exact congrFun (congrFun h j) u
  | scale j =>
      change Real.exp (P.referenceLog j u) = Real.exp (Q.referenceLog j u)
      exact congrArg Real.exp (congrFun (congrFun h j) u)
  | speed j =>
      change deriv (P.referenceLog j) u = deriv (Q.referenceLog j) u
      exact congrArg (fun f : ℝ → ℝ => deriv f u) (congrFun h j)
  | add a b ha hb => simp [RateExpression.eval, ha, hb]
  | mul a b ha hb => simp [RateExpression.eval, ha, hb]
  | inv a ha => simp [RateExpression.eval, ha]
  | exp a ha => simp [RateExpression.eval, ha]
  | log a ha => simp [RateExpression.eval, ha]
  | sinceAnchor =>
      change u - P.anchor = u - Q.anchor
      rw [hanchor]

end Hilbert16.OneRateLayers.PathSupply
