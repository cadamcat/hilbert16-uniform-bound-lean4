import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowProductTruncate
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

/- Source: 04-calculus.tex:245–277,315–346.
Induct on r. At zero both powers are one. At the successor use
CoefficientsEqBelow.mulTrunc with lower bounds zero; lowerBound_powTrunc
retains those bounds for both earlier powers. Simplify M-0 only.
-/
/-- powTrunc.
Source: 04-calculus.tex:245–277,315–346. -/
theorem TaylorSeries.CoefficientsEqBelow.powTrunc
    (v : TermValuation m d) (M M1 M2 : ℝ) (x y : TaylorSeries m d)
    (hM1 : M ≤ M1) (hM2 : M ≤ M2)
    (hx : TaylorSeries.LowerBound 0 x) (hy : TaylorSeries.LowerBound 0 y)
    (hxy : TaylorSeries.CoefficientsEqBelow v M x y) (r : ℕ) :
    TaylorSeries.CoefficientsEqBelow v M
      (TaylorSeries.powTrunc M1 x r) (TaylorSeries.powTrunc M2 y r) := by
  induction r with
  | zero =>
      intro c hc
      rfl
  | succ r ihr =>
      change TaylorSeries.CoefficientsEqBelow v M
        (TaylorSeries.mulTrunc M1 (TaylorSeries.powTrunc M1 x r) x)
        (TaylorSeries.mulTrunc M2 (TaylorSeries.powTrunc M2 y r) y)
      exact TaylorSeries.CoefficientsEqBelow.mulTrunc v M M1 M2 0 0
        (TaylorSeries.powTrunc M1 x r) (TaylorSeries.powTrunc M2 y r) x y
        hM1 hM2
        (TaylorSeries.lowerBound_powTrunc hx r) (TaylorSeries.lowerBound_powTrunc hy r)
        hx hy
        (by simpa only [sub_zero] using ihr)
        (by simpa only [sub_zero] using hxy)

end Hilbert16.ExponentialMonomial
