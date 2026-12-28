import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowExpSubOne
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem TaylorSeries.coefficientValue_append
    (v : TermValuation m d) (c : ℝ) (x y : TaylorSeries m d) :
    TaylorSeries.coefficientValue v c (x ++ y) =
      TaylorSeries.coefficientValue v c x + TaylorSeries.coefficientValue v c y := by
  simp [TaylorSeries.coefficientValue, TaylorSeries.coeffAt_append,
    List.map_append, List.sum_append]

/- Source: 04-calculus.tex:245–277,315–346.
Unfold expTrunc as one appended to expSubOne. Distribute coeffAt and its
value sum over append; both unit contributions are identical. Apply the
already bounded expSubOne stability result to the remaining contributions.
-/
/-- expTrunc.
Source: 04-calculus.tex:245–277,315–346. -/
theorem TaylorSeries.CoefficientsEqBelow.expTrunc
    (v : TermValuation m d) (M M1 M2 : ℝ) (x y : TaylorSeries m d)
    (hM1 : M ≤ M1) (hM2 : M ≤ M2)
    (hx : TaylorSeries.Positive x) (hy : TaylorSeries.Positive y)
    (hxy : TaylorSeries.CoefficientsEqBelow v M x y) :
    TaylorSeries.CoefficientsEqBelow v M
      (TaylorSeries.expTrunc M1 x) (TaylorSeries.expTrunc M2 y) := by
  intro c hc
  rw [TaylorSeries.expTrunc, TaylorSeries.expTrunc,
    TaylorSeries.coefficientValue_append, TaylorSeries.coefficientValue_append]
  have hsub : TaylorSeries.coefficientValue v c (TaylorSeries.expSubOne M1 x) =
      TaylorSeries.coefficientValue v c (TaylorSeries.expSubOne M2 y) :=
    TaylorSeries.CoefficientsEqBelow.expSubOne v M M1 M2 x y hM1 hM2 hx hy hxy c hc
  rw [hsub]

end Hilbert16.ExponentialMonomial
