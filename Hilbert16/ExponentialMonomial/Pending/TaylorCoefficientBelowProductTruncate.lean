import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowProduct
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

/- Source: 04-calculus.tex:245–277,315–346.
Use CoefficientsEqBelow.mul at c<M. The two outer truncate operations do
not change coeffAt c because c<M<=M1,M2, by coeffAt_truncate. Unfold only
coefficientValue and mulTrunc at this last step.
-/
/-- mulTrunc.
Source: 04-calculus.tex:245–277,315–346. -/
theorem TaylorSeries.CoefficientsEqBelow.mulTrunc
    (v : TermValuation m d) (M M1 M2 Lx Ly : ℝ)
    (x x' y y' : TaylorSeries m d) (hM1 : M ≤ M1) (hM2 : M ≤ M2)
    (hx : TaylorSeries.LowerBound Lx x) (hx' : TaylorSeries.LowerBound Lx x')
    (hy : TaylorSeries.LowerBound Ly y) (hy' : TaylorSeries.LowerBound Ly y')
    (hxx : TaylorSeries.CoefficientsEqBelow v (M - Ly) x x')
    (hyy : TaylorSeries.CoefficientsEqBelow v (M - Lx) y y') :
    TaylorSeries.CoefficientsEqBelow v M
      (TaylorSeries.mulTrunc M1 x y) (TaylorSeries.mulTrunc M2 x' y') := by
  have hmul : TaylorSeries.CoefficientsEqBelow v M
      (TaylorSeries.mul x y) (TaylorSeries.mul x' y') :=
    TaylorSeries.CoefficientsEqBelow.mul v M Lx Ly x x' y y'
      hx hx' hy hy' hxx hyy
  intro c hc
  have hc1 : c < M1 := lt_of_lt_of_le hc hM1
  have hc2 : c < M2 := lt_of_lt_of_le hc hM2
  change TaylorSeries.coefficientValue v c
      (TaylorSeries.truncate M1 (TaylorSeries.mul x y)) =
    TaylorSeries.coefficientValue v c
      (TaylorSeries.truncate M2 (TaylorSeries.mul x' y'))
  unfold TaylorSeries.coefficientValue
  rw [TaylorSeries.coeffAt_truncate hc1, TaylorSeries.coeffAt_truncate hc2]
  exact hmul c hc

end Hilbert16.ExponentialMonomial
