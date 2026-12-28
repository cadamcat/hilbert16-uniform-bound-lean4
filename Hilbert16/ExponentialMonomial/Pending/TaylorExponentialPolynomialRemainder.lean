import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientTruncateValue
import Hilbert16.ExponentialMonomial.Pending.TaylorExponentialPolynomialCoefficients
import Hilbert16.ExponentialMonomial.Pending.TaylorExponentialPolynomialValue
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueTruncate
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorPolynomialSeries
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.ExponentialTranslation
/-! # The exact discarded polynomial after a larger Taylor order -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.PacketCalculus

/-- Split the COMPLETE exponentialPolynomial at M by value_truncate_add.
Use exponentialPolynomial_value for its full value and the two coefficient
lemmas for its retained value. Both sides use the SAME v and Z. The extra
truncate on expTrunc also keeps the identity valid for M ≤ 0.
Source: 04-calculus.tex:299–313,325–346. -/
theorem TaylorSeries.exponentialPolynomial_remainder {m d : ℕ}
    (v : TermValuation m d) (Z : ℂ) (M : ℝ) (x : TaylorSeries m d)
    (hx : TaylorSeries.Positive x) (N : ℕ)
    (hN : TaylorSeries.taylorDegree M x + 1 ≤ N) :
    exponentialTaylor N (TaylorSeries.value v Z x) -
        TaylorSeries.value v Z (TaylorSeries.truncate M (TaylorSeries.expTrunc M x)) =
      TaylorSeries.value v Z ((TaylorSeries.exponentialPolynomial N x).filter
        fun p => decide (M ≤ p.1)) := by
  have hcoeff : TaylorSeries.CoefficientsEqBelow v M
      (TaylorSeries.expTrunc M x) (TaylorSeries.exponentialPolynomial N x) :=
    TaylorSeries.exponentialPolynomial_coefficients v M x hx N hN
  have hretain := TaylorSeries.CoefficientsEqBelow.truncate_value v Z M
    (TaylorSeries.expTrunc M x) (TaylorSeries.exponentialPolynomial N x) hcoeff
  have hsplit := TaylorSeries.value_truncate_add v Z M
    (TaylorSeries.exponentialPolynomial N x)
  have hfilter :
      (TaylorSeries.exponentialPolynomial N x).filter (fun p => decide ¬ p.1 < M) =
        (TaylorSeries.exponentialPolynomial N x).filter (fun p => decide (M ≤ p.1)) := by
    apply List.filter_congr
    intro p _
    simp [not_lt]
  rw [hfilter, TaylorSeries.exponentialPolynomial_value, ← hretain] at hsplit
  rw [← hsplit]
  ring

end Hilbert16.ExponentialMonomial
