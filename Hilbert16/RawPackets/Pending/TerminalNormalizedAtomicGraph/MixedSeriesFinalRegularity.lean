import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesSourceRegularity
/-! # Regularity of the last ordinary operation on copied endpoint coordinates -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

/-- The copied independent endpoint, source output and full endpoint
admission supply the final ordinary-operation guard together.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixedSeriesFinalExpression_regular_of_domain
    {a b calls : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) (Q : MixedIntegerSource R N)
    (P : Fin calls → PrimitiveCall b) (ι : Fin a ↪ Fin b) (A : ℝ)
    (op : Bool → BoundedAnalyticOperation a) (middle : TerminalExpression P)
    (z : Space b) (y : Space a) (hy : (fun j => z (ι j)) = y)
    (had : y ∈ mixedIntegerSeriesDomain C R N Q A op)
    (hs : |(A/N.clock (C.layout y).1)*(C.layout y).2.1| < 1)
    (hmiddle : middle.RegularAt z)
    (hargs : (fun j => (mixedSeriesStripExpressions C N P ι A false middle j).eval z) =
      mixedIntegerSeriesRight C R N Q A (op true) y) :
    (TerminalExpression.analytic a (op false)
      (mixedSeriesStripExpressions C N P ι A false middle)).RegularAt z := by
  have hq : N.clock (C.layout (fun j => z (ι j))).1 ≠ 0 := by
    rw [hy]; exact had.1.1.1.1.ne'
  have hsmall : |(A/N.clock (C.layout (fun j => z (ι j))).1)*
      (C.layout (fun j => z (ι j))).2.1| < 1 := by rw [hy]; exact hs
  refine ⟨mixedSeriesStripExpressions_regular C N P ι A false middle z hq hsmall hmiddle,?_⟩
  rw [hargs]
  exact had.2

end Hilbert16.RawPackets
