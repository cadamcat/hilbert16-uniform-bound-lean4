import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
/-! # The actual unbalanced mixed auxiliary ratio as a regular graph -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

def mixedAuxiliaryNumerator (swapped : Bool) : CallFreeTerminalExpression a :=
  if swapped then mixedLengthExpression C else mixedSecondClockExpression C

def mixedAuxiliaryDenominator (swapped : Bool) : CallFreeTerminalExpression a :=
  if swapped then mixedSecondClockExpression C else mixedLengthExpression C

def mixedAuxiliaryExpression (swapped : Bool) : CallFreeTerminalExpression a :=
  .mul (mixedAuxiliaryNumerator C swapped) (.inv (mixedAuxiliaryDenominator C swapped))

theorem mixedAuxiliaryExpression_eval (swapped : Bool) (x : Space a) :
    (mixedAuxiliaryExpression C swapped).eval x =
      if swapped then (C.layout x).1 / (C.layout x).2.1
      else (C.layout x).2.1 / (C.layout x).1 := by
  cases swapped <;> simp [mixedAuxiliaryExpression,mixedAuxiliaryNumerator,mixedAuxiliaryDenominator,
    TerminalExpression.eval,mixedLengthExpression_eval,mixedSecondClockExpression_eval,div_eq_mul_inv]

theorem mixedAuxiliaryDenominator_positive (swapped : Bool) {x : Space a} (hx : x ∈ K.domain) :
    0 < (mixedAuxiliaryDenominator C swapped).eval x := by
  have hh := (C.admitted x).mp hx
  cases swapped
  · simpa [mixedAuxiliaryDenominator,mixedLengthExpression_eval] using hh.1
  · simpa [mixedAuxiliaryDenominator,mixedSecondClockExpression_eval] using hh.2.1

theorem mixedAuxiliaryExpression_regular (swapped : Bool) {x : Space a} (hx : x ∈ K.domain) :
    (mixedAuxiliaryExpression C swapped).RegularAt x := by
  have hn : (mixedAuxiliaryNumerator C swapped).RegularAt x := by
    cases swapped <;> exact terminalLinearExpression_regular _ _
  have hd : (mixedAuxiliaryDenominator C swapped).RegularAt x := by
    cases swapped <;> exact terminalLinearExpression_regular _ _
  exact ⟨hn,hd,(mixedAuxiliaryDenominator_positive C swapped hx).ne'⟩

/-- This graph retains the whole original open independent domain. The
choice of orientation concerns the reference sequence only and does not
impose a ratio tie while differentiating an old kernel.
Source: 08-mixed.tex:41–65; 10-terminal.tex:890–945;
11-counting.tex:742–778. -/
def mixedAuxiliaryGraph (swapped : Bool) : RegularGraph a 1 :=
  terminalExplicitGraph K.domain K.domain_open (fun _ => mixedAuxiliaryExpression C swapped)
    (fun _ hx _ => mixedAuxiliaryExpression_regular C swapped hx)

theorem mixedAuxiliaryGraph_max_min (swapped : Bool) (x : Space a)
    (ordered : if swapped then (C.layout x).2.1 < (C.layout x).1
      else (C.layout x).1 < (C.layout x).2.1) :
    (mixedAuxiliaryGraph C swapped).branch x 0 =
      max (C.layout x).1 (C.layout x).2.1 / min (C.layout x).1 (C.layout x).2.1 := by
  change (mixedAuxiliaryExpression C swapped).eval x = _
  rw [mixedAuxiliaryExpression_eval]
  cases swapped with
  | false =>
      change (C.layout x).1 < (C.layout x).2.1 at ordered
      rw [max_eq_right ordered.le,min_eq_left ordered.le]
      rfl
  | true =>
      change (C.layout x).2.1 < (C.layout x).1 at ordered
      rw [max_eq_left ordered.le,min_eq_right ordered.le]
      rfl

end Hilbert16.RawPackets
