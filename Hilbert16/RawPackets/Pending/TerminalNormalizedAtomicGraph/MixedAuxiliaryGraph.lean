import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # The actual unbalanced mixed auxiliary ratio as a regular graph -/

set_option autoImplicit false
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

def mixedAuxiliaryGraphEquation (swapped : Bool) : CallFreeTerminalExpression (a + 1) :=
  terminalExplicitGraphExpression (Fin.elim0 : Fin 0 → PrimitiveCall (a+1))
    (fun _ : Fin 1 => mixedAuxiliaryExpression C swapped) 0

theorem mixedAuxiliaryGraph_finite (swapped : Bool) {z : Space (a+1)}
    (hz : z ∈ (mixedAuxiliaryGraph C swapped).ambient) :
    (mixedAuxiliaryGraphEquation C swapped).RegularAt z ∧
      (mixedAuxiliaryGraphEquation C swapped).eval z = (mixedAuxiliaryGraph C swapped).equation z 0 := by
  refine ⟨terminalExplicitGraphExpression_regular _ _ z 0
    (mixedAuxiliaryExpression_regular C swapped hz), ?_⟩
  rw [mixedAuxiliaryGraphEquation,terminalExplicitGraphExpression_eval]
  rfl

def mixedAuxiliaryClearedEquation (swapped : Bool) : CallFreeTerminalExpression (a+1) :=
  .add (.mul (liftCallFreeTerminal _ (Fin.castAddEmb 1) (mixedAuxiliaryDenominator C swapped))
      (.coordinate ((0 : Fin 1).natAdd a)))
    (.mul (.constant (-1))
      (liftCallFreeTerminal _ (Fin.castAddEmb 1) (mixedAuxiliaryNumerator C swapped)))

theorem mixedAuxiliaryClearedEquation_regular (swapped : Bool) (z : Space (a+1)) :
    (mixedAuxiliaryClearedEquation C swapped).RegularAt z := by
  refine ⟨⟨(liftCallFreeTerminal_regular _ _ _ _).mpr ?_,trivial⟩,
    trivial,(liftCallFreeTerminal_regular _ _ _ _).mpr ?_⟩ <;>
    cases swapped <;> exact terminalLinearExpression_regular _ _

theorem mixedAuxiliaryClearedEquation_eval (swapped : Bool) {z : Space (a+1)}
    (hz : z ∈ (mixedAuxiliaryGraph C swapped).ambient) :
    (mixedAuxiliaryClearedEquation C swapped).eval z =
      (mixedAuxiliaryDenominator C swapped).eval (firstBlockCLM a 1 z) *
        (mixedAuxiliaryGraph C swapped).equation z 0 := by
  have hd := (mixedAuxiliaryDenominator_positive C swapped hz).ne'
  change (liftCallFreeTerminal _ _ _).eval z * z ((0 : Fin 1).natAdd a) +
    -1 * (liftCallFreeTerminal _ _ _).eval z = _
  rw [liftCallFreeTerminal_eval,liftCallFreeTerminal_eval]
  change (mixedAuxiliaryDenominator C swapped).eval (firstBlockCLM a 1 z) * z ((0 : Fin 1).natAdd a) +
    -1 * (mixedAuxiliaryNumerator C swapped).eval (firstBlockCLM a 1 z) =
    (mixedAuxiliaryDenominator C swapped).eval (firstBlockCLM a 1 z) *
    (z ((0 : Fin 1).natAdd a) -
      (mixedAuxiliaryNumerator C swapped).eval (firstBlockCLM a 1 z) *
        ((mixedAuxiliaryDenominator C swapped).eval (firstBlockCLM a 1 z))⁻¹)
  field_simp [hd]
  <;> ring

/-- Clearing the quotient denominator preserves its equation throughout
the original admitted domain and retains the strictly positive divisor.
Source: 10-terminal.tex:916–945; 11-counting.tex:724–750. -/
theorem mixedAuxiliaryGraph_cleared_iff (swapped : Bool) {z : Space (a+1)}
    (hz : z ∈ (mixedAuxiliaryGraph C swapped).ambient) :
    0 < (mixedAuxiliaryDenominator C swapped).eval (firstBlockCLM a 1 z) ∧
      ((mixedAuxiliaryClearedEquation C swapped).eval z = 0 ↔
        (mixedAuxiliaryGraph C swapped).equation z 0 = 0) := by
  have hp := mixedAuxiliaryDenominator_positive C swapped hz
  exact ⟨hp, by rw [mixedAuxiliaryClearedEquation_eval C swapped hz,mul_eq_zero]; simp [hp.ne']⟩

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
