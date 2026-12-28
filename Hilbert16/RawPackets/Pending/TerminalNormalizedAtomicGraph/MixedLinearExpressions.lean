import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Finite expressions for the six independent mixed coordinate blocks -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

def mixedLengthLinear : Space a →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp C.layout.toContinuousLinearMap
def mixedSecondClockLinear : Space a →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp C.layout.toContinuousLinearMap)
def mixedLayoutExpression (j : Fin (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) :
    CallFreeTerminalExpression a :=
  terminalLinearExpression ((ContinuousLinearMap.proj j).comp
    ((mixedEquiv S.left.count S.right.count S.ordinaryDimension).symm.toContinuousLinearMap.comp
      C.layout.toContinuousLinearMap))
def mixedLengthExpression : CallFreeTerminalExpression a := terminalLinearExpression (mixedLengthLinear C)
def mixedSecondClockExpression : CallFreeTerminalExpression a := terminalLinearExpression (mixedSecondClockLinear C)
def mixedLeftExpression (j : Fin S.left.count) : CallFreeTerminalExpression a :=
  mixedLayoutExpression C (Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd _ j)))
def mixedRightExpression (j : Fin S.right.count) : CallFreeTerminalExpression a :=
  mixedLayoutExpression C (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd S.left.count (Fin.castAdd _ j))))
def mixedInputExpression : CallFreeTerminalExpression a :=
  mixedLayoutExpression C (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd S.left.count
    (Fin.natAdd S.right.count (Fin.castAdd _ (0 : Fin 1))))))
def mixedParameterExpression (j : Fin S.ordinaryDimension) : CallFreeTerminalExpression a :=
  mixedLayoutExpression C (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd S.left.count
    (Fin.natAdd S.right.count (Fin.natAdd 1 j)))))

theorem mixedLengthExpression_eval (x : Space a) :
    (mixedLengthExpression C).eval x = (C.layout x).1 := terminalLinearExpression_eval _ _
theorem mixedSecondClockExpression_eval (x : Space a) :
    (mixedSecondClockExpression C).eval x = (C.layout x).2.1 := terminalLinearExpression_eval _ _
theorem mixedLeftExpression_eval (j : Fin S.left.count) (x : Space a) :
    (mixedLeftExpression C j).eval x = (C.layout x).2.2.1 j := by
  unfold mixedLeftExpression mixedLayoutExpression
  rw [terminalLinearExpression_eval]
  simp [mixedEquiv,mixedEquivLin]
theorem mixedRightExpression_eval (j : Fin S.right.count) (x : Space a) :
    (mixedRightExpression C j).eval x = (C.layout x).2.2.2.1 j := by
  unfold mixedRightExpression mixedLayoutExpression
  rw [terminalLinearExpression_eval]
  simp [mixedEquiv,mixedEquivLin]
theorem mixedInputExpression_eval (x : Space a) :
    (mixedInputExpression C).eval x = (C.layout x).2.2.2.2.1 := by
  unfold mixedInputExpression mixedLayoutExpression
  rw [terminalLinearExpression_eval]
  simp [mixedEquiv,mixedEquivLin]
theorem mixedParameterExpression_eval (j : Fin S.ordinaryDimension) (x : Space a) :
    (mixedParameterExpression C j).eval x = (C.layout x).2.2.2.2.2 j := by
  unfold mixedParameterExpression mixedLayoutExpression
  rw [terminalLinearExpression_eval]
  simp [mixedEquiv,mixedEquivLin]

def mixedExpressionPack {D calls e h p : ℕ} {P : Fin calls → PrimitiveCall D}
    (L W : TerminalExpression P) (E : Fin e → TerminalExpression P)
    (H : Fin h → TerminalExpression P) (z : TerminalExpression P)
    (η : Fin p → TerminalExpression P) : Fin (1+(1+(e+(h+(1+p))))) → TerminalExpression P :=
  Fin.append (fun _ : Fin 1 => L) (layerExpressionPack W E H z η)

theorem mixedExpressionPack_eval {D calls e h p : ℕ} {P : Fin calls → PrimitiveCall D}
    (L W : TerminalExpression P) (E : Fin e → TerminalExpression P)
    (H : Fin h → TerminalExpression P) (z : TerminalExpression P)
    (η : Fin p → TerminalExpression P) (x : Space D) :
    (fun j => (mixedExpressionPack L W E H z η j).eval x) =
      (mixedEquiv e h p).symm (L.eval x,W.eval x,(fun j => (E j).eval x),
        (fun j => (H j).eval x),z.eval x,(fun j => (η j).eval x)) := by
  ext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp [mixedExpressionPack,mixedEquiv,mixedEquivLin]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [mixedExpressionPack,layerExpressionPack,mixedEquiv,mixedEquivLin]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp [mixedExpressionPack,layerExpressionPack,mixedEquiv,mixedEquivLin]
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simp [mixedExpressionPack,layerExpressionPack,mixedEquiv,mixedEquivLin]
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
            simp [mixedExpressionPack,layerExpressionPack,mixedEquiv,mixedEquivLin]

theorem mixedExpressionPack_regular {D calls e h p : ℕ} {P : Fin calls → PrimitiveCall D}
    (L W : TerminalExpression P) (E : Fin e → TerminalExpression P)
    (H : Fin h → TerminalExpression P) (z : TerminalExpression P)
    (η : Fin p → TerminalExpression P) (x : Space D)
    (hL : L.RegularAt x) (hW : W.RegularAt x) (hE : ∀ j, (E j).RegularAt x)
    (hH : ∀ j, (H j).RegularAt x) (hz : z.RegularAt x) (hη : ∀ j, (η j).RegularAt x) :
    ∀ j, (mixedExpressionPack L W E H z η j).RegularAt x := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa only [mixedExpressionPack,Fin.append_left] using hL
  · simpa only [mixedExpressionPack,Fin.append_right] using
      layerExpressionPack_regular W E H z η x hW hE hH hz hη j

end Hilbert16.RawPackets
