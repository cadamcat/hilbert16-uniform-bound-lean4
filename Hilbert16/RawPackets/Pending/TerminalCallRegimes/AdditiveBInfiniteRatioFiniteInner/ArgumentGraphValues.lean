import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ArgumentBlockCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ClockAnalytic
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LeftOperationExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogClockValues
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionEvaluation
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.TwoCallGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
/-! # Actual original tuples on both successive argument blocks -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  {k : ℕ} {T : ℝ} (hT : 0 < T) (leftOp : BoundedAnalyticOperation (segmentCount S))
  (pc : AdmittedPrimitive (bDim S))

theorem centralArgumentGraph_actual_arguments
    (hid : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball leftOp.center leftOp.radius →
      leftOp.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    {x : Space a} (hx : x ∈ (centralArgumentGraph C k T hT leftOp).base) :
    (argumentBlockCall a 7 pc).arguments
      (Fin.append x ((centralArgumentGraph C k T hT leftOp).branch x)) =
        reanchoredPoint (S := S) C x T (additiveBActionLength C x / k - T) := by
  rw [centralArgumentGraph_call]
  have hb := (centralArgumentGraph_base C k T hT leftOp x).mp hx
  exact centralAfterLeftArguments_value C Fin.elim0 (Function.Embedding.refl _)
    hT leftOp hid hb.1 (cutLogLift C k T x) rfl hb.2.2

theorem rightGraphArguments_value (reference : ℝ)
    (hid : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball leftOp.center leftOp.radius →
      leftOp.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    {x : Space a} (hx : x ∈ (centralArgumentGraph C k T hT leftOp).base)
    (hpc : pc.kernel.transfer (reanchoredPoint (S := S) C x T (additiveBActionLength C x / k - T)) =
      additiveBActionState C x (additiveBActionLength C x / k)) :
    (fun j => (rightGraphArguments C k T pc reference j).eval
      (Fin.append x ((centralArgumentGraph C k T hT leftOp).branch x))) =
        segmentPoint C x reference (additiveBActionLength C x / k)
          (additiveBActionLength C x - T - additiveBActionLength C x / k) := by
  let z := Fin.append x ((centralArgumentGraph C k T hT leftOp).branch x)
  have hc := (centralArgumentGraph_base C k T hT leftOp x).mp hx
  have hz : (fun i => z (terminalExtensionOldEmbedding a 7 (bDim S) i)) = cutLogLift C k T x := by
    rw [terminalExtensionOldEmbedding_projection]
    exact centralArgumentGraph_old C k T hT leftOp x
  have hv : (TerminalExpression.primitive (P := fun _ : Fin 1 => argumentBlockCall a 7 pc) 0 []).eval z =
      additiveBActionState C x (subdivisionAction k T (additiveBActionLength C x) (2 : Fin 4).castSucc) := by
    change pc.kernel.transfer ((argumentBlockCall a 7 pc).arguments z) = _
    rw [centralArgumentGraph_actual_arguments C hT leftOp pc hid hx, hpc]
    rfl
  exact subdivisionArgumentExpressions_value C _ _ hT hc.1 reference 2 _ z hz hv

theorem rightArgumentGraph_actual_arguments (reference : ℝ) (pr : AdmittedPrimitive (segmentCount S))
    (hid : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball leftOp.center leftOp.radius →
      leftOp.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    {x : Space a} (hx : x ∈ (centralArgumentGraph C k T hT leftOp).base)
    (hpc : pc.kernel.transfer (reanchoredPoint (S := S) C x T (additiveBActionLength C x / k - T)) =
      additiveBActionState C x (additiveBActionLength C x / k)) :
    (argumentBlockCall a (7 + bDim S) pr).arguments
      (Fin.append x ((rightArgumentGraph C k T hT leftOp pc reference).branch x)) =
        segmentPoint C x reference (additiveBActionLength C x / k)
          (additiveBActionLength C x - T - additiveBActionLength C x / k) := by
  rw [rightArgumentGraph_call]
  exact rightGraphArguments_value C hT leftOp pc reference hid hx hpc

theorem twoCallFamily_central_arguments (pr : AdmittedPrimitive (segmentCount S)) (reference : ℝ)
    (hid : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball leftOp.center leftOp.radius →
      leftOp.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    {x : Space a} (hx : x ∈ (centralArgumentGraph C k T hT leftOp).base) :
    (twoCallFamily (a := a) (S := S) pc pr 0).arguments
      (Fin.append x ((rightArgumentGraph C k T hT leftOp pc reference).branch x)) =
        reanchoredPoint (S := S) C x T (additiveBActionLength C x / k - T) := by
  change (terminalExtendCall (segmentCount S) (argumentBlockCall a 7 pc)).arguments _ = _
  rw [terminalExtendCall_arguments, rightArgumentGraph_old]
  exact centralArgumentGraph_actual_arguments C hT leftOp pc hid hx

theorem lastStripArguments_value (pr : AdmittedPrimitive (segmentCount S)) (reference : ℝ)
    {x : Space a} (hx : x ∈ cutDomain C k T)
    (hpr : pr.kernel.transfer ((argumentBlockCall a (7 + bDim S) pr).arguments
      (Fin.append x ((rightArgumentGraph C k T hT leftOp pc reference).branch x))) =
        additiveBActionState C x (additiveBActionLength C x - T) - reference) :
    (fun j => (lastStripArguments C k T pc pr reference j).eval
      (Fin.append x ((rightArgumentGraph C k T hT leftOp pc reference).branch x))) =
        segmentPoint C x 0 (additiveBActionLength C x - T) T := by
  let z := Fin.append x ((rightArgumentGraph C k T hT leftOp pc reference).branch x)
  let slot := (terminalExtensionOldEmbedding a 7 (bDim S)).trans
    (terminalExtensionOldEmbedding a (7 + bDim S) (segmentCount S))
  have hz : (fun i => z (slot i)) = cutLogLift C k T x := by
    change (fun i => (fun j => z (terminalExtensionOldEmbedding a (7 + bDim S) (segmentCount S) j))
      (terminalExtensionOldEmbedding a 7 (bDim S) i)) = _
    rw [terminalExtensionOldEmbedding_projection, rightArgumentGraph_old,
      terminalExtensionOldEmbedding_projection, centralArgumentGraph_old]
  have hv : (TerminalExpression.add (.primitive (P := twoCallFamily (a := a) (S := S) pc pr) 1 [])
      (.constant reference)).eval z =
        additiveBActionState C x (subdivisionAction k T (additiveBActionLength C x) (3 : Fin 4).castSucc) := by
    change pr.kernel.transfer ((argumentBlockCall a (7 + bDim S) pr).arguments z) + reference = _
    rw [hpr]
    exact sub_add_cancel _ _
  have he := subdivisionArgumentExpressions_value C (twoCallFamily (a := a) (S := S) pc pr)
    slot hT hx 0 3 _ z hz hv
  have hlen : subdivisionLength k T (additiveBActionLength C x) 3 = T := by
    change additiveBActionLength C x - (additiveBActionLength C x - T) = T
    ring
  rw [hlen] at he
  exact he

end Hilbert16.RawPackets.AdditiveBActionNormalization
