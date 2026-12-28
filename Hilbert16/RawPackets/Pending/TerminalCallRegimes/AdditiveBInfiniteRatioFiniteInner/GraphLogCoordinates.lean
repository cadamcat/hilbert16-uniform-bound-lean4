import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogClockValues
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.TwoCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
/-! # The original seven logarithmic coordinates survive both argument blocks -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.PowerAnnuli

def twoCallOldSlot (a : ℕ) (S : AdditiveBSpec) :
    Fin (a + 7) ↪ Fin (a + ((7 + bDim S) + segmentCount S)) :=
  (terminalExtensionOldEmbedding a 7 (bDim S)).trans
    (terminalExtensionOldEmbedding a (7 + bDim S) (segmentCount S))

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (k : ℕ) (T : ℝ) (hT : 0 < T) (leftOp : BoundedAnalyticOperation (segmentCount S))
  (pc : AdmittedPrimitive (bDim S))

theorem rightArgumentGraph_log_coordinates (reference : ℝ) (x : Space a) :
    (fun i => Fin.append x ((rightArgumentGraph C k T hT leftOp pc reference).branch x)
      (twoCallOldSlot a S i)) = cutLogLift C k T x := by
  change (fun i => (fun j => Fin.append x ((rightArgumentGraph C k T hT leftOp pc reference).branch x)
    (terminalExtensionOldEmbedding a (7 + bDim S) (segmentCount S) j))
      (terminalExtensionOldEmbedding a 7 (bDim S) i)) = _
  rw [terminalExtensionOldEmbedding_projection, rightArgumentGraph_old,
    terminalExtensionOldEmbedding_projection, centralArgumentGraph_old]

theorem twoCallGraph_log_coordinates (pr : AdmittedPrimitive (segmentCount S)) (reference : ℝ)
    (rightOp : BoundedAnalyticOperation (segmentCount S)) (x : Space a) :
    (fun i => Fin.append x ((twoCallGraph C k T hT leftOp pc pr reference rightOp).branch x)
      (twoCallOldSlot a S i)) = cutLogLift C k T x :=
  rightArgumentGraph_log_coordinates C k T hT leftOp pc reference x

end Hilbert16.RawPackets.AdditiveBActionNormalization
