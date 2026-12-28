import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ArgumentBlockCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CallIndexLift
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.GuardedGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
/-! # The successive right argument graph with the actual central call -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (k : ℕ) (T : ℝ) (hT : 0 < T) (leftOp : BoundedAnalyticOperation (segmentCount S))
  (pc : AdmittedPrimitive (bDim S))

def centralAdmittedGraph : RegularGraph a (7 + bDim S) :=
  guardedGraph (centralArgumentGraph C k T hT leftOp)
    {z | (argumentBlockCall a 7 pc).arguments z ∈ pc.kernel.domain}
    (terminalExpression_regular_open
      (.primitive (P := fun _ : Fin 1 => argumentBlockCall a 7 pc) 0 []))

def centralAdmittedEquations : Fin (7 + bDim S) →
    TerminalExpression (fun _ : Fin 1 => argumentBlockCall a 7 pc) :=
  fun j => liftCallFreeTerminal _ (Function.Embedding.refl _) (centralGraphEquations C k T leftOp j)

theorem centralAdmittedEquations_finite (z : Space (a + (7 + bDim S)))
    (hz : z ∈ (centralAdmittedGraph C k T hT leftOp pc).ambient) :
    ∀ j, (centralAdmittedEquations C k T leftOp pc j).RegularAt z ∧
      (centralAdmittedEquations C k T leftOp pc j).eval z =
        (centralAdmittedGraph C k T hT leftOp pc).equation z j := by
  intro j
  have h := centralArgumentGraph_finite C k T hT leftOp z hz.1 j
  exact ⟨(liftCallFreeTerminal_regular _ _ _ _).mpr h.1,
    (liftCallFreeTerminal_eval _ _ _ _).trans h.2⟩

def rightGraphArguments (reference : ℝ) : Fin (segmentCount S) →
    TerminalExpression (fun _ : Fin 1 => argumentBlockCall a 7 pc) :=
  subdivisionArgumentExpressions C _ (terminalExtensionOldEmbedding a 7 (bDim S)) k T reference 2
    (.primitive 0 [])

theorem rightGraphArguments_regular (reference : ℝ) (z : Space (a + (7 + bDim S)))
    (hz : z ∈ (centralAdmittedGraph C k T hT leftOp pc).ambient) :
    ∀ j, (rightGraphArguments C k T pc reference j).RegularAt z :=
  subdivisionArgumentExpressions_regular C _ _ k T reference 2 _ z hz.2

def rightArgumentGraph (reference : ℝ) : RegularGraph a ((7 + bDim S) + segmentCount S) :=
  terminalExpressionGraphExtension (centralAdmittedGraph C k T hT leftOp pc)
    (rightGraphArguments C k T pc reference) (rightGraphArguments_regular C k T hT leftOp pc reference)

def rightGraphEquations (reference : ℝ) : Fin ((7 + bDim S) + segmentCount S) →
    TerminalExpression (fun _ : Fin 1 => terminalExtendCall (segmentCount S) (argumentBlockCall a 7 pc)) :=
  terminalStateEquationExpressions (centralAdmittedEquations C k T leftOp pc)
    (rightGraphArguments C k T pc reference)

theorem rightArgumentGraph_finite (reference : ℝ)
    (z : Space (a + ((7 + bDim S) + segmentCount S)))
    (hz : z ∈ (rightArgumentGraph C k T hT leftOp pc reference).ambient) :
    ∀ j, (rightGraphEquations C k T leftOp pc reference j).RegularAt z ∧
      (rightGraphEquations C k T leftOp pc reference j).eval z =
        (rightArgumentGraph C k T hT leftOp pc reference).equation z j :=
  terminalStateEquationExpressions_finite (centralAdmittedGraph C k T hT leftOp pc)
    (centralAdmittedEquations C k T leftOp pc) (centralAdmittedEquations_finite C k T hT leftOp pc)
    (rightGraphArguments C k T pc reference) (rightGraphArguments_regular C k T hT leftOp pc reference) z hz

theorem rightArgumentGraph_branch (reference : ℝ) (x : Space a) :
    (rightArgumentGraph C k T hT leftOp pc reference).branch x =
      Fin.append ((centralArgumentGraph C k T hT leftOp).branch x)
        (fun j => (rightGraphArguments C k T pc reference j).eval
          (Fin.append x ((centralArgumentGraph C k T hT leftOp).branch x))) := rfl

theorem rightArgumentGraph_old (reference : ℝ) (x : Space a) :
    terminalExtensionOldProjection a (7 + bDim S) (segmentCount S)
      (Fin.append x ((rightArgumentGraph C k T hT leftOp pc reference).branch x)) =
        Fin.append x ((centralArgumentGraph C k T hT leftOp).branch x) := by
  rw [rightArgumentGraph_branch, extensionOldProjection_append]

theorem rightArgumentGraph_call (reference : ℝ) (pr : AdmittedPrimitive (segmentCount S)) (x : Space a) :
    (argumentBlockCall a (7 + bDim S) pr).arguments
      (Fin.append x ((rightArgumentGraph C k T hT leftOp pc reference).branch x)) =
        fun j => (rightGraphArguments C k T pc reference j).eval
          (Fin.append x ((centralArgumentGraph C k T hT leftOp).branch x)) := by
  rw [rightArgumentGraph_branch, argumentBlockCall_append]

end Hilbert16.RawPackets.AdditiveBActionNormalization
