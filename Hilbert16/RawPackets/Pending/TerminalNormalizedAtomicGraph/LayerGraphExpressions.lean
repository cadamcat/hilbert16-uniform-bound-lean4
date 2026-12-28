import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerOrdinaryComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripExpressions
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Full layer transfer expressions on the explicit same-source graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

abbrev LayerRectifiedArity (S : LayerSpec) :=
  1 + (S.left.count + (S.right.count + (1 + (S.ordinaryDimension + 1))))

variable {a : ℕ} {K : ScalarKernel a} {S : LayerSpec} (C : LayerCertificate K S)
  {η : Space S.ordinaryDimension} {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
  {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} {R : LayerRectifiedFieldRoom S η W V}
  (Q : LayerRectifiedSource R)

def layerRectifiedGraphCall : PrimitiveCall (a + LayerRectifiedArity S) where
  argumentCount := LayerRectifiedArity S
  primitive := Q.primitive
  slot := Fin.natAddEmb a

def layerRectifiedGraphCalls : Fin 1 → PrimitiveCall (a + LayerRectifiedArity S) :=
  fun _ => layerRectifiedGraphCall (a := a) Q

theorem layerRectifiedGraphCall_arguments (x : Space a) (y : Space (LayerRectifiedArity S)) :
    (layerRectifiedGraphCall (a := a) Q).arguments (Fin.append x y) = y := by
  ext j
  exact Fin.append_right x y j

def layerGraphMiddleArguments (A : ℝ) :
    Fin (S.ordinaryDimension + 2) → TerminalExpression (layerRectifiedGraphCalls (a := a) Q) :=
  Fin.cons (.primitive 0 []) (fun j => liftCallFreeTerminal (layerRectifiedGraphCalls (a := a) Q)
    (Fin.castAddEmb (LayerRectifiedArity S)) (layerRectifiedParameterExpressions C A j))

def layerGraphMiddleExpression (A : ℝ) (B : BoundedAnalyticOperation (S.ordinaryDimension + 2)) :
    TerminalExpression (layerRectifiedGraphCalls (a := a) Q) :=
  .analytic _ B (layerGraphMiddleArguments C Q A)

def layerGraphTransferExpression (A : ℝ)
    (op : Bool → BoundedAnalyticOperation
      (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))
    (B : BoundedAnalyticOperation (S.ordinaryDimension + 2)) :
    TerminalExpression (layerRectifiedGraphCalls (a := a) Q) :=
  .analytic _ (op false) (layerStripExpressions C (layerRectifiedGraphCalls (a := a) Q)
    (Fin.castAddEmb (LayerRectifiedArity S)) A false (layerGraphMiddleExpression C Q A B))

theorem layerGraphMiddleArguments_eval (v A : ℝ)
    (L : BoundedAnalyticOperation (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))
    (x : Space a) :
    (fun j => (layerGraphMiddleArguments C Q A j).eval
      (terminalGraphLift (layerRectifiedSourceExpressions C v A L) x)) =
      Fin.cons (Q.room.kernel.transfer (layerRectifiedCompositeArguments C R v A L x))
        (layerRectifiedParameter (C.layout x).2.2.2.2 (A / (C.layout x).1)) := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · change Q.room.kernel.transfer ((layerRectifiedGraphCall (a := a) Q).arguments
      (Fin.append x (terminalExplicitBranch (layerRectifiedSourceExpressions C v A L) x))) = _
    rw [layerRectifiedGraphCall_arguments, layerRectifiedSourceExpressions_eval C R, Fin.cons_zero]
  · change (liftCallFreeTerminal (layerRectifiedGraphCalls (a := a) Q)
      (Fin.castAddEmb (LayerRectifiedArity S)) (layerRectifiedParameterExpressions C A j)).eval
        (Fin.append x (terminalExplicitBranch (layerRectifiedSourceExpressions C v A L) x)) = _
    rw [liftCallFreeTerminal_eval]
    simpa only [Fin.coe_castAddEmb, Fin.append_left, Fin.cons_succ] using
      congrFun (layerRectifiedParameterExpressions_eval C A x) j

theorem layerGraphMiddleExpression_eval (v A : ℝ)
    (L : BoundedAnalyticOperation (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))
    (B : BoundedAnalyticOperation (S.ordinaryDimension + 2)) (x : Space a) :
    (layerGraphMiddleExpression C Q A B).eval
      (terminalGraphLift (layerRectifiedSourceExpressions C v A L) x) =
        layerRectifiedOrdinaryMiddle C R Q v A L B x := by
  change B.value _ = B.value _
  rw [layerGraphMiddleArguments_eval]

/-- The full expression uses one actual normalized source call and the
three previously constructed bounded ordinary operations. Its identity
is on the old independent arguments before any differentiation.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem layerGraphTransferExpression_eval (v A : ℝ)
    (op : Bool → BoundedAnalyticOperation
      (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))
    (B : BoundedAnalyticOperation (S.ordinaryDimension + 2)) (x : Space a) :
    (layerGraphTransferExpression C Q A op B).eval
      (terminalGraphLift (layerRectifiedSourceExpressions C v A (op true)) x) =
        layerRectifiedOrdinaryTransfer C R Q v A op B x := by
  change (op false).value _ = _
  rw [layerStripExpressions_eval, layerGraphMiddleExpression_eval]
  have hold : (fun j : Fin a => terminalGraphLift (layerRectifiedSourceExpressions C v A (op true)) x
      ((Fin.castAddEmb (LayerRectifiedArity S)) j)) = x := by
    ext j
    exact Fin.append_left _ _ j
  rw [hold]
  rfl

end Hilbert16.RawPackets
