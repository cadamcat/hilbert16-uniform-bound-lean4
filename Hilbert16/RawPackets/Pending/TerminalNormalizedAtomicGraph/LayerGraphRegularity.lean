import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerEndpointOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerOrdinaryComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOperation
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Actual independent argument rooms of the full layer graph expression -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : LayerSpec} (C : LayerCertificate K S)
  {η : Space S.ordinaryDimension} {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
  {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} (R : LayerRectifiedFieldRoom S η W V)
  (Q : LayerRectifiedSource R) (v A : ℝ)
  (op : Bool → BoundedAnalyticOperation
    (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))
  (B : BoundedAnalyticOperation (S.ordinaryDimension + 2))

/-- The left ordinary room makes every source-graph coordinate regular.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem layerRectifiedSourceGraph_regular (x : Space a)
    (hx : x ∈ layerRectifiedOrdinaryDomain C R Q v A op B) :
    ∀ j, (layerRectifiedSourceExpressions C v A (op true) j).RegularAt x := by
  have hc := hx.1.1.1
  have hqp := C.threshold_positive.trans ((C.admitted x).mp hc.1.1).1
  apply layerRectifiedSourceExpressions_regular C v A (op true) x hqp.ne'
  rw [layerLeftOperationArguments_original C A x hc.1.1]
  exact hx.1.1.2

theorem layerRectifiedSourceGraph_admitted (x : Space a)
    (hx : x ∈ layerRectifiedOrdinaryDomain C R Q v A op B)
    (hargs : layerRectifiedCompositeArguments C R v A (op true) x = layerRectifiedArguments C R v A x) :
    ∀ j : Fin 1, (layerRectifiedGraphCalls (a := a) Q j).arguments
      (terminalGraphLift (layerRectifiedSourceExpressions C v A (op true)) x) ∈
        (layerRectifiedGraphCalls (a := a) Q j).primitive.kernel.domain := by
  intro j
  change (layerRectifiedGraphCall (a := a) Q).arguments
    (Fin.append x (terminalExplicitBranch (layerRectifiedSourceExpressions C v A (op true)) x)) ∈ _
  rw [layerRectifiedGraphCall_arguments, layerRectifiedSourceExpressions_eval C R, hargs]
  exact hx.1.1.1.2

/-- All ordinary and source restrictions are checked using the exact
actual argument identities, on an open domain of the old variables.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem layerGraphTransferExpression_regular (x : Space a)
    (hx : x ∈ layerRectifiedOrdinaryDomain C R Q v A op B)
    (hargs : layerRectifiedCompositeArguments C R v A (op true) x = layerRectifiedArguments C R v A x)
    (hright : layerStripStateArguments C A false x
      (layerRectifiedOrdinaryMiddle C R Q v A (op true) B x) = layerStripOrdinaryArguments C A false x) :
    (layerGraphTransferExpression C Q A op B).RegularAt
      (terminalGraphLift (layerRectifiedSourceExpressions C v A (op true)) x) := by
  let z := terminalGraphLift (layerRectifiedSourceExpressions C v A (op true)) x
  have hold : (fun j : Fin a => z ((Fin.castAddEmb (LayerRectifiedArity S)) j)) = x := by
    ext j
    exact Fin.append_left _ _ j
  have hc := hx.1.1.1
  have hqp := C.threshold_positive.trans ((C.admitted x).mp hc.1.1).1
  have hq : (C.layout (fun j => z ((Fin.castAddEmb (LayerRectifiedArity S)) j))).1 ≠ 0 := by
    rw [hold]
    exact hqp.ne'
  have hcall := layerRectifiedSourceGraph_admitted C R Q v A op B x hx hargs 0
  have hmiddle : (layerGraphMiddleExpression C Q A B).RegularAt z := by
    refine ⟨?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [layerGraphMiddleArguments, Fin.cons_zero, TerminalExpression.RegularAt, z] using hcall
      · simp only [layerGraphMiddleArguments, Fin.cons_succ]
        apply (liftCallFreeTerminal_regular _ _ _ _).mpr
        rw [hold]
        exact layerRectifiedParameterExpressions_regular C A x hqp.ne' j
    · change (fun j => (layerGraphMiddleArguments C Q A j).eval
        (terminalGraphLift (layerRectifiedSourceExpressions C v A (op true)) x)) ∈ _
      rw [layerGraphMiddleArguments_eval, hargs]
      exact hx.2
  refine ⟨layerStripExpressions_regular C (layerRectifiedGraphCalls (a := a) Q)
    (Fin.castAddEmb (LayerRectifiedArity S)) A false _ z hq hmiddle, ?_⟩
  change (fun j => (layerStripExpressions C (layerRectifiedGraphCalls (a := a) Q)
    (Fin.castAddEmb (LayerRectifiedArity S)) A false (layerGraphMiddleExpression C Q A B) j).eval
      (terminalGraphLift (layerRectifiedSourceExpressions C v A (op true)) x)) ∈ _
  rw [layerStripExpressions_eval, layerGraphMiddleExpression_eval, hold, hright]
  exact hx.1.2.2

end Hilbert16.RawPackets
