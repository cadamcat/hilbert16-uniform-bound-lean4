import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerActualComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSmallExponential
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripOperation
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Full old mixed kernel jets on one explicit regular source graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  (N : MixedChargeNormalization S) {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)}
  (R : MixedBoundedWFieldRoom S v ξ) (Q : MixedIntegerSource R N)

def mixedIntegerFiniteDomain (A : ℝ) (op : Bool → BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) : Set (Space a) :=
  mixedIntegerCompositeDomain C N R Q A op ∩
    {x | (terminalSmallExp 1 (mixedCutClockProductExpression C N A)).RegularAt x}

theorem mixedIntegerFiniteDomain_open (A : ℝ) (op : Bool → BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) :
    IsOpen (mixedIntegerFiniteDomain C N R Q A op) :=
  (mixedIntegerCompositeDomain_open C N R Q A op).inter (terminalExpression_regular_open _)

theorem mixedIntegerFiniteDomain_small (A : ℝ) (op : Bool → BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) {x : Space a}
    (hx : x ∈ mixedIntegerFiniteDomain C N R Q A op) :
    |(A/N.clock (C.layout x).1)*(C.layout x).2.1| < 1 := by
  have hball := hx.2.2
  change (fun _ : Fin 1 => (mixedCutClockProductExpression C N A).eval x) ∈ ball (0 : Space 1) 1 at hball
  simpa only [mem_ball,dist_eq_norm,sub_zero,pi_norm_const,Real.norm_eq_abs,
    mixedCutClockProductExpression_eval] using hball

theorem mixedIntegerFiniteDomain_source_regular (A : ℝ) (op : Bool → BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) {x : Space a}
    (hx : x ∈ mixedIntegerFiniteDomain C N R Q A op) :
    ∀ j, (mixedIntegerSourceExpressions C N v A (op true) j).RegularAt x := by
  have hL := ((C.admitted x).mp hx.1.1.1.1.1).1
  exact mixedIntegerSourceExpressions_regular C N v A (op true) x hL.ne' (N.clock_positive hL).ne'
    (mixedIntegerFiniteDomain_small C N R Q A op hx) hx.1.1.1.2

theorem mixedIntegerFiniteDomain_call_admitted (A : ℝ) (op : Bool → BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) {x : Space a}
    (hx : x ∈ mixedIntegerFiniteDomain C N R Q A op) :
    (mixedIntegerGraphCall (a := a) Q).arguments
      (terminalGraphLift (mixedIntegerSourceExpressions C N v A (op true)) x) ∈ Q.room.kernel.domain := by
  have hL := ((C.admitted x).mp hx.1.1.1.1.1).1
  change (mixedIntegerGraphCall Q).arguments (Fin.append x _) ∈ _
  rw [mixedIntegerGraphCall_arguments,mixedIntegerSourceExpressions_eval C N R A (op true) x hL.ne']
  exact hx.1.1.2

theorem mixedIntegerFiniteDomain_transfer_regular (A : ℝ) (op : Bool → BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) {x : Space a}
    (hx : x ∈ mixedIntegerFiniteDomain C N R Q A op) :
    (mixedIntegerGraphTransferExpression C N Q A op).RegularAt
      (terminalGraphLift (mixedIntegerSourceExpressions C N v A (op true)) x) := by
  let f := mixedIntegerSourceExpressions C N v A (op true)
  have hold : (fun j : Fin a => terminalGraphLift f x ((Fin.castAddEmb (MixedIntegerArity S)) j)) = x := by
    ext j
    exact Fin.append_left _ _ j
  have hL := ((C.admitted x).mp hx.1.1.1.1.1).1
  have hq := (N.clock_positive hL).ne'
  have hsmall := mixedIntegerFiniteDomain_small C N R Q A op hx
  have hinv : (liftCallFreeTerminal (mixedIntegerGraphCalls (a := a) Q) (Fin.castAddEmb (MixedIntegerArity S))
      (mixedInverseCutGaugeExpression C N A)).RegularAt (terminalGraphLift f x) := by
    apply (liftCallFreeTerminal_regular _ _ _ _).mpr
    rw [hold]
    exact mixedInverseCutGaugeExpression_regular C N A x hq hsmall
  have hm : (mixedIntegerGraphMiddleExpression C N Q A).RegularAt (terminalGraphLift f x) :=
    ⟨hinv,trivial,mixedIntegerFiniteDomain_call_admitted C N R Q A op hx⟩
  refine ⟨mixedStripExpressions_regular C N _ _ A false _ _ (by rwa [hold]) (by rwa [hold]) hm,?_⟩
  change (fun j => (mixedStripExpressions C N _ _ A false (mixedIntegerGraphMiddleExpression C N Q A) j).eval
    (terminalGraphLift f x)) ∈ _
  rw [mixedStripExpressions_eval C N _ _ A false _ _ (by rw [hold]; exact hL.ne'),
    mixedIntegerGraphMiddleExpression_eval C N Q A (op true) x hL.ne',hold]
  exact hx.1.2

/-- One finite graph of actual source arguments rewrites the full old
kernel and every requested independent jet. All declared divisors and
ordinary operation admissions remain strict open domain conditions.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
def mixedIntegerKernelRewriting (A : ℝ) (op : Bool → BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))))
    (identity : ∀ x ∈ mixedIntegerCompositeDomain C N R Q A op,
      K.transfer x = mixedIntegerCompositeTransfer C N R Q A op x)
    (words : Finset (List (Fin a))) : KernelJetRewriting K words :=
  terminalExplicitKernelJetRewriting K words (mixedIntegerFiniteDomain C N R Q A op)
    (mixedIntegerFiniteDomain_open C N R Q A op) (fun _ hx => hx.1.1.1.1.1)
    (mixedIntegerSourceExpressions C N v A (op true))
    (fun _ hx => mixedIntegerFiniteDomain_source_regular C N R Q A op hx)
    (mixedIntegerGraphCalls (a := a) Q)
    (fun _ hx _ => mixedIntegerFiniteDomain_call_admitted C N R Q A op hx)
    (mixedIntegerGraphTransferExpression C N Q A op)
    (fun _ hx => mixedIntegerFiniteDomain_transfer_regular C N R Q A op hx)
    (fun x hx => (identity x hx.1).trans (mixedIntegerGraphTransferExpression_eval C N Q A op x
      (((C.admitted x).mp hx.1.1.1.1.1).1.ne')).symm)

end Hilbert16.RawPackets
