import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEmbeddedMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Finite arguments retain the full original middle call tuple -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {words : Finset (List (Fin a))}

def mixedMiddleAnchorExpressions (A : ℝ) (swapped : Bool) (R : KernelJetRewriting K words) :
    Fin ((a+1)+MixedOriginalArity S) → CallFreeTerminalExpression (a+(((2+a)+R.extra)+1)) :=
  Fin.append
    (Fin.append
      (fun j : Fin a => .coordinate (mixedFirstTransferRatioEmbedding a R.extra (j.castAdd 2)))
      (fun _ : Fin 1 => .coordinate
        (mixedFirstTransferRatioEmbedding a R.extra ((if swapped then (0 : Fin 2) else 1).natAdd a))))
    (mixedEmbeddedMiddleExpressions C A (mixedFirstTransferRatioEmbedding a R.extra)
      (mixedFirstTransferStateExpression R))

theorem mixedMiddleAnchorExpressions_regular (A : ℝ) (swapped : Bool)
    (R : KernelJetRewriting K words) (z : Space (a+(((2+a)+R.extra)+1))) :
    ∀ j, (mixedMiddleAnchorExpressions C A swapped R j).RegularAt z := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [mixedMiddleAnchorExpressions,Fin.append_left,Fin.append_right] <;> trivial
  · simpa only [mixedMiddleAnchorExpressions,Fin.append_right] using
      mixedEmbeddedMiddleExpressions_regular C A (mixedFirstTransferRatioEmbedding a R.extra)
        (mixedFirstTransferStateExpression R) z trivial j

/-- The full old tuple and the chosen actual auxiliary coordinate are
adjoined along with the middle arguments. Thus the independent mixed
call guard retains its literal coordinate when the clocks are unbalanced.
Source: 08-mixed.tex:41–65; 10-terminal.tex:890–945;
11-counting.tex:724–778,838–871. -/
theorem mixedMiddleAnchorExpressions_eval (A : ℝ) (hA : 0 ≤ A) (swapped : Bool)
    (R : KernelJetRewriting K words) (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedFirstTransferGraph C A R hzero).base)
    (hcut : mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1 < 1/2) :
    (fun j => (mixedMiddleAnchorExpressions C A swapped R j).eval
      (Fin.append x ((mixedFirstTransferGraph C A R hzero).branch x))) =
        mixedDampedMiddleAnchor C A swapped x := by
  let z := Fin.append x ((mixedFirstTransferGraph C A R hzero).branch x)
  have hproj := mixedFirstTransferRatioEmbedding_actual C A R hzero x
  have had := (C.admitted x).mp ((mixedFirstPullbackGraph_base C A R hzero x).mp hx).1
  have hstate : (mixedFirstTransferStateExpression R).eval z =
      K.solution x (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) :=
    (mixedFirstTransferStateExpression_eval C A R hzero x).trans
      (mixedFirstTransferGraph_cut_state C A hA R hzero hx hcut)
  have hmiddle := mixedEmbeddedMiddleExpressions_eval C A (mixedFirstTransferRatioEmbedding a R.extra)
    (mixedFirstTransferStateExpression R) z x hproj had.1.ne' had.2.1.ne'
  rw [hstate] at hmiddle
  have haux : z (mixedFirstTransferRatioEmbedding a R.extra ((if swapped then (0 : Fin 2) else 1).natAdd a)) =
      (mixedAuxiliaryGraph C swapped).branch x 0 := by
    have hh := congrFun hproj ((if swapped then (0 : Fin 2) else 1).natAdd a)
    rw [terminalGraphLift,Fin.append_right] at hh
    exact hh.trans (mixedReciprocalRatioGraph_auxiliary C swapped x)
  have he := mixedProfiles_eq_finite S.left (C.layout x).1 (C.layout x).2.1
    (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) (C.layout x).2.2.1 had.1.ne'
  have hd := mixedProfiles_eq_finite S.right (C.layout x).1 (C.layout x).2.1
    (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) (C.layout x).2.2.2.1 had.1.ne'
  ext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · have hh := congrFun hproj (j.castAdd 2)
      simpa only [mixedMiddleAnchorExpressions,TerminalExpression.eval,mixedDampedMiddleAnchor,
        Fin.append_left,terminalGraphLift] using hh
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simpa only [mixedMiddleAnchorExpressions,TerminalExpression.eval,mixedDampedMiddleAnchor,
        Fin.append_left,Fin.append_right] using haux
  · simpa only [mixedMiddleAnchorExpressions,Fin.append_right,mixedDampedMiddleAnchor,
      mixedDampedMiddleArguments,mixedFiniteMiddleParameters,mixedReciprocalMiddleLength,
      mixedReciprocalMiddleDamping,he,hd] using congrFun hmiddle j

end Hilbert16.RawPackets
