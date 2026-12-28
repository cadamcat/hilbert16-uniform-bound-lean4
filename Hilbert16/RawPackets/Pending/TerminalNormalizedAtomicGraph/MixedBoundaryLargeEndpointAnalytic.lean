import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointPullbackAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteMiddle
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Analytic endpoint arguments retain all original independent copies -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

namespace MixedBoundaryLargeSource

/-- Reanchoring either normalized endpoint is analytic for every old
independent analytic incoming state. The reference chart supplies only
coordinates. Source: 10-terminal.tex:846–945,973–1029. -/
theorem endpointStateArguments_analytic (F : MixedBoundaryLargeSource D limit)
    (outer : Bool) {x : Space a} (hx : x ∈ K.domain) {f : Space a → ℝ}
    (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => F.endpointArguments outer y (f y)) x :=
  mixed_endpoint_pullback_arguments_analytic D.referenceCertificate outer x
    (D.referencePoint_analytic x) (F.shift_analytic hx) hf

def leftArguments (F : MixedBoundaryLargeSource D limit) (x : Space a) : MixedPoint D.spec :=
  F.endpointArguments true x (C.layout x).2.2.2.2.1

theorem leftArguments_analytic (F : MixedBoundaryLargeSource D limit)
    {x : Space a} (hx : x ∈ K.domain) : AnalyticAt ℝ F.leftArguments x :=
  F.endpointStateArguments_analytic true hx
    ((analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp
      (analyticAt_snd.comp analyticAt_snd)))).comp (C.layout.toContinuousLinearMap.analyticAt x))

theorem leftArguments_original (F : MixedBoundaryLargeSource D limit)
    {x : Space a} (hx : x ∈ K.domain) :
    F.leftArguments x = F.actualEndpointArguments true x := by
  unfold leftArguments actualEndpointArguments
  rw [(mixedEndpointTime_endpoints _).1,K.solution_initial x hx,C.input_identity x hx]
  rfl

theorem stateArguments_actual (F : MixedBoundaryLargeSource D limit)
    {x : Space a} (hx : x ∈ K.domain) :
    F.stateArguments x (K.solution x (F.shift x)) = F.arguments x :=
  (congrArg (mixedEquiv _ _ _).symm (F.arguments_layout hx)).symm.trans
    (ContinuousLinearEquiv.symm_apply_apply _ _)

end MixedBoundaryLargeSource
end Hilbert16.RawPackets
