import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSeriesActual
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Independent seven-stage arguments on three actual sources -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

def mixedUndampedStateMiddleArguments (A : ℝ) (x : Space a) (u : ℝ) : MixedPoint S :=
  (mixedEquiv _ _ _).symm (mixedFiniteMiddleParameters S (C.layout x)
    (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) u)

/-- The central arguments are analytic for any independent analytic
incoming state, retaining every old coefficient copy.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixedUndampedStateMiddleArguments_analytic (A : ℝ) (x : Space a)
    (hx : x ∈ K.domain) {f : Space a → ℝ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => mixedUndampedStateMiddleArguments C A y (f y)) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hL := analyticAt_fst.comp hl
  have hW := (analyticAt_fst.comp analyticAt_snd).comp hl
  have he := (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp hl
  have hd := (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).comp hl
  have hη := (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp
    (analyticAt_snd.comp analyticAt_snd)))).comp hl
  have hδ := mixed_reciprocal_cut_analytic C A x hx
  have hp (R : MixedRateList) (e : Space a → Space R.count) (he : AnalyticAt ℝ e x) :
      AnalyticAt ℝ (fun y => mixedFiniteProfiles R (C.layout y).1 (C.layout y).2.1
        (mixedReciprocalCut A (C.layout y).1 (C.layout y).2.1) (e y)) x := by
    apply AnalyticAt.pi
    intro j
    exact mixedFiniteProfiles_coord_analytic R j hL hW hδ
      (((ContinuousLinearMap.proj j : Space R.count →L[ℝ] ℝ).analyticAt _).comp he)
  exact ((mixedEquiv _ _ _).symm.toContinuousLinearMap.analyticAt _).comp
    ((hL.mul (analyticAt_const.sub (analyticAt_const.mul hδ))).prod
      ((hW.mul (analyticAt_const.sub (analyticAt_const.mul hδ))).prod
        ((hp S.left _ he).prod ((hp S.right _ hd).prod (hf.prod hη)))))

variable {C}

variable {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates} {D : MixedZeroSlopeEndpointData U}
  {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)

namespace MixedZeroSlopeSecondaryOperationData

def endpointDomain (outer : Bool) : Set (Space a) :=
  mixedIntegerSeriesDomain C (D.fieldRoom outer) D.normalization (D.source outer)
    T.cutData.cut (O.seriesOperations outer)

def endpointTransfer (outer : Bool) (y : Space a) : ℝ :=
  mixedIntegerSeriesTransfer C (D.fieldRoom outer) D.normalization (D.source outer)
    T.cutData.cut (O.seriesOperations outer) y

def fullFirstValue (x : Space a) : ℝ :=
  O.endpointTransfer true (mixedUndampedLeftArguments C U.cut x)

def fullMiddleArguments (x : Space a) : MixedPoint S :=
  mixedUndampedStateMiddleArguments C U.cut x (O.fullFirstValue x)

def fullMiddleValue (x : Space a) : ℝ :=
  U.source.room.kernel.transfer (O.fullMiddleArguments x)

def fullRightArguments (x : Space a) : Space a :=
  mixedEndpointArguments C (mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1)
    false x (O.fullMiddleValue x)

def fullTransfer (x : Space a) : ℝ := O.endpointTransfer false (O.fullRightArguments x)

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
