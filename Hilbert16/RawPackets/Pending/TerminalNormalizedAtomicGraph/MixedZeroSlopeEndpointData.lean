import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBroadBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointNonclockSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointOriginalFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointClocks
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Independent endpoint sources at the same actual interior state center -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}

/-- Both endpoint sources keep their independent coefficient limits and
the same actual interior state center. Their whole paths are restrictions
of the original path in its broad analytic state domain. -/
structure MixedZeroSlopeEndpointData (U : MixedUndampedPreparedSource C V limit 0 rates) where
  selection : MixedAuxiliaryRegimeSelection C (sequence ∘ V.subsequence)
  middleRoom : LargeTerminalCallRoom U.middleCall
    (fun n => mixedUndampedMiddleAnchor C U.cut selection.swapped
      (sequence (V.subsequence (selection.subsequence n))))
  middle_admitted : ∀ n,
    mixedReciprocalCut U.cut (C.layout (sequence (V.subsequence (selection.subsequence n)))).1
      (C.layout (sequence (V.subsequence (selection.subsequence n)))).2.1 < 1/2 ∧
    mixedUndampedMiddleArguments (S := S) C U.cut
      (sequence (V.subsequence (selection.subsequence n))) ∈ U.source.room.kernel.domain
  bound : ℝ
  bound_positive : 0 < bound
  bound_small : bound < S.stateRadius
  endpointLimit : Bool → Space a
  limit_box : ∀ left, C.layout (endpointLimit left) ∈
    mixedFiniteParameterBox S 0 0 C.amplitude bound C.parameterSlack
  ordinary : ∀ left, Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks
    (mixedUndampedEndpointArguments C U.cut left (sequence (V.subsequence (selection.subsequence n)))))
      atTop (𝓝 (endpointLimit left))
  large : ∀ left, Tendsto (fun n => (C.layout (mixedUndampedEndpointArguments C U.cut left
    (sequence (V.subsequence (selection.subsequence n))))).1) atTop atTop
  finite : ∀ left, Tendsto (fun n => (C.layout (mixedUndampedEndpointArguments C U.cut left
    (sequence (V.subsequence (selection.subsequence n))))).2.1) atTop (𝓝 U.cut)
  parameters : ∀ left, Tendsto (fun n => mixedBoundedWParameters C
    (mixedUndampedEndpointArguments C U.cut left (sequence (V.subsequence (selection.subsequence n)))))
      atTop (𝓝 (mixedBoundedWParameter S U.cut (C.layout (endpointLimit left)).2.2.1
        (C.layout (endpointLimit left)).2.2.2.1 (C.layout (endpointLimit left)).2.2.2.2.2))
  initial : ∀ left, Tendsto (fun n => (C.layout (mixedUndampedEndpointArguments C U.cut left
    (sequence (V.subsequence (selection.subsequence n))))).2.2.2.2.1)
      atTop (𝓝 (C.layout (endpointLimit left)).2.2.2.2.1)
  fieldRoom : ∀ left, MixedBoundedWFieldRoom S V.center
    (mixedBoundedWParameter S U.cut (C.layout (endpointLimit left)).2.2.1
      (C.layout (endpointLimit left)).2.2.2.1 (C.layout (endpointLimit left)).2.2.2.2.2)
  normalization : MixedChargeNormalization S
  source : ∀ left, MixedIntegerSource (fieldRoom left) normalization
  paths : ∀ n left t, t ∈ Icc (0 : ℝ) 1 →
    let x := sequence (V.subsequence (selection.subsequence n))
    let δ := mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1
    let y := mixedUndampedEndpointArguments C U.cut left x
    |K.solution x (mixedEndpointTime δ left t)-S.stateCenter| ≤ bound ∧
    HasDerivAt (fun u => K.solution x (mixedEndpointTime δ left u)-S.stateCenter)
      (mixedFiniteField S (C.layout y,t,K.solution x (mixedEndpointTime δ left t)-S.stateCenter)) t ∧
    (C.layout y,t,K.solution x (mixedEndpointTime δ left t)-S.stateCenter) ∈ mixedFiniteDomain S

end Hilbert16.RawPackets
