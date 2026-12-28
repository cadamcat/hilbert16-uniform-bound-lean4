import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallRegimeSubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliarySelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCallAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointFields
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Actual normalized endpoint sources retain the original middle chamber -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}

/-- Both actual endpoint coefficient limits construct broad bounded-clock
sources at the identical middle-state center. The retained middle chamber
and old endpoint paths use one selected sequence. -/
structure MixedBoundaryLargeEndpointData (F : MixedBoundaryLargeSource D limit) where
  selection : MixedBoundaryLargeAuxiliary F
  middleRoom : LargeTerminalCallRoom F.middleCall
    (fun n => F.middleAnchor (sequence (F.index (selection.subsequence n))))
  middle_admitted : ∀ n, sequence (F.index (selection.subsequence n)) ∈ F.commonDomain
  bound : ℝ
  bound_positive : 0 < bound
  bound_small : bound < D.spec.stateRadius
  endpointLimit : Bool → MixedPoint D.spec
  limit_box : ∀ left, D.referenceCertificate.layout (endpointLimit left) ∈
    mixedFiniteParameterBox D.spec 0 0 C.amplitude bound C.parameterSlack
  ordinary : ∀ left, Tendsto (fun n => (PrimitiveCertificate.mixed D.spec D.referenceCertificate).withoutClocks
    (F.actualEndpointArguments left (sequence (F.index (selection.subsequence n))))) atTop (𝓝 (endpointLimit left))
  large : ∀ left, Tendsto (fun n => (D.referenceCertificate.layout
    (F.actualEndpointArguments left (sequence (F.index (selection.subsequence n))))).1) atTop atTop
  finite : ∀ left, Tendsto (fun n => (D.referenceCertificate.layout
    (F.actualEndpointArguments left (sequence (F.index (selection.subsequence n))))).2.1) atTop (𝓝 F.cut)
  parameters : ∀ left, Tendsto (fun n => mixedBoundedWParameters D.referenceCertificate
    (F.actualEndpointArguments left (sequence (F.index (selection.subsequence n))))) atTop
      (𝓝 (mixedBoundedWParameter D.spec F.cut (D.referenceCertificate.layout (endpointLimit left)).2.2.1
        (D.referenceCertificate.layout (endpointLimit left)).2.2.2.1
        (D.referenceCertificate.layout (endpointLimit left)).2.2.2.2.2))
  initial : ∀ left, Tendsto (fun n => (D.referenceCertificate.layout
    (F.actualEndpointArguments left (sequence (F.index (selection.subsequence n))))).2.2.2.2.1) atTop
      (𝓝 (D.referenceCertificate.layout (endpointLimit left)).2.2.2.2.1)
  fieldRoom : ∀ left, MixedBoundedWFieldRoom D.spec F.interior.center
    (mixedBoundedWParameter D.spec F.cut (D.referenceCertificate.layout (endpointLimit left)).2.2.1
      (D.referenceCertificate.layout (endpointLimit left)).2.2.2.1
      (D.referenceCertificate.layout (endpointLimit left)).2.2.2.2.2)
  normalization : MixedChargeNormalization D.spec
  source : ∀ left, MixedIntegerSource (fieldRoom left) normalization
  paths : ∀ n left t, t ∈ Icc (0 : ℝ) 1 →
    let x := sequence (F.index (selection.subsequence n))
    let y := F.actualEndpointArguments left x
    |K.solution x (mixedEndpointTime (F.shift x) left t)-D.spec.stateCenter| ≤ bound ∧
    HasDerivAt (fun u => K.solution x (mixedEndpointTime (F.shift x) left u)-D.spec.stateCenter)
      (mixedFiniteField D.spec (D.referenceCertificate.layout y,t,
        K.solution x (mixedEndpointTime (F.shift x) left t)-D.spec.stateCenter)) t ∧
    (D.referenceCertificate.layout y,t,
      K.solution x (mixedEndpointTime (F.shift x) left t)-D.spec.stateCenter) ∈ mixedFiniteDomain D.spec

end Hilbert16.RawPackets
