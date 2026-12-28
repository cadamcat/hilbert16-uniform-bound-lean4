import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliarySelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointFields
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBroadBoundedWIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerOriginalField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The original normalized endpoint paths solve their actual integer fields -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

/-- Original coefficient bounds and the actual old initial state give
an endpoint box without reference numerical admission. -/
theorem MixedBoundaryLargeEndpointData.endpoint_box (T : MixedBoundaryLargeEndpointData F)
    (n : ℕ) (left : Bool) :
    let x := sequence (F.index (T.selection.subsequence n))
    let y := F.actualEndpointArguments left x
    D.referenceCertificate.layout y ∈ mixedFiniteParameterBox D.spec
      (D.referenceCertificate.layout y).1 (D.referenceCertificate.layout y).2.1 C.amplitude T.bound C.parameterSlack := by
  let x := sequence (F.index (T.selection.subsequence n))
  have hp := D.arguments_positive (T.selection.admitted n)
  have hδ : F.shift x ∈ Icc (0 : ℝ) 1 :=
    ⟨(mixedReciprocalCut_bounds F.cut _ _ F.cut_positive.le hp.1 hp.2).1,
      (T.middle_admitted n).1.2.le.trans (by norm_num)⟩
  have h := F.endpoint_box left (T.selection.admitted n) hδ _ T.bound ((T.paths n left 0 (by norm_num)).1)
  simpa only [MixedBoundaryLargeSource.actualEndpointArguments,F.endpoint_layout,mixedFiniteEndpointParameters] using h

theorem MixedBoundaryLargeEndpointData.endpointLength_positive (T : MixedBoundaryLargeEndpointData F)
    (n : ℕ) (left : Bool) :
    0 < (D.referenceCertificate.layout (F.actualEndpointArguments left
      (sequence (F.index (T.selection.subsequence n))))).1 := by
  rw [MixedBoundaryLargeSource.actualEndpointArguments,F.endpoint_layout]
  apply mul_pos (D.arguments_positive (T.selection.admitted n)).1
  exact add_pos (div_pos F.cut_positive (D.arguments_positive (T.selection.admitted n)).1)
    (div_pos F.cut_positive (D.arguments_positive (T.selection.admitted n)).2)

/-- Each complete reanchored original endpoint path solves its actual
independent bounded-clock gauge field. The new endpoint state need not
be admitted to the original smaller input box.
Source: 10-terminal.tex:846–945,973–1029,1085–1105. -/
theorem MixedBoundaryLargeEndpointData.gauge_derivative (T : MixedBoundaryLargeEndpointData F)
    (n : ℕ) (left : Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    let x := sequence (F.index (T.selection.subsequence n))
    let δ := F.shift x
    let y := F.actualEndpointArguments left x
    HasDerivAt (fun u => K.solution x (mixedEndpointTime δ left u)-F.interior.center)
      ((D.referenceCertificate.layout y).1*(T.fieldRoom left).field.realValue
        (mixedBoundedWActualArguments D.referenceCertificate F.interior.center y t (K.solution x (mixedEndpointTime δ left t)))) t := by
  let x := sequence (F.index (T.selection.subsequence n))
  let δ := F.shift x
  let y := F.actualEndpointArguments left x
  have hb := T.endpoint_box n left
  have hrates := MixedBoundaryLargeSource.endpoint_rates (D := D)
  have hL : (D.referenceCertificate.layout y).1 ≠ 0 := (T.endpointLength_positive n left).ne'
  have hf := (T.fieldRoom left).broad_undamped_field D.referenceCertificate hrates rfl y hL hb.1.2.1.1
    (lt_of_le_of_lt (by simpa only [mem_closedBall,dist_zero_right] using hb.1.2.2.1) C.amplitude_small)
    (lt_of_le_of_lt (by simpa only [mem_closedBall,dist_zero_right] using hb.1.2.2.2.1) C.amplitude_small)
    (lt_of_le_of_lt (by simpa only [mem_closedBall,dist_eq_norm] using hb.1.2.2.2.2.2) C.parameterSlack_small)
    t (K.solution x (mixedEndpointTime δ left t)) ht ((T.paths n left t ht).1.trans_lt T.bound_small)
  have hder := ((T.paths n left t ht).2.1).add_const (D.spec.stateCenter-F.interior.center)
  rw [hf] at hder
  convert hder using 1
  funext u
  ring

/-- Rational charge normalization preserves the same actual endpoint
generator and path in the very field used by its canonical source.
Source: 10-terminal.tex:846–945,973–1029,1085–1105. -/
theorem MixedBoundaryLargeEndpointData.integer_derivative (T : MixedBoundaryLargeEndpointData F)
    (n : ℕ) (left : Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    let x := sequence (F.index (T.selection.subsequence n))
    let δ := F.shift x
    let y := F.actualEndpointArguments left x
    HasDerivAt (fun u => K.solution x (mixedEndpointTime δ left u)-F.interior.center)
      (T.normalization.clock (D.referenceCertificate.layout y).1*((T.fieldRoom left).integerSpec T.normalization).field.realValue
        (mixedIntegerOriginalArguments D.referenceCertificate T.normalization F.interior.center y t
          (K.solution x (mixedEndpointTime δ left t)))) t := by
  let x := sequence (F.index (T.selection.subsequence n))
  let δ := F.shift x
  let y := F.actualEndpointArguments left x
  have hv : T.normalization.clock (D.referenceCertificate.layout y).1 *
      ((T.fieldRoom left).integerSpec T.normalization).field.realValue
        (mixedIntegerOriginalArguments D.referenceCertificate T.normalization F.interior.center y t
          (K.solution x (mixedEndpointTime δ left t))) =
      (D.referenceCertificate.layout y).1*(T.fieldRoom left).field.realValue
        (mixedBoundedWActualArguments D.referenceCertificate F.interior.center y t (K.solution x (mixedEndpointTime δ left t))) := by
    change T.normalization.clock (D.referenceCertificate.layout y).1 *
      ((T.fieldRoom left).integerField T.normalization).realValue _ = _
    rw [(T.fieldRoom left).integerField_realValue,mixedIntegerOriginalArguments_gauge]
    rw [← mul_assoc,mul_comm (T.normalization.clock (D.referenceCertificate.layout y).1),T.normalization.scale_mul_clock]
  change HasDerivAt (fun u => K.solution x (mixedEndpointTime δ left u)-F.interior.center) _ t
  rw [hv]
  exact T.gauge_derivative n left t ht

end Hilbert16.RawPackets
