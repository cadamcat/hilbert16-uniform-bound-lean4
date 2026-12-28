import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBroadBoundedWIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointExtendedBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerOriginalField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointSources
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Actual endpoint paths solve the constructed independent gauge fields -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates}

theorem MixedZeroSlopeEndpointData.endpoint_box (D : MixedZeroSlopeEndpointData U)
    (n : ℕ) (left : Bool) :
    let x := sequence (V.subsequence (D.selection.subsequence n))
    let y := mixedUndampedEndpointArguments C U.cut left x
    C.layout y ∈ mixedFiniteParameterBox S (C.layout y).1 (C.layout y).2.1
      C.amplitude D.bound C.parameterSlack := by
  let x := sequence (V.subsequence (D.selection.subsequence n))
  let δ := mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1
  have had := (C.admitted x).mp (D.selection.admitted n)
  have hδ : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨(mixedReciprocalCut_bounds U.cut _ _ U.cut_positive.le had.1 had.2.1).1,
      (D.middle_admitted n).1.le.trans (by norm_num)⟩
  exact mixed_endpoint_extended_box_mem C δ left x (D.selection.admitted n) hδ _ D.bound _ _
    ((D.paths n left 0 (by norm_num)).1)
    (by rw [mixedUndampedEndpointArguments,mixedDampedEndpointArguments,mixedEndpointArguments_layout]; exact le_rfl)
    (by rw [mixedUndampedEndpointArguments,mixedDampedEndpointArguments,mixedEndpointArguments_layout]; exact le_rfl)

/-- Each complete reanchored original endpoint path solves its actual
independent bounded-clock gauge field. The new endpoint state need not
be admitted to the original smaller input box.
Source: 10-terminal.tex:846–945,973–1029,1085–1105. -/
theorem MixedZeroSlopeEndpointData.gauge_derivative (D : MixedZeroSlopeEndpointData U)
    (hdamp : S.damped = false) (n : ℕ) (left : Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    let x := sequence (V.subsequence (D.selection.subsequence n))
    let δ := mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1
    let y := mixedUndampedEndpointArguments C U.cut left x
    HasDerivAt (fun u => K.solution x (mixedEndpointTime δ left u)-V.center)
      ((C.layout y).1*(D.fieldRoom left).field.realValue
        (mixedBoundedWActualArguments C V.center y t (K.solution x (mixedEndpointTime δ left t)))) t := by
  let x := sequence (V.subsequence (D.selection.subsequence n))
  let δ := mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1
  let y := mixedUndampedEndpointArguments C U.cut left x
  have hb := D.endpoint_box n left
  have hrates := mixed_zero_ratio_actual_rates C
    (fun n => sequence (V.subsequence (D.selection.subsequence n))) D.selection.admitted
    (U.ratio_limit.comp D.selection.strictMono.tendsto_atTop)
  have hL : (C.layout y).1 ≠ 0 := by
    change (C.layout (mixedEndpointArguments C δ left x _)).1 ≠ 0
    rw [mixedEndpointArguments_layout]
    exact (mul_pos ((C.admitted _).mp (D.selection.admitted n)).1
      (add_pos (div_pos U.cut_positive ((C.admitted _).mp (D.selection.admitted n)).1)
        (div_pos U.cut_positive ((C.admitted _).mp (D.selection.admitted n)).2.1))).ne'
  have hf := (D.fieldRoom left).broad_undamped_field C hrates hdamp y hL hb.1.2.1.1
    (lt_of_le_of_lt (by simpa only [mem_closedBall,dist_zero_right] using hb.1.2.2.1) C.amplitude_small)
    (lt_of_le_of_lt (by simpa only [mem_closedBall,dist_zero_right] using hb.1.2.2.2.1) C.amplitude_small)
    (lt_of_le_of_lt (by simpa only [mem_closedBall,dist_eq_norm] using hb.1.2.2.2.2.2) C.parameterSlack_small)
    t (K.solution x (mixedEndpointTime δ left t)) ht ((D.paths n left t ht).1.trans_lt D.bound_small)
  have hder := ((D.paths n left t ht).2.1).add_const (S.stateCenter-V.center)
  rw [hf] at hder
  convert hder using 1
  funext u
  ring

/-- Rational charge normalization preserves the same actual endpoint
generator and path in the very field used by its canonical source.
Source: 10-terminal.tex:846–945,973–1029,1085–1105. -/
theorem MixedZeroSlopeEndpointData.integer_derivative (D : MixedZeroSlopeEndpointData U)
    (hdamp : S.damped = false) (n : ℕ) (left : Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    let x := sequence (V.subsequence (D.selection.subsequence n))
    let δ := mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1
    let y := mixedUndampedEndpointArguments C U.cut left x
    HasDerivAt (fun u => K.solution x (mixedEndpointTime δ left u)-V.center)
      (D.normalization.clock (C.layout y).1*((D.fieldRoom left).integerSpec D.normalization).field.realValue
        (mixedIntegerOriginalArguments C D.normalization V.center y t
          (K.solution x (mixedEndpointTime δ left t)))) t := by
  let x := sequence (V.subsequence (D.selection.subsequence n))
  let δ := mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1
  let y := mixedUndampedEndpointArguments C U.cut left x
  have hv : D.normalization.clock (C.layout y).1 *
      ((D.fieldRoom left).integerSpec D.normalization).field.realValue
        (mixedIntegerOriginalArguments C D.normalization V.center y t
          (K.solution x (mixedEndpointTime δ left t))) =
      (C.layout y).1*(D.fieldRoom left).field.realValue
        (mixedBoundedWActualArguments C V.center y t (K.solution x (mixedEndpointTime δ left t))) := by
    change D.normalization.clock (C.layout y).1 *
      ((D.fieldRoom left).integerField D.normalization).realValue _ = _
    rw [(D.fieldRoom left).integerField_realValue,mixedIntegerOriginalArguments_gauge]
    rw [← mul_assoc,mul_comm (D.normalization.clock (C.layout y).1),D.normalization.scale_mul_clock]
  change HasDerivAt (fun u => K.solution x (mixedEndpointTime δ left u)-V.center) _ t
  rw [hv]
  exact D.gauge_derivative hdamp n left t ht

end Hilbert16.RawPackets
