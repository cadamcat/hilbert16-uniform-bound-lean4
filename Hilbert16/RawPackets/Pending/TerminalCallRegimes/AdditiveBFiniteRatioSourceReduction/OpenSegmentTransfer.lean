import Hilbert16.AdditiveA.Pending.TransformCurve
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointTranslation
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.HolomorphicField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Original segment transfers on the full admitted open domain

Analytic uniqueness in the uncapped original field compares the translated
normalized passage to the original trajectory. No additional tube condition
on that trajectory is needed. Source: 10-terminal.tex:890–945,973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

theorem endpointField_segment_reference (x : Space a) (reference s h t z : ℝ) :
    endpointField S (segmentPoint C x reference s h, t, z) =
      endpointField S (segmentPoint C x 0 s h, t, z) := by
  have hargs : endpointArgs S (segmentPoint C x reference s h) t z =
      endpointArgs S (segmentPoint C x 0 s h) t z := by
    simp only [endpointArgs, segmentPoint_layout, segmentLayout]
  unfold endpointField
  rw [hargs, segmentPoint_layout, segmentPoint_layout]
  rfl

variable {reference : ℝ} {χ : Space S.slow.count} {η : Space S.ordinaryDimension}
  {δ M : ℝ} (R : SegmentFieldRoom S reference χ η δ M)

theorem normalized_endpoint_solution (Q : SegmentKernel R)
    {p : Space (segmentCount S)} (hp : p ∈ Q.room.domain) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      (p, t, reference + Q.room.solution p t) ∈ endpointDomain S ∧
      HasDerivAt (fun u => reference + Q.room.solution p u)
        (endpointField S (p, t, reference + Q.room.solution p t)) t := by
  intro t ht
  have hb := Q.room.inRad_lt_bound
  have hcenter := Q.room.solution_center p hp t ht
  have hstate : |Q.room.solution p t - R.spec.base.stateCenter| < R.spec.base.stateBound := by
    linarith
  have hdom := layerStateDomain_mem R.spec Q.room.thr Q.room.amp Q.room.inRad Q.room.pSlack
    Q.room.thr_nonneg Q.room.amp_lt_profile p hp t ht _ hstate
  have hargs := layerArgs_mem R.spec Q.room.thr Q.room.amp Q.room.inRad Q.room.pSlack
    Q.room.pSlack_small _ hdom
  have hf := normalized_endpoint_field R p t _ hargs
  refine ⟨hf.1, ?_⟩
  have hd := ((Q.room.solution_spec p hp).2 t ht).1.const_add reference
  simpa only [hf.2] using hd

/-- Every admitted normalized segment is the original segment, throughout
the original independent domain and without a new state-tube premise. -/
theorem original_segment_open_identity
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    {x : Space a} (hx : x ∈ K.domain) (Q : SegmentKernel R)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hend : s + h ≤ additiveBActionLength C x)
    (had : segmentPoint C x reference s h ∈ Q.room.domain) :
    EqOn (fun t => reference + Q.room.solution (segmentPoint C x reference s h) t)
      (fun t => additiveBActionState C x (s + h * t)) (Icc (0 : ℝ) 1) := by
  let p := segmentPoint C x reference s h
  let z := fun t => additiveBActionState C x (s + h * t)
  have hn := normalized_endpoint_solution R Q had
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (endpointField S (p, t, z t)) t := by
    intro t ht
    rw [endpointField_segment_reference C]
    exact endpoint_working_derivative C workingRoom hx hs hh hend ht
  apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
    (Hilbert16.Flows.analyticOnNhd_slice (endpointField_analytic S) p)
  · exact HasDerivAt.continuousOn fun t ht => (hn t ht).2
  · exact fun t ht => (hn t ht).1
  · exact fun t ht => ((hn t (Ico_subset_Icc_self ht)).2).hasDerivWithinAt
  · exact HasDerivAt.continuousOn hz
  · exact fun t ht => (hz t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  · rw [(Q.room.solution_spec p had).1]
    change reference + (layerEquiv _ _ _ (segmentPoint C x reference s h)).2.2.2.1 = z 0
    simp only [segmentPoint_layout, segmentLayout, z, mul_zero, add_zero]
    ring

theorem original_segment_open_transfer
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    {x : Space a} (hx : x ∈ K.domain) (Q : SegmentKernel R)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hend : s + h ≤ additiveBActionLength C x)
    (had : segmentPoint C x reference s h ∈ Q.room.domain) :
    Q.room.kernel.transfer (segmentPoint C x reference s h) =
      additiveBActionState C x (s + h) - reference := by
  have hi := original_segment_open_identity C R workingRoom hx Q hs hh hend had
    (show (1 : ℝ) ∈ Icc 0 1 by simp)
  change Q.room.solution (segmentPoint C x reference s h) 1 = _
  simp only [mul_one] at hi
  linarith only [hi]

end Hilbert16.RawPackets.AdditiveBActionNormalization
