import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControlBounds
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointOriginal
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldReal
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.LocalProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OriginalTube
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.ComplexActionTime
/-! # Original fixed strips in their independent analytic field

The original working room supplies all source-domain conditions. No new
field-domain hypothesis is imposed on the original flow.
Source: 10-terminal.tex:973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli

theorem packed_control_mem (S : AdditiveBSpec) (t z δ M : ℝ)
    (E : Space S.left.count) (H : Space S.right.count) (χ : Space S.slow.count)
    (η : Space S.ordinaryDimension) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    complexify (pack S t z E H χ η δ M) ∈ controlDomain S := by
  have heq : timeArgument S (complexify (pack S t z E H χ η δ M)) =
      timeArgument S (complexify (pack S t 0 0 0 χ η δ M)) := by
    rw [timeArgument_real, timeArgument_real]
    simp only [realTimeArgument, control_pack, time_pack]
  change timeArgument S _ ∈ profileDomain
  rw [heq]
  exact baseline_control S χ η δ M t hδ hM ht

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

/-- The independent endpoint field contains every original state on the
retained action strip, by the original strict profile and state margins. -/
theorem endpoint_original_mem (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    {x : Space a} (hx : x ∈ K.domain) {s h t : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hend : s + h ≤ additiveBActionLength C x) (ht : t ∈ Icc (0 : ℝ) 1) :
    (segmentPoint C x 0 s h, t, additiveBActionState C x (s + h * t)) ∈ endpointDomain S := by
  obtain ⟨ρ, r, hρ, hρS, hr, hrS, hb⟩ := working_action_room C workingRoom
  have hu : s + h * t ∈ Icc (0 : ℝ) (additiveBActionLength C x) :=
    ⟨add_nonneg hs (mul_nonneg hh ht.1),
      by linarith only [mul_le_of_le_one_right hh ht.2, hend]⟩
  have hb' := hb x hx (s + h * t) hu
  let z := additiveBActionState C x (s + h * t)
  let u := endpointArgs S (segmentPoint C x 0 s h) t z
  have hδ : |stripDelta C x s| < 1 / 4 := (stripDelta_bound C hx hs).trans_lt
    (C.amplitude_small.trans_le (min_le_right _ _))
  have hM : 0 ≤ h / additiveBActionPoint C x s :=
    div_nonneg hh (action_point_positive C hx hs).le
  have hc : complexify u ∈ controlDomain S := by
    dsimp only [u]
    rw [endpointArgs_segmentPoint]
    dsimp only [segmentArguments]
    apply packed_control_mem S t _ _ _ _ _ _ _ hδ hM ht
  have hp := endpoint_original_profiles C hx (z := z) hs hh ht.1
  change complexify u ∈ sourceDomain S 0
  apply real_source_mem S u hc
  · rw [hp.1]
    exact hb'.1.trans_lt hρS
  · rw [hp.2.1]
    exact hb'.2.1.trans_lt hρS
  · rw [hp.2.2]
    exact hb'.2.2.1.trans_lt hρS
  · have hz : state S u = z := by
      simp only [u, endpointArgs_segmentPoint, segmentArguments, state_pack, sub_zero]
    rw [hz]
    exact hb'.2.2.2.trans_lt hrS
  · have hη : ordinary S u = (C.layout x).2.2.2.2.2.2.2 := by
      simp only [u, endpointArgs_segmentPoint, segmentArguments, ordinary_pack]
    rw [hη]
    exact ((C.admitted x).mp hx).2.2.2.2.2.2.2.trans C.parameterSlack_small

/-- The original hypotheses alone give the exact independent endpoint
equation on the full retained strip. -/
theorem endpoint_working_derivative (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    {x : Space a} (hx : x ∈ K.domain) {s h t : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hend : s + h ≤ additiveBActionLength C x) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u => additiveBActionState C x (s + h * u))
      (endpointField S (segmentPoint C x 0 s h, t, additiveBActionState C x (s + h * t))) t :=
  endpoint_original_derivative C hx hs hh hend ht
    (endpoint_original_mem C workingRoom hx hs hh hend ht)

end Hilbert16.RawPackets.AdditiveBActionNormalization
