import Hilbert16.AdditiveA.Pending.TransformCurve
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldReal
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OriginalTube
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFlowFractions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBProfileFractions
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Exact original source and derivative on fixed action strips

The independent ordinary field evaluates the original signed source and
the original flow state. Source: 10-terminal.tex:521–555,890–945.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

theorem endpoint_original_source {x : Space a} (hx : x ∈ K.domain)
    (s h t z : ℝ) (hs : 0 ≤ s) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    let (q, Q, δ, χ, e, d, _, η) := C.layout x
    let w := additiveBActionPoint C x (s + h * t)
    realSource S 0 (endpointArgs S (segmentPoint C x 0 s h) t z) =
      Fin.append (Fin.append (Fin.append (Fin.append (slowProfiles S.slow q Q w χ)
        (additiveLeftProfiles S.left S.leftPower q δ w e))
        (additiveRightProfiles S.right S.rightPower q Q δ w d)) (fun _ : Fin 1 => z)) η := by
  rw [endpointArgs_segmentPoint]
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z₀, η⟩
  have had := additiveB_admitted_action_ratio C hx
  have hq : 0 < q := by simpa only [hl] using had.1
  have hδ : |δ| < 1 / 4 := by simpa only [hl] using had.2.1
  have hQ : 0 < Q := by
    have hh : 4 * (C.layout x).1 < (C.layout x).2.1 := ((C.admitted x).mp hx).2.1
    have h : 4 * q < Q := by simpa only [hl] using hh
    linarith only [h, hq]
  let w₀ := additiveBActionPoint C x s
  let w₁ := additiveBActionPoint C x (s + h)
  let w := additiveBActionPoint C x (s + h * t)
  have hw₀ := action_point_positive C hx hs
  have hw₁ := action_point_positive C hx (add_nonneg hs hh)
  have hw := action_point_positive C hx (add_nonneg hs (mul_nonneg hh ht))
  have hA₀ : action q δ w₀ = q + s := by
    simpa only [w₀, additiveBActionPoint, hl] using (additiveB_action_point_spec q δ s hq hδ hs).2
  have hA₁ : action q δ w₁ = q + (s + h) := by
    simpa only [w₁, additiveBActionPoint, hl] using
      (additiveB_action_point_spec q δ (s + h) hq hδ (add_nonneg hs hh)).2
  have hA : action q δ w = q + (s + h * t) := by
    simpa only [w, additiveBActionPoint, hl] using (additiveB_action_point_spec q δ (s + h * t)
      hq hδ (add_nonneg hs (mul_nonneg hh ht))).2
  have hleft := additiveB_left_profile_reanchor S.left S.leftPower q δ w₀ w e hq hw₀ hw
  have hright := additiveB_right_profile_reanchor S.right S.rightPower q Q δ w₁ w d hQ hw₁ hw
  have hslow := additiveB_slow_profile_reanchor S.slow q Q w₀ w₁ w χ hq hQ hw₀ hw₁ hw
  have hd₀ : action q δ w - action q δ w₀ = h * t := by rw [hA, hA₀]; ring
  have hd₁ : action q δ w₁ - action q δ w = h * (1 - t) := by rw [hA₁, hA]; ring
  rw [hd₀] at hleft
  rw [hd₁] at hright
  simp_rw [← mul_assoc] at hleft hright
  have heq := segmentArguments_source C hx 0 s h t z hs hh ht
  simp only [hl] at heq ⊢
  rw [← hslow, ← hleft, ← hright] at heq
  exact heq

theorem endpoint_original_derivative {x : Space a} (hx : x ∈ K.domain)
    {s h t : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hend : s + h ≤ additiveBActionLength C x) (ht : t ∈ Icc (0 : ℝ) 1)
    (hdomain : (segmentPoint C x 0 s h, t, additiveBActionState C x (s + h * t)) ∈ endpointDomain S) :
    HasDerivAt (fun u => additiveBActionState C x (s + h * u))
      (endpointField S (segmentPoint C x 0 s h, t, additiveBActionState C x (s + h * t))) t := by
  have hd := additiveB_action_segment_derivative C hx hs hh hend ht
  rw [endpointField_real S _ hdomain, endpointArgs_segmentPoint,
    segmentArguments_source C hx 0 s h t _ hs hh ht.1]
  have hspeed := action_point_speed C hx hs hh ht.1
  simp only [segmentArguments, realTimeArgument, control_pack, time_pack,
    Matrix.cons_val_zero, Matrix.cons_val_one, segmentPoint_layout, segmentLayout]
  rw [← hspeed]
  exact hd

end Hilbert16.RawPackets.AdditiveBActionNormalization
