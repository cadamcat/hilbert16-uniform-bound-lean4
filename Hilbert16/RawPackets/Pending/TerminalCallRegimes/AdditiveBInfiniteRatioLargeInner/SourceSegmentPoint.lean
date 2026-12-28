import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActualMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Admission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Endpoints
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.MultiplicativeProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Recenter
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SlowScale
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceActionPoints
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalAnnuli.LayerCoordinates
/-! # Exact endpoint arguments of the multiplicative source

The entire source action interval has the same endpoint profiles, local
clock controls, ordinary parameters and untranslated original input state.
Source: 06-additive.tex:129–168; 10-terminal.tex:530–555,890–945.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.PowerAnnuli Hilbert16.TerminalModels Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (w : ℝ) (η : Space S.ordinaryDimension)
  (hw : |w - S.stateCenter| < S.stateRadius)
  (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
  (Q : LargeInnerResidualSourceKernel (recenterResidualSpec S w η hw hη)) (c : ℝ) (hc : 1 < c)

include hc in
/-- The independent endpoint tuples agree in every coordinate. -/
theorem multiplicative_source_segment_point {x : Space a} (hx : x ∈ K.domain)
    (hclock : c * (C.layout x).1 ≤ (C.layout x).2.1 / c)
    (had : multiplicativeArgument (S := S) C c x ∈ Q.kernel.domain) :
    let s := multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c
    let h := multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c - s
    segmentPoint Q.certificate (multiplicativeArgument (S := S) C c x) 0 0 h =
      segmentPoint C x 0 s h := by
  let y := multiplicativeArgument (S := S) C c x
  let L : AdditiveBArguments S.slow.count S.left.count S.right.count S.ordinaryDimension :=
    Q.certificate.layout y
  let O := C.layout x
  let s := multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c
  let h := multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c - s
  have hh : 0 ≤ h := by
    dsimp only [h, s]
    rw [multiplicative_cut_gap]
    exact sub_nonneg.mpr hclock
  have hp₀ : additiveBActionPoint Q.certificate y 0 = additiveBActionPoint C x s := by
    simpa only [add_zero] using
      multiplicative_source_action_point C w η hw hη Q c hc hx (le_refl (0 : ℝ))
  have hp₁ : additiveBActionPoint Q.certificate y h = additiveBActionPoint C x (s + h) :=
    multiplicative_source_action_point C w η hw hη Q c hc hx hh
  have hz : additiveBActionState Q.certificate y 0 = additiveBActionState C x s := by
    rw [original_action_input Q.certificate (x := y) had]
    rw [multiplicative_source_layout C w η hw hη Q c]
  have h₀ := multiplicative_source_action_profiles C w η hw hη Q c hc hx (le_refl (0 : ℝ))
  have h₁ := multiplicative_source_action_profiles C w η hw hη Q c hc hx hh
  dsimp only at h₀ h₁
  simp only [add_zero] at h₀
  have hslow : (fun i => if S.slow.exponent i < 0 then
      slowProfiles S.slow L.1 L.2.1 (additiveBActionPoint Q.certificate y 0) L.2.2.2.1 i
      else slowProfiles S.slow L.1 L.2.1 (additiveBActionPoint Q.certificate y h) L.2.2.2.1 i) =
      fun i => if S.slow.exponent i < 0 then
      slowProfiles S.slow O.1 O.2.1 (additiveBActionPoint C x s) O.2.2.2.1 i
      else slowProfiles S.slow O.1 O.2.1 (additiveBActionPoint C x (s + h)) O.2.2.2.1 i := by
    funext i
    split_ifs
    · exact congrFun h₀.1 i
    · exact congrFun h₁.1 i
  have hδ : L.2.2.1 / (additiveBActionPoint Q.certificate y 0 / L.1) =
      O.2.2.1 / (additiveBActionPoint C x s / O.1) := by
    rw [hp₀]
    simp only [L, O, y, s, multiplicative_source_layout C w η hw hη Q c,
      multiplicative_left_point C hx c hc]
    have hq := (additiveB_admitted_action_ratio C hx).1
    rw [div_self (mul_pos (zero_lt_one.trans hc) hq).ne', div_one,
      mul_div_cancel_right₀ c hq.ne']
  have hη₀ : L.2.2.2.2.2.2.2 = O.2.2.2.2.2.2.2 := by
    simp only [L, O, y, multiplicative_source_layout C w η hw hη Q c]
  have hE : additiveLeftProfiles S.left S.leftPower L.1 L.2.2.1
      (additiveBActionPoint Q.certificate y 0) L.2.2.2.2.1 =
      additiveLeftProfiles S.left S.leftPower O.1 O.2.2.1
        (additiveBActionPoint C x s) O.2.2.2.2.1 := h₀.2.1
  have hH : additiveRightProfiles S.right S.rightPower L.1 L.2.1 L.2.2.1
      (additiveBActionPoint Q.certificate y h) L.2.2.2.2.2.1 =
      additiveRightProfiles S.right S.rightPower O.1 O.2.1 O.2.2.1
        (additiveBActionPoint C x (s + h)) O.2.2.2.2.2.1 := h₁.2.2
  have htuple : segmentLayout Q.certificate y 0 0 h = segmentLayout C x 0 s h := by
    simp only [segmentLayout, zero_add]
    change (h,
      additiveLeftProfiles S.left S.leftPower L.1 L.2.2.1 (additiveBActionPoint Q.certificate y 0) L.2.2.2.2.1,
      additiveRightProfiles S.right S.rightPower L.1 L.2.1 L.2.2.1
        (additiveBActionPoint Q.certificate y h) L.2.2.2.2.2.1,
      additiveBActionState Q.certificate y 0 - 0,
      normalCenter S (fun i => if S.slow.exponent i < 0 then
        slowProfiles S.slow L.1 L.2.1 (additiveBActionPoint Q.certificate y 0) L.2.2.2.1 i
        else slowProfiles S.slow L.1 L.2.1 (additiveBActionPoint Q.certificate y h) L.2.2.2.1 i)
        L.2.2.2.2.2.2.2 (L.2.2.1 / (additiveBActionPoint Q.certificate y 0 / L.1))
        (h / additiveBActionPoint Q.certificate y 0)) = _
    rw [hslow, hE, hH, hz, hδ, hη₀, hp₀]
  exact congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) =>
    (layerEquiv S.left.count S.right.count (parameterCount S)).symm v) htuple

end Hilbert16.RawPackets.AdditiveBActionNormalization
