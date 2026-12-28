import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActualMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CenterSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceActionPoints
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalAnnuli.LayerCoordinates
/-! # Exact independent endpoint arguments of the reanchored source

The original action segment and the source kernel's full action interval
have identical endpoint profiles, slow controls and input state.
Source: 06-additive.tex:62–86; 10-terminal.tex:890–945,973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.PowerAnnuli Hilbert16.TerminalModels Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  {xseq : ℕ → Space a} (D : InfiniteRatioCenterData C xseq) (Q : ResidualSourceKernel D.spec)

/-- All independent endpoint arguments are equal, including the signed
slow controls and the original untranslated input state. -/
theorem reanchored_source_segment_point {x : Space a} (hx : x ∈ K.domain)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (had : reanchoredPoint (S := S) C x s h ∈ Q.kernel.domain) :
    segmentPoint Q.certificate (reanchoredPoint (S := S) C x s h) 0 0 h =
      segmentPoint C x 0 s h := by
  let y : Space (bDim D.spec) := reanchoredPoint (S := S) C x s h
  let L : AdditiveBArguments S.slow.count S.left.count S.right.count S.ordinaryDimension :=
    Q.certificate.layout y
  let O := C.layout x
  have hl : L = reanchoredLayout C x s h := by
    dsimp only [L, y]
    rw [Q.layout]
    exact reanchoredPoint_layout (S := S) C x s h
  have hp₀ : additiveBActionPoint Q.certificate y 0 = additiveBActionPoint C x s := by
    simpa only [add_zero] using reanchored_source_action_point C D Q hx hs (le_refl (0 : ℝ))
  have hp₁ : additiveBActionPoint Q.certificate y h = additiveBActionPoint C x (s + h) :=
    reanchored_source_action_point C D Q hx hs hh
  have hz : additiveBActionState Q.certificate y 0 = additiveBActionState C x s := by
    rw [original_action_input Q.certificate had]
    change L.2.2.2.2.2.2.1 = _
    rw [hl]
    rfl
  have h₀ := reanchored_source_action_profiles C D Q hx hs hh (le_refl (0 : ℝ))
  have h₁ := reanchored_source_action_profiles C D Q hx hs hh hh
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
    rw [hp₀, hl]
    change (C.layout x).2.2.1 * (C.layout x).1 / additiveBActionPoint C x s /
      (additiveBActionPoint C x s / additiveBActionPoint C x s) = _
    rw [div_self (action_point_positive C hx hs).ne', div_one]
    have hq := (additiveB_admitted_action_ratio C hx).1
    have hv := action_point_positive C hx hs
    dsimp only [O]
    field_simp
  have hη : L.2.2.2.2.2.2.2 = O.2.2.2.2.2.2.2 := by rw [hl]; rfl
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
        L.2.2.2.2.2.2.2
        (L.2.2.1 / (additiveBActionPoint Q.certificate y 0 / L.1))
        (h / additiveBActionPoint Q.certificate y 0)) = _
    rw [hslow, hE, hH, hz, hδ, hη, hp₀]
  exact congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) =>
    (layerEquiv S.left.count S.right.count (parameterCount S)).symm v) htuple

end Hilbert16.RawPackets.AdditiveBActionNormalization
