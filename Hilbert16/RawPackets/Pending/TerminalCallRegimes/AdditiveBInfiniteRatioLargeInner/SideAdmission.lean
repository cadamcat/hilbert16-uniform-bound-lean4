import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SlowLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SegmentAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SideParameters
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SideScalars
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SideSources
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # One common strip for both actual additive side sources

Both independent kernels are fixed first. A single smaller original
middle estimate then supplies admission, strict half-room bounds and exact
old-state transfers for both retained side intervals.
Source: 10-terminal.tex:517–555,890–945,973–1029; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The actual selected old middle estimate admits both previously chosen
side sources at one fixed strip, with their same kernels and libraries. -/
theorem multiplicative_side_source_admission
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    (hratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop)
    (w : ℝ) (χ : Space S.slow.count) (η : Space S.ordinaryDimension) (δ : ℝ)
    (hδ : Tendsto (fun n => (C.layout (x n)).2.2.1) atTop (𝓝 δ)) (hδ₀ : |δ| < 1 / 4)
    (hη : Tendsto (fun n => (C.layout (x n)).2.2.2.2.2.2.2) atTop (𝓝 η))
    (hχ : ∀ T : ℝ, 0 ≤ T → Tendsto (fun n => middleSlow C (x n) T) atTop (𝓝 χ))
    (c : ℝ) (hc : 1 < c)
    {Rl : SegmentFieldRoom S w (negativeSlowPart S.slow χ) η δ (c - 1 + δ * Real.log c)}
    (Ql : SegmentKernel Rl)
    {Rr : SegmentFieldRoom S w (positiveSlowPart S.slow χ) η 0 (c - 1)}
    (Qr : SegmentKernel Rr)
    (hmiddle : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ᶠ n in atTop,
      2 * T < additiveBActionLength C (x n) ∧
      ∀ u ∈ Icc T (additiveBActionLength C (x n) - T),
        let (q, Q, δ₀, _, e, d, _, _) := C.layout (x n)
        let v := additiveBActionPoint C (x n) u
        |additiveBActionState C (x n) u - w| < ε ∧
          ‖additiveLeftProfiles S.left S.leftPower q δ₀ v e‖ < ε ∧
          ‖additiveRightProfiles S.right S.rightPower q Q δ₀ v d‖ < ε) :
    ∃ T : ℝ, 0 < T ∧
      Tendsto (fun n => multiplicativeLeftCut (C.layout (x n)).1
        (C.layout (x n)).2.2.1 c - T) atTop atTop ∧
      Tendsto (fun n => additiveBActionLength C (x n) - T -
        multiplicativeRightCut (C.layout (x n)).1 (C.layout (x n)).2.1
          (C.layout (x n)).2.2.1 c) atTop atTop ∧
      Tendsto (fun n => (segmentLayout C (x n) w T
        (multiplicativeLeftCut (C.layout (x n)).1 (C.layout (x n)).2.2.1 c - T)).2.2.2.2)
        atTop (𝓝 (normalCenter S (negativeSlowPart S.slow χ) η δ (c - 1 + δ * Real.log c))) ∧
      Tendsto (fun n => (segmentLayout C (x n) w
        (multiplicativeRightCut (C.layout (x n)).1 (C.layout (x n)).2.1
          (C.layout (x n)).2.2.1 c)
        (additiveBActionLength C (x n) - T - multiplicativeRightCut (C.layout (x n)).1
          (C.layout (x n)).2.1 (C.layout (x n)).2.2.1 c)).2.2.2.2)
        atTop (𝓝 (normalCenter S (positiveSlowPart S.slow χ) η 0 (c - 1))) ∧
      ∀ᶠ n in atTop,
        OriginalSegmentSourceFacts C Ql (x n) T
          (multiplicativeLeftCut (C.layout (x n)).1 (C.layout (x n)).2.2.1 c - T) ∧
        OriginalSegmentSourceFacts C Qr (x n)
          (multiplicativeRightCut (C.layout (x n)).1 (C.layout (x n)).2.1
            (C.layout (x n)).2.2.1 c)
          (additiveBActionLength C (x n) - T - multiplicativeRightCut (C.layout (x n)).1
            (C.layout (x n)).2.1 (C.layout (x n)).2.2.1 c) := by
  let ε := min (min Ql.room.amp Qr.room.amp) (min Ql.room.inRad Qr.room.inRad) / 2
  have hε : 0 < ε := half_pos (lt_min (lt_min Ql.room.amp_pos Qr.room.amp_pos)
    (lt_min Ql.room.inRad_pos Qr.room.inRad_pos))
  have hεA : ε ≤ min Ql.room.amp Qr.room.amp / 2 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hεI : ε ≤ min Ql.room.inRad Qr.room.inRad / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hAL : ε ≤ Ql.room.amp / 2 := hεA.trans
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hAR : ε ≤ Qr.room.amp / 2 := hεA.trans
    (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hIL : ε ≤ Ql.room.inRad / 2 := hεI.trans
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hIR : ε ≤ Qr.room.inRad / 2 := hεI.trans
    (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  obtain ⟨T, hT, hm⟩ := hmiddle ε hε
  have hL := multiplicative_left_scalar_limits C x hx hq hδ hδ₀ c hc T
  have hR := multiplicative_right_scalar_limits C x hx hq hratio hδ c hc T
  have hp := multiplicative_side_parameter_limits C x hx hq hratio hδ hδ₀ hη c hc w T
    (hχ T hT.le)
  have hpL := Metric.tendsto_nhds.mp hp.1 Ql.room.pSlack Ql.room.pSlack_pos
  have hpR := Metric.tendsto_nhds.mp hp.2 Qr.room.pSlack Qr.room.pSlack_pos
  have hcuts := multiplicative_cut_distances_large C x hx hq hratio c hc
  refine ⟨T, hT, hL.1, ?_, hp.1, hp.2, ?_⟩
  · apply hR.1.congr'
    exact Eventually.of_forall fun n => by ring
  filter_upwards [hm, hpL, hpR, hL.1.eventually_gt_atTop Ql.room.thr,
    hR.1.eventually_gt_atTop Qr.room.thr, hcuts.1.eventually_ge_atTop T,
    hcuts.2.1.eventually_ge_atTop T, hcuts.2.2.1.eventually_ge_atTop T,
    hcuts.2.2.2.eventually_ge_atTop T] with n hn hpl hpr hclockL hclockR hsL heL hsR heR
  have hmid (u : ℝ) (hu : u ∈ Icc T (additiveBActionLength C (x n) - T)) :
      |additiveBActionState C (x n) u - w| < ε ∧
      ‖additiveLeftProfiles S.left S.leftPower (C.layout (x n)).1 (C.layout (x n)).2.2.1
        (additiveBActionPoint C (x n) u) (C.layout (x n)).2.2.2.2.1‖ < ε ∧
      ‖additiveRightProfiles S.right S.rightPower (C.layout (x n)).1 (C.layout (x n)).2.1
        (C.layout (x n)).2.2.1 (additiveBActionPoint C (x n) u) (C.layout (x n)).2.2.2.2.2.1‖ < ε := by
    have hh := hn.2 u hu
    rcases hl : C.layout (x n) with ⟨q, Q, δ₀, χ₀, e, d, z, η₀⟩
    simpa only [hl] using hh
  have hpl' : ‖(segmentLayout C (x n) w T
      (multiplicativeLeftCut (C.layout (x n)).1 (C.layout (x n)).2.2.1 c - T)).2.2.2.2 -
      normalCenter S (negativeSlowPart S.slow χ) η δ (c - 1 + δ * Real.log c)‖ < Ql.room.pSlack :=
    by simpa only [dist_eq_norm] using hpl
  have hpr' : ‖(segmentLayout C (x n) w
      (multiplicativeRightCut (C.layout (x n)).1 (C.layout (x n)).2.1 (C.layout (x n)).2.2.1 c)
      (additiveBActionLength C (x n) - T - multiplicativeRightCut (C.layout (x n)).1
        (C.layout (x n)).2.1 (C.layout (x n)).2.2.1 c)).2.2.2.2 -
      normalCenter S (positiveSlowPart S.slow χ) η 0 (c - 1)‖ < Qr.room.pSlack :=
    by simpa only [dist_eq_norm] using hpr
  constructor
  · apply original_segment_source_of_middle C Ql (hx n) T T
      (multiplicativeLeftCut (C.layout (x n)).1 (C.layout (x n)).2.2.1 c - T)
      hT.le le_rfl (sub_nonneg.mpr hsL) (by linarith only [heL]) hclockL hpl'
    intro u hu
    have hh := hmid u hu
    exact ⟨hh.1.trans_le hIL, hh.2.1.trans_le hAL, hh.2.2.trans_le hAL⟩
  · apply original_segment_source_of_middle C Qr (hx n) T
      (multiplicativeRightCut (C.layout (x n)).1 (C.layout (x n)).2.1 (C.layout (x n)).2.2.1 c)
      (additiveBActionLength C (x n) - T - multiplicativeRightCut (C.layout (x n)).1
        (C.layout (x n)).2.1 (C.layout (x n)).2.2.1 c)
      hT.le hsR (by linarith only [heR]) (by linarith only [])
      (by linarith only [hclockR]) hpr'
    intro u hu
    have hh := hmid u hu
    exact ⟨hh.1.trans_le hIR, hh.2.1.trans_le hAR, hh.2.2.trans_le hAR⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
