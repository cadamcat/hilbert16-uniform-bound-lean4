import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SlowLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SideScalars
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SideSlow
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SideSources
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Full ordinary controls of the two additive side calls

The actual segment layout packs both signed endpoint vectors with the
original ordinary parameter and the precise local scalar controls.
Source: 10-terminal.tex:530–555,890–945; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

/-- The original signed endpoint vector is the literal slow component of
the independent segment's ordinary argument. -/
theorem action_segment_parameters_eq (x : Space a) (reference s h : ℝ) :
    (segmentLayout C x reference s h).2.2.2.2 =
      normalCenter S (actionSegmentSlow C x s (s + h)) (C.layout x).2.2.2.2.2.2.2
        ((C.layout x).2.2.1 / (additiveBActionPoint C x s / (C.layout x).1))
        (h / additiveBActionPoint C x s) := by
  unfold actionSegmentSlow
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  simp only [segmentLayout, hl]

/-- Both actual side argument layouts converge to the ordinary centers of
the already constructed independent source kernels, for every fixed strip. -/
theorem multiplicative_side_parameter_limits
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    (hratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop)
    {δ : ℝ} {χ : Space S.slow.count} {η : Space S.ordinaryDimension}
    (hδ : Tendsto (fun n => (C.layout (x n)).2.2.1) atTop (𝓝 δ)) (hδ₀ : |δ| < 1 / 4)
    (hη : Tendsto (fun n => (C.layout (x n)).2.2.2.2.2.2.2) atTop (𝓝 η))
    (c : ℝ) (hc : 1 < c) (reference T : ℝ)
    (hχ : Tendsto (fun n => middleSlow C (x n) T) atTop (𝓝 χ)) :
    Tendsto (fun n => (segmentLayout C (x n) reference T
      (multiplicativeLeftCut (C.layout (x n)).1 (C.layout (x n)).2.2.1 c - T)).2.2.2.2)
      atTop (𝓝 (normalCenter S (negativeSlowPart S.slow χ) η δ (c - 1 + δ * Real.log c))) ∧
    Tendsto (fun n => (segmentLayout C (x n) reference
      (multiplicativeRightCut (C.layout (x n)).1 (C.layout (x n)).2.1
        (C.layout (x n)).2.2.1 c)
      (additiveBActionLength C (x n) - T - multiplicativeRightCut (C.layout (x n)).1
        (C.layout (x n)).2.1 (C.layout (x n)).2.2.1 c)).2.2.2.2)
      atTop (𝓝 (normalCenter S (positiveSlowPart S.slow χ) η 0 (c - 1))) := by
  have hl := multiplicative_left_scalar_limits C x hx hq hδ hδ₀ c hc T
  have hr := multiplicative_right_scalar_limits C x hx hq hratio hδ c hc T
  have hslowL := multiplicative_left_slow_tendsto C x hx hratio c hc T χ hχ
  have hslowR := multiplicative_right_slow_tendsto C x hx hratio c hc T χ hχ
  constructor
  · apply (normalCenter_tendsto hslowL hη hl.2.2 hl.2.1).congr'
    exact Eventually.of_forall fun n => by
      dsimp only
      rw [action_segment_parameters_eq]
      congr 1
      congr 1
      ring
  · apply (normalCenter_tendsto hslowR hη hr.2.2 hr.2.1).congr'
    exact Eventually.of_forall fun n => by
      dsimp only
      rw [action_segment_parameters_eq]
      congr 1
      congr 1
      ring

/-- The independent numerical box tests the actual full signed endpoint
profiles and the actual original state, before any graph tie. -/
theorem action_segment_mem_iff {reference δ M : ℝ}
    {χ : Space S.slow.count} {η : Space S.ordinaryDimension}
    {R : SegmentFieldRoom S reference χ η δ M} (Q : SegmentKernel R)
    (x : Space a) (s h : ℝ) :
    segmentPoint C x reference s h ∈ Q.room.domain ↔
      let (q, Q₀, δ₀, _, e, d, _, _) := C.layout x
      Q.room.thr < h ∧
      ‖additiveLeftProfiles S.left S.leftPower q δ₀ (additiveBActionPoint C x s) e‖ < Q.room.amp ∧
      ‖additiveRightProfiles S.right S.rightPower q Q₀ δ₀
        (additiveBActionPoint C x (s + h)) d‖ < Q.room.amp ∧
      |additiveBActionState C x s - reference| < Q.room.inRad ∧
      ‖(segmentLayout C x reference s h).2.2.2.2 - normalCenter S χ η δ M‖ < Q.room.pSlack := by
  have hL := segmentPoint_layout C x reference s h
  change (_, _, _, _, _) = _ at hL
  have hq := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.1) hL
  have he := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.2.1) hL
  have hd := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.2.2.1) hL
  have hz := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.2.2.2.1) hL
  have hp := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.2.2.2.2) hL
  dsimp only at hq he hd hz hp
  change (Q.room.thr < layerRate S.left.count S.right.count (parameterCount S) _ ∧
    ‖Hilbert16.TerminalAnnuli.layerLeft S.left.count S.right.count (parameterCount S) _‖ < Q.room.amp ∧
    ‖Hilbert16.TerminalAnnuli.layerRight S.left.count S.right.count (parameterCount S) _‖ < Q.room.amp ∧
    |layerInput S.left.count S.right.count (parameterCount S) _ - 0| < Q.room.inRad ∧
    ‖layerParam S.left.count S.right.count (parameterCount S) _ - normalCenter S χ η δ M‖ < Q.room.pSlack) ↔ _
  rw [hq, he, hd, hz, hp]
  simp only [segmentLayout, sub_zero]

end Hilbert16.RawPackets.AdditiveBActionNormalization
