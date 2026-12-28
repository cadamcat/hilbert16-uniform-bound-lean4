import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActionLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SlowLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Actual independent coordinates of a middle action segment

The ordinary copies and admission inequalities refer to the same chosen
normalized kernel. Source: 10-terminal.tex:530–555,973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
  (C : AdditiveBCertificate K S)

def middleParameters (x : Space a) (T : ℝ) : Space (parameterCount S) :=
  normalCenter S (middleSlow C x T) (C.layout x).2.2.2.2.2.2.2
    ((C.layout x).2.2.1 / (additiveBActionPoint C x T / (C.layout x).1))
    ((additiveBActionLength C x - 2 * T) / additiveBActionPoint C x T)

theorem middle_segment_parameters (x : Space a) (reference T : ℝ) :
    (segmentLayout C x reference T (additiveBActionLength C x - 2 * T)).2.2.2.2 =
      middleParameters C x T := by
  have ht : T + (additiveBActionLength C x - 2 * T) = additiveBActionLength C x - T := by ring
  simp only [segmentLayout, middleParameters, middleSlow, ht]

theorem middleParameters_tendsto (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    {δ₀ ratio : ℝ} {χ₀ : Space S.slow.count} {η₀ : Space S.ordinaryDimension}
    (hδ : Tendsto (fun n => (C.layout (x n)).2.2.1) atTop (𝓝 δ₀))
    (hδ₀ : |δ₀| < 1 / 4)
    (hratio : Tendsto (fun n => additiveBActionLength C (x n) /
      (C.layout (x n)).1) atTop (𝓝 ratio)) (hratio₀ : 0 ≤ ratio)
    (hχ : Tendsto (fun n => endpointSlow C (x n)) atTop (𝓝 χ₀))
    (hη : Tendsto (fun n => (C.layout (x n)).2.2.2.2.2.2.2) atTop (𝓝 η₀))
    (T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun n => middleParameters C (x n) T) atTop
      (𝓝 (normalCenter S χ₀ η₀ δ₀ ratio)) := by
  have hslow := middleSlow_tendsto C x hx hq hδ hδ₀ hratio hratio₀ hχ T hT
  have hscalar := middle_scalar_controls_tendsto C x hx hq hδ hδ₀ hratio T
  exact normalCenter_tendsto hslow hη hscalar.1 hscalar.2

/-- Admission is tested on the actual full endpoint amplitudes, shifted
original state and independent ordinary copies. -/
theorem middle_point_mem_iff {reference δ ratio : ℝ}
    {χ : Space S.slow.count} {η : Space S.ordinaryDimension}
    {R : SegmentFieldRoom S reference χ η δ ratio} (Q : SegmentKernel R)
    (x : Space a) (T : ℝ) :
    segmentPoint C x reference T (additiveBActionLength C x - 2 * T) ∈ Q.room.domain ↔
      let (q, Q₀, δ₀, _, e, d, _, _) := C.layout x
      Q.room.thr < additiveBActionLength C x - 2 * T ∧
      ‖additiveLeftProfiles S.left S.leftPower q δ₀ (additiveBActionPoint C x T) e‖ < Q.room.amp ∧
      ‖additiveRightProfiles S.right S.rightPower q Q₀ δ₀
        (additiveBActionPoint C x (additiveBActionLength C x - T)) d‖ < Q.room.amp ∧
      |additiveBActionState C x T - reference| < Q.room.inRad ∧
      ‖middleParameters C x T - normalCenter S χ η δ ratio‖ < Q.room.pSlack := by
  have h := segmentPoint_layout C x reference T (additiveBActionLength C x - 2 * T)
  change (_, _, _, _, _) = _ at h
  have hq := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.1) h
  have he := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.2.1) h
  have hd := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.2.2.1) h
  have hz := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.2.2.2.1) h
  have hp := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.2.2.2.2) h
  dsimp only at hq he hd hz hp
  change (Q.room.thr < layerRate S.left.count S.right.count (parameterCount S) _ ∧
    ‖Hilbert16.TerminalAnnuli.layerLeft S.left.count S.right.count (parameterCount S) _‖ < Q.room.amp ∧
    ‖Hilbert16.TerminalAnnuli.layerRight S.left.count S.right.count (parameterCount S) _‖ < Q.room.amp ∧
    |layerInput S.left.count S.right.count (parameterCount S) _ - 0| < Q.room.inRad ∧
    ‖layerParam S.left.count S.right.count (parameterCount S) _ - normalCenter S χ η δ ratio‖ <
      Q.room.pSlack) ↔ _
  rw [hq, he, hd, hz, hp, middle_segment_parameters C]
  have ht : T + (additiveBActionLength C x - 2 * T) = additiveBActionLength C x - T := by ring
  simp only [segmentLayout, ht, sub_zero]

end Hilbert16.RawPackets.AdditiveBActionNormalization
