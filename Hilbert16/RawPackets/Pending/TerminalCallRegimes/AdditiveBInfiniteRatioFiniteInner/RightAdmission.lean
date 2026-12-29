import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightSource
/-! # Admission and exact transfer on the original right fraction

The independent source is fixed before the terminal cut. The original
middle estimates then supply its complete state tube and both full fast
amplitudes, with strict margins at the selected independent arguments.
Source: 10-terminal.tex:973–1029; 11-counting.tex:734–778.
-/

noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

theorem right_point_mem_iff {reference δ M : ℝ} {χ : Space S.slow.count}
    {η : Space S.ordinaryDimension} {R : SegmentFieldRoom S reference χ η δ M}
    (Q : SegmentKernel R) (x : Space a) (k : ℕ) (T : ℝ) :
    segmentPoint C x reference (rightStart C x k) (rightActionLength C x k T) ∈ Q.room.domain ↔
      let (q, Q₀, δ₀, _, e, d, _, _) := C.layout x
      Q.room.thr < rightActionLength C x k T ∧
      ‖additiveLeftProfiles S.left S.leftPower q δ₀
        (additiveBActionPoint C x (rightStart C x k)) e‖ < Q.room.amp ∧
      ‖additiveRightProfiles S.right S.rightPower q Q₀ δ₀
        (additiveBActionPoint C x (additiveBActionLength C x - T)) d‖ < Q.room.amp ∧
      |additiveBActionState C x (rightStart C x k) - reference| < Q.room.inRad ∧
      ‖rightParameters C x k T - normalCenter S χ η δ M‖ < Q.room.pSlack := by
  have h := segmentPoint_layout C x reference (rightStart C x k) (rightActionLength C x k T)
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
    ‖layerParam S.left.count S.right.count (parameterCount S) _ - normalCenter S χ η δ M‖ < Q.room.pSlack) ↔ _
  rw [hq, he, hd, hz, hp, right_segment_parameters C]
  have hsum : rightStart C x k + rightActionLength C x k T = additiveBActionLength C x - T := by
    unfold rightActionLength
    ring
  simp only [segmentLayout, hsum, sub_zero]

variable {C}

end Hilbert16.RawPackets.AdditiveBActionNormalization
