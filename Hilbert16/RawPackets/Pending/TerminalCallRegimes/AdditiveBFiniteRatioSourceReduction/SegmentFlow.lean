import Hilbert16.TerminalModels.BoundedActionTime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentArguments
/-! # Exact original-state equation in normalized additive coordinates

On the independent analytic room, translating the original state gives
the same zero-base one-rate equation. Source: 10-terminal.tex:521–555,936–945.
-/

noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

/-- No new flow is used to define the state: the original segment
itself satisfies the independent normalized equation. -/
theorem original_segment_derivative {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) {x : Space a} (hx : x ∈ K.domain)
    (reference : ℝ) {s h t : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hend : s + h ≤ additiveBActionLength C x) (ht : t ∈ Icc (0 : ℝ) 1)
    (hroom : complexify (segmentArguments C x reference s h t
      (additiveBActionState C x (s + h * t))) ∈ (field S reference).domain) :
    HasDerivAt (fun v : ℝ => additiveBActionState C x (s + h * v) - reference)
      (h * (field S reference).realValue (segmentArguments C x reference s h t
        (additiveBActionState C x (s + h * t)))) t := by
  have hd := (additiveB_action_segment_derivative C hx hs hh hend ht).sub_const reference
  rw [field_realValue S reference _ hroom,
    segmentArguments_source C hx reference s h t _ hs hh ht.1]
  have hspeed := action_point_speed C hx hs hh ht.1
  simp only [segmentArguments, realTimeArgument, control_pack, time_pack,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← hspeed, ← mul_assoc]
  exact hd

end Hilbert16.RawPackets.AdditiveBActionNormalization
