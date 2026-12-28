import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SideParameters
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Admission and transfer of an actual original middle segment

The original whole-interval estimate supplies the independent endpoint
amplitudes and input state. The same source room then identifies its
transfer with the original endpoint state.
Source: 10-terminal.tex:530–555,890–945,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  {reference δ M : ℝ} {χ : Space S.slow.count} {η : Space S.ordinaryDimension}
  {R : SegmentFieldRoom S reference χ η δ M}

/-- The same actual source is admitted, gives the original transfer, and
retains strict room at every nonclock endpoint argument. -/
def OriginalSegmentSourceFacts (Q : SegmentKernel R) (x : Space a) (s h : ℝ) : Prop :=
  segmentPoint C x reference s h ∈ Q.room.domain ∧
  Q.room.kernel.transfer (segmentPoint C x reference s h) =
    additiveBActionState C x (s + h) - reference ∧
  ‖(segmentLayout C x reference s h).2.1‖ ≤ Q.room.amp / 2 ∧
  ‖(segmentLayout C x reference s h).2.2.1‖ ≤ Q.room.amp / 2 ∧
  |(segmentLayout C x reference s h).2.2.2.1| ≤ Q.room.inRad / 2

/-- A whole original middle estimate proves actual independent admission
and the exact original transfer for every retained subsegment. -/
theorem original_segment_source_of_middle (Q : SegmentKernel R)
    {x : Space a} (hx : x ∈ K.domain) (T s h : ℝ) (hT : 0 ≤ T)
    (hs : T ≤ s) (hh : 0 ≤ h) (hend : s + h ≤ additiveBActionLength C x - T)
    (hclock : Q.room.thr < h)
    (hparameter : ‖(segmentLayout C x reference s h).2.2.2.2 -
      normalCenter S χ η δ M‖ < Q.room.pSlack)
    (hmiddle : ∀ u ∈ Icc T (additiveBActionLength C x - T),
      |additiveBActionState C x u - reference| < Q.room.inRad / 2 ∧
      ‖additiveLeftProfiles S.left S.leftPower (C.layout x).1 (C.layout x).2.2.1
        (additiveBActionPoint C x u) (C.layout x).2.2.2.2.1‖ < Q.room.amp / 2 ∧
      ‖additiveRightProfiles S.right S.rightPower (C.layout x).1 (C.layout x).2.1
        (C.layout x).2.2.1 (additiveBActionPoint C x u) (C.layout x).2.2.2.2.2.1‖ <
          Q.room.amp / 2) :
    OriginalSegmentSourceFacts C Q x s h := by
  have hstart := hmiddle s ⟨hs, (le_add_of_nonneg_right hh).trans hend⟩
  have hfinal := hmiddle (s + h) ⟨hs.trans (le_add_of_nonneg_right hh), hend⟩
  have had : segmentPoint C x reference s h ∈ Q.room.domain := by
    apply (action_segment_mem_iff C Q x s h).mpr
    rcases hl : C.layout x with ⟨q, Q₀, δ₀, χ₀, e, d, z, η₀⟩
    simp only [hl] at hstart hfinal ⊢
    exact ⟨hclock, hstart.2.1.trans (half_lt_self Q.room.amp_pos),
      hfinal.2.2.trans (half_lt_self Q.room.amp_pos),
      hstart.1.trans (half_lt_self Q.room.inRad_pos), hparameter⟩
  have hstate : ∀ t ∈ Icc (0 : ℝ) 1,
      |additiveBActionState C x (s + h * t) - reference| < R.spec.base.stateBound := by
    intro t ht
    have hu : s + h * t ∈ Icc T (additiveBActionLength C x - T) := by
      constructor
      · exact hs.trans (le_add_of_nonneg_right (mul_nonneg hh ht.1))
      · have hp := mul_le_mul_of_nonneg_left ht.2 hh
        linarith only [hend, hp]
    exact (hmiddle _ hu).1.trans
      ((half_lt_self Q.room.inRad_pos).trans Q.room.inRad_lt_bound)
  have htransfer : Q.room.kernel.transfer (segmentPoint C x reference s h) =
      additiveBActionState C x (s + h) - reference := by
    have ht := original_segment_transfer C R hx Q (hT.trans hs) hh
      (hend.trans (sub_le_self _ hT)) had hstate
    simpa only [LayerRoom.kernel_transfer] using! ht
  unfold OriginalSegmentSourceFacts
  rcases hl : C.layout x with ⟨q, Q₀, δ₀, χ₀, e, d, z, η₀⟩
  simp only [segmentLayout, hl] at hstart hfinal ⊢
  exact ⟨had, htransfer, hstart.2.1.le, hfinal.2.2.le, hstart.1.le⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
