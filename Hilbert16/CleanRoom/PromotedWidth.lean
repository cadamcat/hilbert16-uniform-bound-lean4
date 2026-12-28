import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.ApproximateAnchor
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReferenceRoom
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.ThicknessReference
import Hilbert16.CleanRoom.TrackAmbientHit
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.WidthDerivative
/-! # The width at the desired physical coordinate in a promotion

Compare the physical hit with the zero section at the very same
center records. The derivative of the positive width power is small
on the segment, and the calibrated physical coordinate is at most
twice the width there. This comparison transfers the order of the
calibration error to the selected reference width.
Source: `05-elimination.tex:120–135,245–252,383–400,847–864`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

theorem anchor_section_dist (R : LiftRequest X I L) (i : ℕ) :
    dist (R.zeroHit i) (R.ambientHit i) ≤ |R.physicalWidth (R.referenceIndex i)| := by
  refine (dist_pi_le_iff (abs_nonneg _)).mpr fun j => ?_
  rcases R.augmented.cases_index j with rfl | ⟨l, rfl⟩
  · obtain ⟨_, _, _, _, zero⟩ :=
      Endpoint.restrict_inputAt R.augmented.2.2.2.1 R.augmented.2.2.2.2
    apply le_of_eq
    rw [zeroHit, Endpoint.inputAt_trans R.augmented.2.2.2.1 C.earlier, Function.comp_apply,
      zero _ _ rfl, SectionOf.transverseIndex, R.ambientHit_ordinary, Fin.val_cast, Fin.val_last, ite_eq_left rfl,
      Real.dist_eq, zero_sub, abs_neg, physicalWidth]
  · change dist (R.zeroHit i (R.ambientSlot l)) (R.ambientHit i (R.ambientSlot l)) ≤ _
    rw [R.zeroHit_slot, R.ambientHit_slot, dist_self]
    exact abs_nonneg _

theorem promotion_scale_bound (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {a : Space l} {q : Promotion l I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d a q ξ) (cal : R.Calibrated) :
    ∀ᶠ i in atTop, R.hitScale i ≤ 2 * R.referenceTransverse i := by
  let old := R.augmented.2.2.2.1.trans C.earlier
  have fixed : ∀ᶠ i in atTop, R.zeroHit i ∈ frozenSlice id R.ambientHit i :=
    Eventually.of_forall fun i j => (R.ambientHit_free i j).symm
  have near : Tendsto (fun i => R.zeroHit i - R.ambientHit i) atTop (𝓝 0) := by
    have left := old.tracks_anchors.tendsto_sub I.anchors.ordinary_converges
    have right := R.ambientHit_tracks.tendsto_sub I.anchors.ordinary_converges
    rw [show R.referenceIndex = I.indexAt D old from funext R.referenceIndex_eq] at right
    have both := left.sub right
    rw [sub_zero] at both
    refine both.congr fun i => ?_
    simp only [Function.comp_apply, sub_sub_sub_cancel_right]
    rfl
  have bound := R.regular.derivative_segment calculus R.power_pos R.ambientHit_tracks
    R.ambientHit_inside fixed near (by norm_num : (0 : ℝ) < 1 / 4)
  rw [Calibrated, mode] at cal
  have lt : |lateralSign q.sign| < 2 := by
    unfold lateralSign
    split <;> norm_num
  filter_upwards [bound, (R.hitScale_limits calculus).1, cal.abs.eventually (gt_mem_nhds lt)]
    with i hb hp hs
  have small : |R.physicalWidth (R.referenceIndex i)| ≤ 2 * R.hitScale i := by
    rw [abs_div, abs_of_pos hp] at hs
    exact ((div_lt_iff₀ hp).mp hs).le
  have diff : dist (R.referenceTransverse i) (R.hitScale i) ≤ 1 / 4 * (2 * R.hitScale i) := by
    rw [← R.zeroHit_width]
    exact hb.2.2.trans (mul_le_mul_of_nonneg_left ((R.anchor_section_dist i).trans small) (by norm_num))
  rw [Real.dist_eq] at diff
  linarith [(abs_le.mp diff).1]

#print axioms anchor_section_dist
#print axioms promotion_scale_bound

end Hilbert16.CleanRoom.LiftRequest
