import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PromotedWidth
import Hilbert16.CleanRoom.ReferenceRoom
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.ThicknessReference
import Hilbert16.CleanRoom.Tools.FixedThicknessCorrection
import Hilbert16.CleanRoom.TrackAmbientHit
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.WidthDerivative
/-! # Calibrating the negligible physical coordinate at the corrected hit

The physical input differs from the actual zero section only in
its transverse slot. A width power that is large enough at the
zero section remains comparable at that hit, and the negligible
transverse ratio tends to zero there. This uses the width at the
physical hit itself rather than an uncorrected reference value.
Source: `05-elimination.tex:389–400,870–898,931–950`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A transverse value negligible in the actual zero-section width
calibrates every prescribed positive thickness power at its desired
physical point. -/
theorem thickness_calibrates_of_reference_negligible (R : LiftRequest X I L)
    (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {a : Space l} {floor : ThicknessFloor d l I.m I.k}
    (mode : R.mode = .thickness a 0 floor)
    (small : ∀ᶠ i in atTop, |R.physicalWidth (R.referenceIndex i)| ≤ R.referenceWidth i ^ (floor.power+1)) :
    R.Calibrated ∧ Tendsto (fun i => R.physicalWidth (R.referenceIndex i) / R.hitScale i) atTop (𝓝 0) := by
  let old := R.augmented.2.2.2.1.trans C.earlier
  have fixed : ∀ᶠ i in atTop, R.zeroHit i ∈ frozenSlice id R.ambientHit i :=
    Eventually.of_forall fun i j => (R.ambientHit_free i j).symm
  have near : Tendsto (fun i => R.zeroHit i - R.ambientHit i) atTop (𝓝 0) := by
    have left := old.tracks_anchors.tendsto_sub I.anchors.ordinary_converges
    have right := R.ambientHit_tracks.tendsto_sub I.anchors.ordinary_converges
    rw [show R.referenceIndex = I.indexAt D old from funext R.referenceIndex_eq] at right
    have both := left.sub right
    rw [sub_zero] at both
    exact both.congr fun i => by simp only [Function.comp_apply,sub_sub_sub_cancel_right]; rfl
  have bound := R.regular.derivative_segment calculus R.power_pos R.ambientHit_tracks
    R.ambientHit_inside fixed near (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨refPos,refLim⟩ := R.selected_width_limits calculus
  have pwr : R.mode.power = floor.power := by rw [mode]; rfl
  have loss : ∀ᶠ i in atTop, |R.physicalWidth (R.referenceIndex i) / R.hitScale i| ≤ 2 * R.referenceWidth i := by
    filter_upwards [bound,small,refPos,refLim.eventually (gt_mem_nhds zero_lt_one),(R.hitScale_limits calculus).1]
      with i hb hs hr hsmall hp
    have eq : R.referenceTransverse i = R.referenceWidth i ^ floor.power := by unfold referenceTransverse; rw [pwr]
    rw [pow_succ,← eq] at hs
    have refNonneg : 0 ≤ R.referenceTransverse i := by rw [eq]; exact pow_nonneg hr.le _
    have physical : |R.physicalWidth (R.referenceIndex i)| ≤ R.referenceTransverse i :=
      hs.trans (mul_le_of_le_one_right refNonneg hsmall.le)
    have diff : dist (R.referenceTransverse i) (R.hitScale i) ≤ (1/4) * R.referenceTransverse i := by
      rw [← R.zeroHit_width] at physical ⊢
      exact hb.2.2.trans (mul_le_mul_of_nonneg_left ((R.anchor_section_dist i).trans physical) (by norm_num))
    rw [Real.dist_eq] at diff
    have pay : R.referenceTransverse i ≤ 2 * R.hitScale i := by linarith [(abs_le.mp diff).2,(abs_le.mp diff).1]
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hs.trans ((mul_le_mul_of_nonneg_right pay hr.le).trans_eq (by ring))
  have lim : Tendsto (fun i => R.physicalWidth (R.referenceIndex i) / R.hitScale i) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [mul_zero] using refLim.const_mul 2)
    simpa only [Real.norm_eq_abs] using loss
  refine ⟨?_,lim⟩
  rw [Calibrated,mode]
  exact lim

#print axioms thickness_calibrates_of_reference_negligible

end Hilbert16.CleanRoom.LiftRequest
