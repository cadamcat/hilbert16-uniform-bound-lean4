import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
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
import Hilbert16.CleanRoom.Tools.PromotionComparableBounds
import Hilbert16.CleanRoom.TrackAmbientHit
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.WidthDerivative
/-! # Two-sided comparison at the chosen physical promotion width

The zero section and the physical hit have the same records and
free inputs. The small physical feedback gives a two-sided
comparison in the calibrated width. This pays the fixed power
conversion of the measured center bounds. Source:
`05-elimination.tex:120–135,383–401,836–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)
  {d l : ℕ} {a : Space l} {q : Promotion l I.m I.k} {ξ : Fin e}

/-- The selected physical and zero-section widths are comparable in
both directions on the same recorded center hit. -/
theorem promotion_reference_two_sided (calculus : Packages.FormulaPacketClosure source)
    (mode : R.mode = .promotion d a q ξ) (cal : R.Calibrated) :
    ∀ᶠ i in atTop, R.hitScale i ≤ 2 * R.referenceTransverse i ∧ R.referenceTransverse i ≤ 2 * R.hitScale i := by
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
    simp only [Function.comp_apply,sub_sub_sub_cancel_right]
    rfl
  have bound := R.regular.derivative_segment calculus R.power_pos R.ambientHit_tracks
    R.ambientHit_inside fixed near (by norm_num : (0 : ℝ) < 1 / 4)
  rw [Calibrated,mode] at cal
  have lt : |lateralSign q.sign| < 2 := by cases q.sign <;> norm_num [lateralSign]
  filter_upwards [bound,(R.hitScale_limits calculus).1,cal.abs.eventually (gt_mem_nhds lt)] with i hb hp hs
  have small : |R.physicalWidth (R.referenceIndex i)| ≤ 2 * R.hitScale i := by
    rw [abs_div,abs_of_pos hp] at hs
    exact ((div_lt_iff₀ hp).mp hs).le
  have diff : dist (R.referenceTransverse i) (R.hitScale i) ≤ 1 / 4 * (2 * R.hitScale i) := by
    rw [← R.zeroHit_width]
    exact hb.2.2.trans (mul_le_mul_of_nonneg_left ((R.anchor_section_dist i).trans small) (by norm_num))
  rw [Real.dist_eq] at diff
  exact ⟨by linarith [(abs_le.mp diff).1],by linarith [(abs_le.mp diff).2]⟩

/-- An exact physical magnitude at the measured reference clock
pays a fixed two-sided power conversion to the zero-section width. -/
theorem comparable_reference_of_calibration (calculus : Packages.FormulaPacketClosure source)
    (mode : R.mode = .promotion d a q ξ) (cal : R.Calibrated) (ref : NumericalWidth)
    (physical : ∀ᶠ i in atTop, |R.physicalWidth (R.referenceIndex i)| = ref.value i) :
    ∀ᶠ i in atTop, 0 < R.referenceTransverse i ∧ R.referenceTransverse i ≤ 1 ∧
      0 < ref.value i ∧ R.referenceTransverse i^2 ≤ ref.value i ∧ (ref.value i)^2 ≤ R.referenceTransverse i := by
  have ratio := cal
  rw [Calibrated,mode] at ratio
  have absSign : |lateralSign q.sign| = 1 := by cases q.sign <;> norm_num [lateralSign]
  have conv := ratio.abs
  rw [absSign] at conv
  obtain ⟨unit,lim⟩ := R.reference_scale calculus
  filter_upwards [R.promotion_reference_two_sided calculus mode cal,physical,
    conv.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
    conv.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1)),(R.hitScale_limits calculus).1,
    unit,lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    ref.tends_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with i htwo hp hhi hlo hw hu hs ht
  rw [abs_div,abs_of_pos hw,hp] at hhi hlo
  have upper := (div_lt_iff₀ hw).mp hhi
  have lower := (lt_div_iff₀ hw).mp hlo
  have first : R.referenceTransverse i ≤ 4 * ref.value i := by linarith [htwo.2]
  have second : ref.value i ≤ 4 * R.referenceTransverse i := by linarith [htwo.1]
  refine ⟨hu.1,hu.2,ref.positive i,?_,?_⟩
  · calc R.referenceTransverse i^2 ≤ (1/4)*R.referenceTransverse i := by nlinarith [mul_le_mul_of_nonneg_right hs.le hu.1.le]
      _ ≤ ref.value i := by linarith
  · calc (ref.value i)^2 ≤ (1/4)*ref.value i := by nlinarith [mul_le_mul_of_nonneg_right ht.le (ref.positive i).le]
      _ ≤ R.referenceTransverse i := by linarith

#print axioms promotion_reference_two_sided
#print axioms comparable_reference_of_calibration

end Hilbert16.CleanRoom.LiftRequest
