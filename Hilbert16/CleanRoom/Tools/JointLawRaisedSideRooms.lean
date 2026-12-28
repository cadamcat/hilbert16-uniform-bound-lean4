import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.SharedAngularRooms
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideAnchorMargins
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideAtOldContour
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideGeometry
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideInwardBuffer
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideWidthPayments
import Hilbert16.FlagContours.Slice
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedStateContinueRetained
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.ReadinessClosure
/-! # Quantitative coupled rooms at the raised side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Set
open Hilbert16.Separation (atHeight_signedHeight continuous_path_rate)
open scoped BigOperators
open private AngularGeometry.enlargeConstant from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedStateContinueRetained
open private enlargeBuffer from Hilbert16.CleanRoom.Calculus.SharedAngularRooms

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

private def inwardBase (G : AngularGeometry P) (c : ℝ) (power : ℕ)
    (hc : G.constant ≤ c) (hp : G.bufferPower ≤ power) : AngularGeometry P :=
  enlargeBuffer (AngularGeometry.enlargeConstant G c hc) power hp

/-- All analytic side data are supplied on the original rooms. The
common geometric layout only reads the side height, clearance and
barrier at the actual chosen power.
Source: 02-flags.tex:581–630,659–697; 03-separation.tex:43–54,91–112. -/
structure PaidInwardSideFamily (G : AngularGeometry P) (cut w c K : ℝ) where
  height : Bool → Fin m → ℝ → ℝ
  continuous : ∀ sign j, Continuous (height sign j)
  height_le : ∀ sign j u, cut ≤ u → height sign j u ≤ (G.room sign j).side u
  clearance : ∀ sign j u, cut ≤ u → height sign j u = (G.room sign j).side u ∨
    4 * (G.epsilon j / (c * (P.rate j u) ^ 2)) ≤ height sign j u - (G.room sign j).good u
  defining : Bool → Fin m → ℂ → ℂ
  zero : ∀ sign j u, cut ≤ u → (defining sign j (atHeight sign u (height sign j u))).re = 0
  approximate : ∀ sign j z, cut ≤ z.re → z ∈ (G.room sign j).domain →
    ‖defining sign j z - (G.determination sign j).barrier j w K z‖ ≤ G.error.value z.re
  positive : ∀ sign j u t, cut ≤ u → atHeight sign u t ∈ (G.room sign j).domain →
    -(1 / P.rate j u) ≤ t → t < height sign j u → 0 < (defining sign j (atHeight sign u t)).re
  buffer : ∀ sign j z, cut ≤ z.re → z ∈ (G.room sign j).domain →
    -(1 / P.rate j z.re) ≤ signedHeight sign z → signedHeight sign z ≤ height sign j z.re →
    w * (∑ l ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale l z).re) +
      P.scale j z.re / (c * Real.rpow (P.referenceLog j z.re) (K + 1)) ≤
        ((G.determination sign j).scale j z).re

/-- The selected side profile and finite width budgets give actual
coupled rooms inside the original angular domains.
Source: 02-flags.tex:581–630,659–697; 03-separation.tex:43–54,91–112,142–147. -/
theorem PaidInwardSideFamily.toRooms (G : AngularGeometry P) {cut w c K : ℝ} {power : ℕ}
    (cutInside : G.commonStart < cut) (weight : G.sideWeight ≤ w)
    (constant : 2 * G.constant ≤ c) (buffer : G.bufferPower ≤ power)
    (hK : 2 ≤ K) (hK' : K ≤ 4)
    (paid : ∀ j u, cut ≤ u → 11 ≤ P.referenceLog j u ∧
      P.rate j u ≤ G.epsilon j * (1 + P.referenceLog j u) ^ power)
    (side : PaidInwardSideFamily G cut w c K) :
    ∃ S : InwardSideRooms (inwardBase G c power (by linarith [G.constant_positive]) buffer) cut w K,
      (∀ sign j u, cut < u →
        (S.room sign j).upper u = (S.room sign j).side u + 2 * (S.room sign j).sideWidth u ∧
        (S.room sign j).sideWidth u = 1 / (c * P.rate j u * (1 + P.referenceLog j u) ^ power) ∧
        (S.room sign j).collarWidth u = G.epsilon j / (c * (P.rate j u) ^ 2)) ∧
      ∀ sign (j : Fin m), j.val = 0 → ∀ u, cut < u →
        -(1 / P.rate j u) ≤ (S.room sign j).lower u := by
  have hc : G.constant ≤ c := by linarith [G.constant_positive]
  have cpos : 0 < c := G.constant_positive.trans_le hc
  let base := inwardBase G c power hc buffer
  have old sign j u (past : cut ≤ u) : (G.room sign j).start < u :=
    (G.common_start sign j).trans_lt (cutInside.trans_le past)
  let height := side.height
  have heightContinuous := side.continuous
  let time (u : ℝ) := max cut u
  let speed (j : Fin m) (u : ℝ) := P.rate j (time u)
  let log (j : Fin m) (u : ℝ) := 1 + P.referenceLog j (time u)
  let collar (j : Fin m) (u : ℝ) := G.epsilon j / (c * speed j u ^ 2)
  let sideWidth (j : Fin m) (u : ℝ) := 1 / (c * speed j u * log j u ^ power)
  have timeContinuous : Continuous time := continuous_const.max continuous_id
  have speedContinuous j : Continuous (speed j) := (continuous_path_rate P j).comp timeContinuous
  have logContinuous j : Continuous (log j) := continuous_const.add
    ((P.referenceLog_smooth j).continuous.comp timeContinuous)
  have speedPos j u : 0 < speed j u := G.rates_positive true j (time u) (old true j _ (le_max_left _ _))
  have collarContinuous j : Continuous (collar j) := continuous_const.div
    (continuous_const.mul ((speedContinuous j).pow 2)) (fun u => by positivity [speedPos j u])
  have sideWidthContinuous j : Continuous (sideWidth j) := continuous_const.div
    ((continuous_const.mul (speedContinuous j)).mul ((logContinuous j).pow power)) (fun u => by
      have logPos : 0 < log j u := by
        have h := (paid j (time u) (le_max_left _ _)).1
        dsimp only [log]
        linarith
      have s := speedPos j u
      positivity)
  have widths sign j u (past : cut ≤ u) :
      0 < collar j u ∧ 0 < sideWidth j u ∧ sideWidth j u ≤ collar j u ∧
        collar j u ≤ (G.room sign j).collarWidth u ∧ 2 * sideWidth j u ≤ (G.room sign j).sideWidth u := by
    simpa only [collar, sideWidth, speed, log, time, max_eq_right past] using
      inwardSide_widths G sign j u (old sign j u past) constant buffer (paid j u past).2
  let lower (sign : Bool) (j : Fin m) (u : ℝ) :=
    if hj : 0 < j.val then
      (G.room sign ⟨j.val - 1, by omega⟩).good u - collar ⟨j.val - 1, by omega⟩ u
    else max ((G.room sign j).lower u) (-(1 / speed j u))
  have lowerContinuous sign j : Continuous (lower sign j) := by
    by_cases hj : 0 < j.val
    · let prev : Fin m := ⟨j.val - 1, by omega⟩
      simp only [lower, dite_eq_left hj]
      apply continuous_iff_continuousAt.mpr
      intro u
      exact (G.room sign prev).continuous_good.continuousAt.sub (collarContinuous prev).continuousAt
    · simpa only [lower, dite_eq_right hj, Pi.neg_apply, Pi.div_apply] using
        (G.room sign j).continuous_lower.max (continuous_const.div (speedContinuous j)
          (fun u => (speedPos j u).ne')).neg
  have lowerLe sign j u (past : cut < u) : (G.room sign j).lower u ≤ lower sign j u := by
    by_cases hj : 0 < j.val
    · simp only [lower, dite_eq_left hj, G.entering_boundary sign j hj u (cutInside.trans past)]
      exact sub_le_sub_left (widths sign _ u past.le).2.2.2.1 _
    · simp only [lower, dite_eq_right hj]
      exact le_max_left _ _
  have floor sign j u (past : cut < u) : -(1 / P.rate j u) ≤ lower sign j u := by
    by_cases hj : 0 < j.val
    · let prev : Fin m := ⟨j.val - 1, by omega⟩
      obtain ⟨good, small⟩ := (G.room sign prev).collar_small u (old sign prev u past.le)
      have narrow := (widths sign prev u past.le).2.2.2.1
      have rate := G.rates_positive sign j u (old sign j u past.le)
      have neg : -(1 / P.rate j u) < 0 := neg_neg_of_pos (one_div_pos.mpr rate)
      simp only [lower, dite_eq_left hj]
      change _ ≤ (G.room sign prev).good u - collar prev u
      linarith only [good, small, narrow, neg]
    · simp only [lower, dite_eq_right hj]
      simpa only [speed, time, max_eq_right past.le] using
        (le_max_right ((G.room sign j).lower u) (-(1 / speed j u)))
  have gap sign j u (past : cut < u) :
      (G.room sign j).good u + collar j u < height sign j u - sideWidth j u := by
    have ws := widths sign j u past.le
    rcases side.clearance sign j u past.le with remains | inside
    · rw [show height sign j u = _ from remains]
      have middle := ((G.room sign j).ordered u (old sign j u past.le)).2.1
      linarith only [middle, ws.2.2.2.1, ws.2.2.2.2, (G.room sign j).side_positive u (old sign j u past.le)]
    · have h : 4 * collar j u ≤ height sign j u - (G.room sign j).good u := by
        simpa only [collar, speed, time, max_eq_right past.le] using inside
      linarith only [ws.1, ws.2.2.1, h]
  let room (sign : Bool) (j : Fin m) : BandRoom sign := {
    start := cut
    lower := lower sign j
    good := (G.room sign j).good
    side := height sign j
    upper := fun u => height sign j u + 2 * sideWidth j u
    collarWidth := collar j
    sideWidth := sideWidth j
    continuous_lower := lowerContinuous sign j
    continuous_good := (G.room sign j).continuous_good
    continuous_side := heightContinuous sign j
    continuous_upper := (heightContinuous sign j).add (continuous_const.mul (sideWidthContinuous j))
    smooth_good := (G.room sign j).smooth_good.mono (fun u hu => old sign j u (le_of_lt hu))
    collar_positive := fun u past => (widths sign j u past.le).1
    side_positive := fun u past => (widths sign j u past.le).2.1
    collar_small := fun u past => ⟨((G.room sign j).collar_small u (old sign j u past.le)).1,
      (widths sign j u past.le).2.2.2.1.trans_lt ((G.room sign j).collar_small u (old sign j u past.le)).2⟩
    ordered := fun u past => ⟨by
      have ws := widths sign j u past.le
      have original := (G.room sign j).ordered u (old sign j u past.le)
      have small := (G.room sign j).collar_small u (old sign j u past.le)
      by_cases hj : 0 < j.val
      · let prev : Fin m := ⟨j.val - 1, by omega⟩
        have next : prev.val + 1 < m := by dsimp [prev]; omega
        have same : (⟨prev.val + 1, next⟩ : Fin m) = j := by apply Fin.ext; dsimp [prev]; omega
        have nest := G.contours_nested sign prev next u (cutInside.trans past)
        rw [same] at nest
        have oldPrev := (G.room sign prev).ordered u (old sign prev u past.le)
        have collarPrev := (G.room sign prev).collar_positive u (old sign prev u past.le)
        have widthPrev := (G.room sign prev).side_positive u (old sign prev u past.le)
        simp only [lower, dite_eq_left hj]
        change (G.room sign prev).good u - collar prev u < _
        linarith only [nest, oldPrev.2.1, widthPrev, collarPrev, ws.2.2.2.1, (widths sign prev u past.le).1]
      · simp only [lower, dite_eq_right hj]
        apply max_lt
        · exact original.1.trans_le (sub_le_sub_left ws.2.2.2.1 _)
        · have negative := neg_neg_of_pos (one_div_pos.mpr (speedPos j u))
          linarith only [negative, small.1, small.2, ws.2.2.2.1],
      gap sign j u past,
      by linarith only [(widths sign j u past.le).2.1]⟩ }
  have upperLe sign j u (past : cut < u) : (room sign j).upper u ≤ (G.room sign j).upper u := by
    have h := (widths sign j u past.le).2.2.2.2
    have oldUpper := ((G.room sign j).ordered u (old sign j u past.le)).2.2
    change height sign j u + 2 * sideWidth j u ≤ _
    linarith only [side.height_le sign j u past.le, h, oldUpper]
  have domain sign j {z : ℂ} (inside : z ∈ (room sign j).domain) : z ∈ (G.room sign j).domain :=
    ⟨old sign j z.re inside.1.le, (lowerLe sign j z.re inside.1).trans_lt inside.2.1,
      inside.2.2.trans_le (upperLe sign j z.re inside.1)⟩
  let S : InwardSideRooms base cut w K := {
    room := room
    cut_later := cutInside.le
    start := fun _ _ => rfl
    weight_large := weight
    power_lower := hK
    power_upper := hK'
    lower := lowerLe
    upper := upperLe
    good := fun _ _ _ _ => rfl
    collar := fun sign j u past => (widths sign j u past.le).2.2.2.1
    side := fun sign j u past => side.height_le sign j u past.le
    sideWidth := fun sign j u past => by
      have h := (widths sign j u past.le).2.2.2.2
      have p := (widths sign j u past.le).2.1
      change sideWidth j u ≤ (G.room sign j).sideWidth u
      linarith only [h, p]
    collarWidth_lower := fun _ j u past => by
      change G.epsilon j / (c * (P.rate j u) ^ 2) ≤ collar j u
      simp only [collar, speed, time, max_eq_right past.le, le_refl]
    sideWidth_lower := fun _ j u past => by
      change 1 / (c * P.rate j u * (1 + P.referenceLog j u) ^ power) ≤ sideWidth j u
      simp only [sideWidth, speed, log, time, max_eq_right past.le, le_refl]
    first_edge := fun sign j u past first => by
      have original := G.root_ray j first sign u (old sign j u past.le)
      have neg : (G.room sign j).lower u < 0 := by
        simpa [signedHeight] using original.2.1
      change lower sign j u < 0
      simp only [lower, dite_eq_right (by omega : ¬ 0 < j.val)]
      exact max_lt neg (neg_neg_of_pos (one_div_pos.mpr (speedPos j u)))
    entering := fun sign j hj u _ => by
      change lower sign j u = _
      simp only [lower, dite_eq_left hj, room]
    defining := side.defining
    equation := fun sign j u past => side.zero sign j u past.le
    approximation := fun sign j z inside => side.approximate sign j z inside.1.le (domain sign j inside)
    inward_positive := fun sign j z inside below => by
      have past : cut < z.re := inside.1
      have lowerHeight := (floor sign j z.re past).trans inside.2.1.le
      have h := side.positive sign j z.re (signedHeight sign z) past.le
        (by simpa only [atHeight_signedHeight] using domain sign j inside) lowerHeight below
      simpa only [atHeight_signedHeight] using h
    inward_buffer := fun sign j z inside => by
      have past : cut < z.re := inside.1.1
      exact side.buffer sign j z past.le (domain sign j inside.1) ((floor sign j z.re past).trans inside.1.2.1.le) inside.2 }
  refine ⟨S, fun sign j u past => ⟨rfl, ?_, ?_⟩, fun sign j _ u past => floor sign j u past⟩
  · change sideWidth j u = _
    simp only [sideWidth, speed, log, time, max_eq_right past.le]
  · change collar j u = _
    simp only [collar, speed, time, max_eq_right past.le]

/-- At a cut strictly inside the original rooms, the paid contours and
widths give coupled angular rooms at the prescribed side parameter.
Each room is contained in the original one, and its good contour,
logarithms and backgrounds remain the original determinations.
Source: 02-flags.tex:581–630,659–697;
03-separation.tex:91–112,142–147,191–205. -/
theorem exists_inwardSideRooms (G : AngularGeometry P) {cut w c : ℝ} {power : ℕ}
    (cutInside : G.commonStart < cut) (weight : G.sideWeight ≤ w)
    (constant : 2 * G.constant ≤ c) (largeConstant : 256 ≤ c) (clearanceConstant : 48 * Real.exp 1 ≤ c)
    (buffer : G.bufferPower ≤ power)
    (paid : ∀ j u, cut ≤ u → 11 ≤ P.referenceLog j u ∧ G.error.value u ≤ 1 / 100 ∧
      P.rate j u ≤ G.epsilon j * (1 + P.referenceLog j u) ^ power)
    (contours : ∀ sign (j : Fin m), j.val + 1 < m → Nonempty (RaisedSideContour G cut w sign j)) :
    ∃ S : InwardSideRooms (inwardBase G c power (by linarith [G.constant_positive]) buffer) cut w,
      (∀ sign j u, cut < u →
        (S.room sign j).upper u = (S.room sign j).side u + 2 * (S.room sign j).sideWidth u ∧
        (S.room sign j).sideWidth u = 1 / (c * P.rate j u * (1 + P.referenceLog j u) ^ power)) ∧
      ∀ sign (j : Fin m), j.val = 0 → ∀ u, cut < u →
        -(1 / P.rate j u) ≤ (S.room sign j).lower u := by
  classical
  have old sign j u (past : cut ≤ u) : (G.room sign j).start < u :=
    (G.common_start sign j).trans_lt (cutInside.trans_le past)
  let choose (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) := (contours sign j hj).some
  let height (sign : Bool) (j : Fin m) : ℝ → ℝ :=
    if hj : j.val + 1 < m then (choose sign j hj).height else (G.room sign j).side
  have heightContinuous sign j : Continuous (height sign j) := by
    by_cases hj : j.val + 1 < m
    · simpa only [height, dite_eq_left hj] using (choose sign j hj).continuous
    · simpa only [height, dite_eq_right hj] using (G.room sign j).continuous_side
  let defining (sign : Bool) (j : Fin m) (z : ℂ) :=
    if j.val + 1 < m then (G.determination sign j).barrier j w G.sidePower z else G.sideDefining sign j z
  have terminal (j : Fin m) (hj : ¬ j.val + 1 < m) : j.val + 1 = m := by have := j.isLt; omega
  have emptyLater (j : Fin m) (hj : ¬ j.val + 1 < m) : Finset.univ.filter (j < ·) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    have later := (Finset.mem_filter.mp hl).2
    exact (by have := terminal j hj; have := l.isLt; omega : ¬ j.val < l.val) later
  have profile : PaidInwardSideFamily G cut w c G.sidePower := by
    refine {
      height := height
      continuous := heightContinuous
      height_le := ?_
      clearance := ?_
      defining := defining
      zero := ?_
      approximate := ?_
      positive := ?_
      buffer := ?_ }
    · intro sign j u past
      by_cases hj : j.val + 1 < m
      · simpa only [height, dite_eq_left hj] using ((choose sign j hj).bounds u past).2.le
      · simp [height, hj]
    · intro sign j u past
      by_cases hj : j.val + 1 < m
      · right
        simp only [height, dite_eq_left hj]
        apply le_trans _ ((choose sign j hj).clearance u past)
        have rate := G.rates_positive sign j u (old sign j u past)
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right clearanceConstant
          (mul_nonneg (G.epsilon_positive j).le (sq_nonneg (P.rate j u)))]
      · left
        simp [height, hj]
    · intro sign j u past
      by_cases hj : j.val + 1 < m
      · simpa only [defining, ite_eq_left hj, height, dite_eq_left hj] using (choose sign j hj).zero u past
      · simpa only [defining, ite_eq_right hj, height, dite_eq_right hj] using G.side_equation sign j u (old sign j u past)
    · intro sign j z _ inside
      by_cases hj : j.val + 1 < m
      · simpa only [defining, ite_eq_left hj, sub_self, norm_zero] using G.error.nonnegative z.re
      · simp only [defining, ite_eq_right hj, finalBand_barrier_weight_independent _ (terminal j hj) w G.sideWeight]
        exact G.side_approximation sign j z inside
    · intro sign j u t past inside lower below
      by_cases hj : j.val + 1 < m
      · simpa only [defining, ite_eq_left hj] using (choose sign j hj).inward u past t inside lower
          (by simpa only [height, dite_eq_left hj] using below)
      · have oldBelow : signedHeight sign (atHeight sign u t) < (G.room sign j).side (atHeight sign u t).re := by
          simpa only [Hilbert16.FlagContours.signedHeight_atHeight, Hilbert16.FlagContours.atHeight_re,
            height, dite_eq_right hj] using below
        simpa only [defining, ite_eq_right hj] using G.inward_positive sign j _ inside oldBelow
    · intro sign j z past inside lower below
      by_cases hj : j.val + 1 < m
      · obtain ⟨large, error, _⟩ := paid j z.re past
        have phase := inwardSide_abs_phase G (sign := sign) (j := j) (u := z.re)
          (by simpa only [atHeight_signedHeight] using inside) error lower
        have leSide : signedHeight sign z ≤ (choose sign j hj).height z.re := by
          simpa only [height, dite_eq_left hj] using below
        have nonnegative : 0 ≤ ((G.determination sign j).barrier j w G.sidePower z).re := by
          rcases leSide.lt_or_eq with strict | eq
          · have h := (choose sign j hj).inward z.re past (signedHeight sign z)
              (by simpa only [atHeight_signedHeight] using inside) lower strict
            simpa only [atHeight_signedHeight] using h.le
          · have h := (choose sign j hj).zero z.re past
            rw [← eq, atHeight_signedHeight] at h
            exact h.ge
        exact raisedSide_buffer_of_nonnegative_barrier G inside large error
          (by simpa only [atHeight_signedHeight] using phase) largeConstant nonnegative
      · let base := inwardBase G c power (by linarith [G.constant_positive]) buffer
        have oldBelow : signedHeight sign z ≤ (G.room sign j).side z.re := by
          simpa only [height, dite_eq_right hj] using below
        have oldBuffer := base.inward_buffer sign j z inside oldBelow
        change G.sideWeight * (∑ l ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale l z).re) +
          P.scale j z.re / (c * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1)) ≤
            ((G.determination sign j).scale j z).re at oldBuffer
        simpa only [emptyLater j hj, Finset.sum_empty, mul_zero] using oldBuffer

  obtain ⟨S, widths, floor⟩ := PaidInwardSideFamily.toRooms G cutInside weight constant buffer G.sidePower_lower G.sidePower_upper
    (fun j u past => ⟨(paid j u past).1, (paid j u past).2.2⟩) profile
  exact ⟨S, fun sign j u past => ⟨(widths sign j u past).1, (widths sign j u past).2.1⟩, floor⟩

#print axioms PaidInwardSideFamily.toRooms
#print axioms exists_inwardSideRooms

end Hilbert16.CleanRoom.JointGrowth
