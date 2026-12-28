import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.PreparedBefore
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeNextFringe
import Hilbert16.Separation.GoodPhase
/-! # The prepared terminal fringe at a smaller reading angle
Source: `02-flags.tex:581–619,636–697`; `03-separation.tex:115–124`;
`04-calculus.tex:795–812,971–996`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {reserve : ℝ} {nonnegative : 0 ≤ reserve}

/-- The bottom of a good collar lies inside the usable band, with owning
cosine at most twice the prescribed cosine. -/
private theorem lowerCollar_cosine {path : FreePath F} (G : AngularGeometry path) (sign : Bool) (j : Fin m)
    {t : ℝ} (past : (G.room sign j).start < t) (error : G.error.value t ≤ 1) :
    let B := G.room sign j
    let z := atHeight sign t (B.good t - B.collarWidth t)
    z ∈ B.belowSide ∧ 0 ≤ signedHeight sign z ∧
      Real.cos (((G.determination sign j).logarithm j z).im) ≤ 2 * G.epsilon j / path.rate j t := by
  let B := G.room sign j
  let top := B.good t
  let bot := top - B.collarWidth t
  let phase := signedPhase G sign j j t
  have width := B.collar_positive t past
  have rises : bot < top := sub_lt_self _ width
  have gaps := B.ordered t past
  have upper : top < B.upper t := by linarith [B.side_positive t past]
  have low : B.lower t < bot := gaps.1
  have atHeightMem (v : ℝ) (hv : v ∈ Icc bot top) : atHeight sign t v ∈ B.domain :=
    (atHeight_mem_band_iff B _ _).mpr ⟨past, low.trans_le hv.1, hv.2.trans_lt upper⟩
  have derivAt (v : ℝ) (hv : v ∈ Icc bot top) := hasDerivAt_signedPhase G (l := j) (atHeightMem v hv)
  let dv (v : ℝ) := fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
    (atHeight sign t v) Complex.I
  obtain ⟨v, inV, diff⟩ := exists_hasDerivAt_eq_slope phase dv rises
    (fun s hs => (derivAt s hs).continuousAt.continuousWithinAt)
    (fun s hs => derivAt s ⟨hs.1.le, hs.2.le⟩)
  have rate := G.rates_positive sign j t past
  have speed := G.angular_speed sign j j (atHeight sign t v) le_rfl (atHeightMem v ⟨inV.1.le, inV.2.le⟩)
  rw [atHeight_re] at speed
  have bound : |dv v| ≤ 2 * path.rate j t := by
    have pay := mul_le_mul_of_nonneg_right error rate.le
    have triangle := abs_add_le (dv v - path.rate j t) (path.rate j t)
    rw [sub_add_cancel, abs_of_pos rate] at triangle
    exact triangle.trans (by linarith only [pay, speed])
  have slope := (eq_div_iff (sub_ne_zero.mpr rises.ne')).mp diff
  have phaseDiff : |phase top - phase bot| ≤ 2 * path.rate j t * B.collarWidth t := by
    rw [← slope, abs_mul, abs_of_pos (sub_pos.mpr rises)]
    have widthEq : top - bot = B.collarWidth t := by dsimp [bot]; ring
    rw [widthEq]
    exact mul_le_mul_of_nonneg_right bound width.le
  have eps : 0 < G.epsilon j := G.epsilon_positive j
  have quarter : B.collarWidth t * (4 * (path.rate j t) ^ 2) ≤ G.epsilon j :=
    (le_div_iff₀ (by positivity)).mp (G.collar_width_quarter sign j t past)
  have small : 2 * path.rate j t * B.collarWidth t ≤ G.epsilon j / path.rate j t := by
    apply (le_div_iff₀ rate).mpr
    have positive : 0 ≤ B.collarWidth t * path.rate j t ^ 2 := by positivity
    nlinarith only [quarter, positive]
  have cosTop : Real.cos (phase top) = G.epsilon j / path.rate j t := by
    cases sign <;> simpa [phase, top, B, signedPhase, lateralSign, Real.cos_neg] using G.good_equation _ j t past
  have cosBot : Real.cos (phase bot) ≤ 2 * G.epsilon j / path.rate j t := by
    have move := (Real.abs_cos_sub_cos_le (phase bot) (phase top)).trans
      ((abs_sub_comm _ _).trans_le (phaseDiff.trans small))
    linarith only [le_abs_self (Real.cos (phase bot) - Real.cos (phase top)), move, cosTop,
      show 2 * G.epsilon j / path.rate j t = 2 * (G.epsilon j / path.rate j t) by ring]
  refine ⟨⟨atHeightMem bot ⟨le_rfl, rises.le⟩, ?_⟩, ?_, ?_⟩
  · rw [signedHeight_atHeight, atHeight_re]
    linarith [B.side_positive t past]
  · rw [signedHeight_atHeight]
    have small := B.collar_small t past
    change 0 ≤ B.good t - B.collarWidth t
    linarith only [small.1, small.2]
  · cases sign <;> simpa [phase, bot, top, B, signedPhase, lateralSign, Real.cos_neg] using cosBot

/-- At the terminal node a smaller reading angle ensures the entire reading
fringe is above the earlier good contour. Both tests read the same free
phase at the bottom of the reading collar. -/
theorem PreparedBeforeData.terminalFringe_of_smallerAngle (P : PreparedBeforeData A reserve nonnegative)
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (last : j.val + 1 = m)
    (angle : 2 * (A.test i).geometry.epsilon j < (P.reference.test i).geometry.epsilon j)
    (errA : (A.test i).geometry.error.value z.re ≤ 1)
    (errP : (P.reference.test i).geometry.error.value z.re < 1)
    (fringe : z ∈ ((A.test i).geometry.room sign j).fringe) :
    z ∈ ((P.reference.test i).geometry.room sign j).fringe := by
  let T := A.test i
  let U := P.reference.test i
  let B := T.geometry.room sign j
  let t := z.re
  let bot := B.good t - B.collarWidth t
  let w := atHeight sign t bot
  have wpast : w.re = t := atHeight_re sign t bot
  have after : T.workingAnchor - R.backstep ≤ t := (T.cut_lt_re_of_mem_room fringe.1).le
  have ⟨usable, up, cos⟩ := lowerCollar_cosine T.geometry sign j fringe.1.1 errA
  change w ∈ usablePacketBand T sign j at usable
  change 0 ≤ signedHeight sign w at up
  change Real.cos (((T.geometry.determination sign j).logarithm j w).im) ≤
    2 * T.geometry.epsilon j / T.path.rate j t at cos
  have here := P.usable i sign j (show z ∈ usablePacketBand T sign j from ⟨fringe.1, fringe.2.2⟩)
  have there := P.usable i sign j usable
  have jEq : j = T.path.smallestNode := Fin.ext (by have := T.path.smallest_last; omega)
  have free : j ∈ Set.range F.freeNode := jEq.symm ▸ T.path.smallest_free
  obtain ⟨l, equal⟩ := free
  have rate : U.path.rate j t = T.path.rate j t :=
    P.rateAgreement i (.speed j) after
  have own : ((U.geometry.determination sign j).logarithm j w) =
      ((T.geometry.determination sign j).logarithm j w) := by
    have left := (U.geometry.determination sign j).free_identity _ (U.geometry.domain_inside sign j there.1) l
    have right := (T.geometry.determination sign j).free_identity _ (T.geometry.domain_inside sign j usable.1) l
    rw [equal] at left right
    rw [left, right, P.freeLog i]
  have edge : (U.geometry.room sign j).good t < bot := by
    by_contra! h
    have low := cosine_ge_good_of_below U.geometry there.1 le_rfl up
      (by rw [signedHeight_atHeight, wpast]; exact h) (by rwa [wpast])
    rw [wpast, rate, own] at low
    have bad : U.geometry.epsilon j / T.path.rate j t ≤ 2 * T.geometry.epsilon j / T.path.rate j t := low.trans cos
    exact (not_le_of_gt angle) ((div_le_div_iff_of_pos_right (T.geometry.rates_positive sign j t fringe.1.1)).mp bad)
  have width := (U.geometry.room sign j).collar_positive t here.1.1
  exact ⟨here.1, (sub_lt_self _ width).trans (edge.trans (show bot < signedHeight sign z from fringe.2.1)), here.2⟩

#print axioms PreparedBeforeData.terminalFringe_of_smallerAngle

end Hilbert16.CleanRoom
