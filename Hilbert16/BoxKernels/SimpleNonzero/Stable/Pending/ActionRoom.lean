import Hilbert16.TerminalModels.ComplexActionInverse
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionTime
import Hilbert16.TerminalModels.ComplexActionUniqueness
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.TerminalModels Set

private theorem complex_action_room_center {M t : ℂ} {M0 s : ℝ}
    (hM0 : M0 ∈ Icc (0 : ℝ) 3) (hs : s ∈ Icc (0 : ℝ) 1)
    (hM : ‖M - (M0 : ℂ)‖ < 1 / 16) (ht : ‖t - (s : ℂ)‖ < 1 / 32) :
    ‖(1 + M * t) - ((1 + M0 * s : ℝ) : ℂ)‖ < 1 / 6 ∧
      (5 / 6 : ℝ) < (1 + M * t).re ∧ ‖1 + M * t‖ < 25 / 6 := by
  have htnorm : ‖t‖ < 33 / 32 := by
    calc
      ‖t‖ = ‖(t - (s : ℂ)) + (s : ℂ)‖ := by congr 1; ring
      _ ≤ ‖t - (s : ℂ)‖ + ‖(s : ℂ)‖ := norm_add_le _ _
      _ < 1 / 32 + 1 := by
        simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1] using
          add_lt_add_of_lt_of_le ht (by linarith [hs.2])
      _ = 33 / 32 := by norm_num
  have hM0s : 0 ≤ M0 * s ∧ M0 * s ≤ M0 := by
    constructor
    · exact mul_nonneg hM0.1 hs.1
    · have hsrem : 0 ≤ 1 - s := by linarith [hs.2]
      have hM0rem : 0 ≤ M0 * (1 - s) := mul_nonneg hM0.1 hsrem
      nlinarith
  let a : ℝ := 1 + M0 * s
  have ha : 1 ≤ a ∧ a ≤ 4 := by dsimp [a]; constructor <;> nlinarith [hM0s.1, hM0s.2, hM0.2]
  have hM0norm : ‖(M0 : ℂ)‖ = M0 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM0.1]
  have hdiff :
      (1 + M * t) - ((1 + M0 * s : ℝ) : ℂ) =
        (M - (M0 : ℂ)) * t + (M0 : ℂ) * (t - (s : ℂ)) := by
    simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
    ring
  have hprod1 : ‖M - (M0 : ℂ)‖ * ‖t‖ < 1 / 16 * (33 / 32) := by
    calc
      ‖M - (M0 : ℂ)‖ * ‖t‖ ≤ ‖M - (M0 : ℂ)‖ * (33 / 32) :=
        mul_le_mul_of_nonneg_left htnorm.le (norm_nonneg _)
      _ < 1 / 16 * (33 / 32) := mul_lt_mul_of_pos_right hM (by norm_num)
  have hprod2 : ‖(M0 : ℂ)‖ * ‖t - (s : ℂ)‖ ≤ 3 / 32 := by
    calc
      ‖(M0 : ℂ)‖ * ‖t - (s : ℂ)‖ ≤ M0 * (1 / 32) := by
        rw [hM0norm]
        exact mul_le_mul_of_nonneg_left ht.le hM0.1
      _ ≤ 3 * (1 / 32) := by nlinarith [hM0.2]
      _ = 3 / 32 := by ring
  have hdist : ‖(1 + M * t) - ((1 + M0 * s : ℝ) : ℂ)‖ < 1 / 6 := by
    rw [hdiff]
    calc
      ‖(M - (M0 : ℂ)) * t + (M0 : ℂ) * (t - (s : ℂ))‖ ≤
          ‖M - (M0 : ℂ)‖ * ‖t‖ + ‖(M0 : ℂ)‖ * ‖t - (s : ℂ)‖ := by
        simpa only [norm_mul] using norm_add_le ((M - (M0 : ℂ)) * t) ((M0 : ℂ) * (t - (s : ℂ)))
      _ < 1 / 16 * (33 / 32) + 3 / 32 := add_lt_add_of_lt_of_le hprod1 hprod2
      _ < 1 / 6 := by norm_num
  have hreDiff : |(1 + M * t).re - a| < 1 / 6 := by
    calc
      |(1 + M * t).re - a| = |((1 + M * t) - (a : ℂ)).re| := by
        simp [a, Complex.sub_re]
      _ ≤ ‖(1 + M * t) - (a : ℂ)‖ := Complex.abs_re_le_norm _
      _ < 1 / 6 := hdist
  have hre : (5 / 6 : ℝ) < (1 + M * t).re := by
    have h := (abs_lt.mp hreDiff).1
    linarith [ha.1]
  have hnorm : ‖1 + M * t‖ ≤ a + ‖(1 + M * t) - (a : ℂ)‖ := by
    calc
      ‖1 + M * t‖ = ‖(a : ℂ) + ((1 + M * t) - (a : ℂ))‖ := by congr 1; ring
      _ ≤ ‖(a : ℂ)‖ + ‖(1 + M * t) - (a : ℂ)‖ := norm_add_le _ _
      _ = a + ‖(1 + M * t) - (a : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_trans (by norm_num) ha.1)]
  refine ⟨hdist, hre, ?_⟩
  calc
    ‖1 + M * t‖ ≤ a + ‖(1 + M * t) - (a : ℂ)‖ := hnorm
    _ < 4 + 1 / 6 := add_lt_add_of_le_of_lt ha.2 hdist
    _ = 25 / 6 := by norm_num

private theorem complex_action_room_log_bound {u y : ℂ}
    (hu : (5 / 6 : ℝ) < u.re) (hun : ‖u‖ < 25 / 6)
    (hy : y ∈ Metric.closedBall u (1 / 4 : ℝ)) : ‖Complex.log y‖ < 4 := by
  have hdist : ‖y - u‖ ≤ 1 / 4 := by simpa [dist_eq_norm] using hy
  have hrealDiff : |y.re - u.re| ≤ 1 / 4 := by
    calc
      |y.re - u.re| = |(y - u).re| := by simp [Complex.sub_re]
      _ ≤ ‖y - u‖ := Complex.abs_re_le_norm _
      _ ≤ 1 / 4 := hdist
  have hyre : (7 / 12 : ℝ) < y.re := by
    have h := (abs_le.mp hrealDiff).1
    linarith [hu]
  have hynorm : ‖y‖ < 53 / 12 := by
    have htri : ‖y‖ ≤ ‖u‖ + ‖y - u‖ := by
      calc
        ‖y‖ = ‖u + (y - u)‖ := by congr 1; ring
        _ ≤ ‖u‖ + ‖y - u‖ := norm_add_le _ _
    have hlt : ‖u‖ + ‖y - u‖ < 25 / 6 + 1 / 4 := add_lt_add_of_lt_of_le hun hdist
    linarith
  have hynormpos : 0 < ‖y‖ := lt_trans (by norm_num) (hyre.trans_le (Complex.re_le_norm y))
  have hlogabs : |Real.log ‖y‖| < 41 / 12 := by
    by_cases hsmall : ‖y‖ < 1
    · have hlogneg : Real.log ‖y‖ < 0 := Real.log_neg hynormpos hsmall
      have hrecip : 1 / ‖y‖ < 2 := (div_lt_iff₀ hynormpos).2 (by nlinarith [hyre.trans_le (Complex.re_le_norm y)])
      have hlogrecip : Real.log ‖y‖⁻¹ < 1 := by
        have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hynormpos)
        have hrecip' : ‖y‖⁻¹ < 2 := by simpa [one_div] using hrecip
        linarith
      have hneg : -Real.log ‖y‖ < 1 := by simpa only [Real.log_inv] using hlogrecip
      rw [abs_of_neg hlogneg]
      linarith
    · have hlognonneg : 0 ≤ Real.log ‖y‖ := Real.log_nonneg (le_of_not_gt hsmall)
      have hlogle := Real.log_le_sub_one_of_pos hynormpos
      rw [abs_of_nonneg hlognonneg]
      have hlogstrict : Real.log ‖y‖ < 41 / 12 := by linarith [hlogle, hynorm]
      exact hlogstrict
  have hargabs : |y.arg| < 2 := by
    have harg : |y.arg| ≤ Real.pi / 2 :=
      (Complex.abs_arg_le_pi_div_two_iff).2
        (le_trans (by norm_num : (0 : ℝ) ≤ 7 / 12) (le_of_lt hyre))
    have hpi : Real.pi / 2 < 2 := by nlinarith [Real.pi_lt_four]
    exact harg.trans_lt hpi
  have hlogsq : ‖Complex.log y‖ ^ 2 = (Real.log ‖y‖) ^ 2 + y.arg ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.log_re, Complex.log_im]
    ring
  have hlogreSq : (Real.log ‖y‖) ^ 2 < (41 / 12 : ℝ) ^ 2 := by
    simpa only [sq_abs] using
      (sq_lt_sq₀ (abs_nonneg (Real.log ‖y‖)) (by norm_num : (0 : ℝ) ≤ 41 / 12)).2 hlogabs
  have hlogimSq : y.arg ^ 2 < (2 : ℝ) ^ 2 := by
    simpa only [sq_abs] using
      (sq_lt_sq₀ (abs_nonneg y.arg) (by norm_num : (0 : ℝ) ≤ 2)).2 hargabs
  have hlogSqLt : ‖Complex.log y‖ ^ 2 < 16 := by
    rw [hlogsq]
    nlinarith
  have hlognonneg : 0 ≤ ‖Complex.log y‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖Complex.log y‖ - 4)]

/- Proof sketch. Write `u = 1 + M t`, `t = s + ζ` (`s ∈ [0,1]`, `‖ζ‖ < 1/32`),
`M = M0 + μ` (`‖μ‖ < 1/16`). Then `‖u - (1 + M0 s)‖ ≤ M0 ‖ζ‖ + ‖μ‖ ‖t‖ < 3/32 + (1/16)(33/32) < 1/6`,
so `Re u > 5/6` and `‖u‖ ≤ 4 + 1/6`. On the closed disc `D = closedBall u (1/4)`: `Re y > 1/2 + 1/12`,
`‖y‖ < 9/2`, hence `‖Complex.log y‖ ≤ |Real.log ‖y‖| + π/2 < 2 + 2 = 4` and
`‖δ log y‖ < 1/4`; the map `T y = u - δ log y` sends `D` into `D` and is `1/8`-Lipschitz there
(`‖log y - log y'‖ ≤ 2 ‖y - y'‖`, `complex_log_halfPlane_bound`, `‖δ‖ < 1/16`). Its fixed point
(`ContractingWith.efixedPoint'` / Banach on the complete set `D`, or `Metric.closedBall` with
`IsComplete`) solves `complexLogAction δ y = u` with `Re y > 1/2`, so `(δ, u) ∈ complexActionDomain`
(`‖δ‖ < 1/4`) and, by `complexLogAction_injective`, `complexActionCoordinate (δ, u) = y`
(`complexActionCoordinate_spec`). Membership: `complexActionTimeDomain` needs `3/4 < Re u` (above);
`complexActionRatioDomain` needs `0 < Re (1 + M)` (`≥ 15/16`); the end ratio `y / (1 + M)` has
positive real part (`|Im y| < 1/6 + 1/4 < Re y`, `|arg (1 + M)| < 1/10`). Bounds:
`‖y + δ‖ ≥ Re y - 1/16 > 1/2`, `‖M‖ < 4`, so the coefficient `M / (y + δ)` has norm `< 8`;
`‖y‖ ≥ Re y > 1/2`; `‖y / (1 + M)‖ ≤ (‖1 + M0 s‖ + 1/6 + 1/4) / (1 + M0 - 1/16) ≤ 2` (worst case
`M0 = 0`, `s = 1`: `(1 + 5/12)/(15/16) < 2`, and for `M0 > 0` use `1 + M0 s ≤ 1 + M0`). -/
/-- The holomorphic bounded-action coordinate on an explicit complex room around
the real unit interval: for `|δ| < 1/16`, `M` within `1/16` of `[0, 3]` and `t` within
`1/32` of `[0, 1]`, the point lies in the profile domain, the forcing coefficient has
norm at most `16`, the coordinate has norm at least `1/2` and the end ratio has
norm at most `2`. -/
theorem complex_action_room {δ M t : ℂ} {M0 : ℝ} (hM0 : M0 ∈ Icc (0 : ℝ) 3)
    (hδ : ‖δ‖ < 1 / 16) (hM : ‖M - (M0 : ℂ)‖ < 1 / 16)
    (ht : ∃ s ∈ Icc (0 : ℝ) 1, ‖t - (s : ℂ)‖ < 1 / 32) :
    ((δ, M), t) ∈ complexActionProfileDomain ∧
      ‖complexActionForcingCoefficient ((δ, M), t)‖ ≤ 16 ∧
      (1 / 2 : ℝ) ≤ ‖complexActionTime ((δ, M), t)‖ ∧
      ‖complexActionEndRatio ((δ, M), t)‖ ≤ 2 := by
  rcases ht with ⟨s, hs, hts⟩
  have hcenter := complex_action_room_center hM0 hs hM hts
  let u : ℂ := 1 + M * t
  let a : ℝ := 1 + M0 * s
  let b : ℝ := 1 + M0
  let v : ℂ := 1 + M
  have hu : (5 / 6 : ℝ) < u.re := by simpa [u] using hcenter.2.1
  have hun : ‖u‖ < 25 / 6 := by simpa [u] using hcenter.2.2
  have ha : 1 ≤ a := by
    dsimp [a]
    nlinarith [mul_nonneg hM0.1 hs.1]
  have hab : a ≤ b := by
    dsimp [a, b]
    have htail : 0 ≤ M0 * (1 - s) :=
      mul_nonneg hM0.1 (by linarith [hs.2])
    nlinarith
  have hb : 1 ≤ b := by dsimp [b]; linarith [hM0.1]
  have huCenter : ‖u - (a : ℂ)‖ < 1 / 6 := by
    simpa [u, a] using hcenter.1
  let D : Set ℂ := Metric.closedBall u (1 / 4 : ℝ)
  let T : ℂ → ℂ := fun y => u - δ * Complex.log y
  have hTmaps : MapsTo T D D := by
    intro z hz
    have hzBall : z ∈ Metric.closedBall u (1 / 4 : ℝ) := by simpa [D] using hz
    have hzlog := complex_action_room_log_bound hu hun hzBall
    have hzdist : ‖T z - u‖ < 1 / 4 := by
      calc
        ‖T z - u‖ = ‖δ‖ * ‖Complex.log z‖ := by
          congr 1
          dsimp [T]
          ring_nf
          rw [norm_neg, norm_mul]
        _ ≤ ‖δ‖ * 4 := mul_le_mul_of_nonneg_left hzlog.le (norm_nonneg _)
        _ < (1 / 16 : ℝ) * 4 := mul_lt_mul_of_pos_right hδ (by norm_num)
        _ = 1 / 4 := by norm_num
    change dist (T z) u ≤ 1 / 4
    simpa [dist_eq_norm] using hzdist.le
  have hDcompact : IsCompact D := by
    simpa [D] using (isCompact_closedBall u (1 / 4 : ℝ))
  letI : CompleteSpace D := hDcompact.isComplete.completeSpace_coe
  have huD : u ∈ D := by simp [D]
  letI : Nonempty D := ⟨⟨u, huD⟩⟩
  let F : D → D := fun z => ⟨T z, hTmaps z.property⟩
  have hcontract : ContractingWith (1 / 8 : NNReal) F := by
    refine ⟨by norm_num, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hxclose : |x.1.re - u.re| ≤ 1 / 4 := by
      have hdist : ‖x.1 - u‖ ≤ 1 / 4 := by simpa [D, dist_eq_norm] using x.2
      calc
        |x.1.re - u.re| = |(x.1 - u).re| := by simp [Complex.sub_re]
        _ ≤ ‖x.1 - u‖ := Complex.abs_re_le_norm _
        _ ≤ 1 / 4 := hdist
    have hyclose : |y.1.re - u.re| ≤ 1 / 4 := by
      have hdist : ‖y.1 - u‖ ≤ 1 / 4 := by simpa [D, dist_eq_norm] using y.2
      calc
        |y.1.re - u.re| = |(y.1 - u).re| := by simp [Complex.sub_re]
        _ ≤ ‖y.1 - u‖ := Complex.abs_re_le_norm _
        _ ≤ 1 / 4 := hdist
    have hxre : (1 / 2 : ℝ) < x.1.re := by
      have h := (abs_le.mp hxclose).1
      linarith [hu]
    have hyre : (1 / 2 : ℝ) < y.1.re := by
      have h := (abs_le.mp hyclose).1
      linarith [hu]
    have hlog := complex_log_halfPlane_bound x.1 y.1 hxre hyre
    have hdelta : 2 * ‖δ‖ ≤ (1 / 8 : ℝ) := by linarith [hδ]
    have hnorm : ‖T x.1 - T y.1‖ ≤ (1 / 8 : ℝ) * ‖x.1 - y.1‖ := by
      have heq : T x.1 - T y.1 = δ * (Complex.log y.1 - Complex.log x.1) := by
        dsimp [T]
        ring
      calc
        ‖T x.1 - T y.1‖ = ‖δ‖ * ‖Complex.log y.1 - Complex.log x.1‖ := by
          rw [heq, norm_mul]
        _ ≤ ‖δ‖ * (2 * ‖y.1 - x.1‖) :=
          mul_le_mul_of_nonneg_left hlog (norm_nonneg _)
        _ = (2 * ‖δ‖) * ‖x.1 - y.1‖ := by rw [norm_sub_rev y.1 x.1]; ring
        _ ≤ (1 / 8 : ℝ) * ‖x.1 - y.1‖ :=
          mul_le_mul_of_nonneg_right hdelta (norm_nonneg _)
    simpa [Subtype.dist_eq, dist_eq_norm] using hnorm
  let yD : D := hcontract.fixedPoint
  let y : ℂ := yD.1
  have hyBall : y ∈ Metric.closedBall u (1 / 4 : ℝ) := by
    simpa [D, y] using yD.2
  have hyfix : u - δ * Complex.log y = y := by
    have hfix := congrArg Subtype.val (hcontract.fixedPoint_isFixedPt)
    simpa [F, T, y, yD] using hfix
  have hyre : (1 / 2 : ℝ) < y.re := by
    have hdist : ‖y - u‖ ≤ 1 / 4 := by simpa [dist_eq_norm] using hyBall
    have hrealDiff : |y.re - u.re| ≤ 1 / 4 := by
      calc
        |y.re - u.re| = |(y - u).re| := by simp [Complex.sub_re]
        _ ≤ ‖y - u‖ := Complex.abs_re_le_norm _
        _ ≤ 1 / 4 := hdist
    have h := (abs_le.mp hrealDiff).1
    linarith [hu]
  have hyRoomLog : ‖Complex.log y‖ < 4 := complex_action_room_log_bound hu hun hyBall
  have hroot : complexLogAction δ y = u := by
    have haux : y + δ * Complex.log y = u := by
      calc
        y + δ * Complex.log y = (u - δ * Complex.log y) + δ * Complex.log y := by rw [hyfix]
        _ = u := sub_add_cancel _ _
    simpa [complexLogAction] using haux
  have hδsmall : ‖δ‖ < 1 / 4 := by linarith [hδ]
  have hdom : (δ, u) ∈ complexActionDomain := ⟨hδsmall, y, hyre, hroot⟩
  have hcoord : complexActionCoordinate (δ, u) = y := by
    have hs := complexActionCoordinate_spec (δ, u) hdom
    have hinj := complexLogAction_injective δ hδsmall
    exact hinj hs.1 hyre (hs.2.trans hroot.symm)
  let w : (ℂ × ℂ) × ℂ := ((δ, M), t)
  have htime : w ∈ complexActionTimeDomain := by
    change complexActionArgument ((δ, M), t) ∈ complexActionDomain ∧
      (3 / 4 : ℝ) < (complexActionArgument ((δ, M), t)).2.re
    constructor
    · simpa [complexActionArgument, u] using hdom
    · simpa [complexActionArgument] using (show (3 / 4 : ℝ) < (1 + M * t).re by linarith [hu])
  have htimeEq : complexActionTime w = y := by
    change complexActionCoordinate (complexActionArgument ((δ, M), t)) = y
    simpa [complexActionArgument, u] using hcoord
  have hvcenter : ‖v - (b : ℂ)‖ < 1 / 16 := by
    have hvdiff : v - (b : ℂ) = M - (M0 : ℂ) := by
      simp [v, b, Complex.ofReal_add, Complex.ofReal_one]
    rw [hvdiff]
    exact hM
  have hvreDiff : |v.re - b| < 1 / 16 := by
    calc
      |v.re - b| = |(v - (b : ℂ)).re| := by simp [Complex.sub_re]
      _ ≤ ‖v - (b : ℂ)‖ := Complex.abs_re_le_norm _
      _ < 1 / 16 := hvcenter
  have hvimAbs : |v.im| < 1 / 16 := by
    calc
      |v.im| = |(v - (b : ℂ)).im| := by simp [Complex.sub_im]
      _ ≤ ‖v - (b : ℂ)‖ := Complex.abs_im_le_norm _
      _ < 1 / 16 := hvcenter
  have hvre : (15 / 16 : ℝ) < v.re := by
    have h := (abs_lt.mp hvreDiff).1
    linarith [hM0.1]
  have hvnormpos : 0 < ‖v‖ := lt_trans (by norm_num) (hvre.trans_le (Complex.re_le_norm v))
  have hratioDomain : w ∈ complexActionRatioDomain := by
    change w ∈ complexActionTimeDomain ∧ 0 < (1 + w.1.2).re
    refine ⟨htime, ?_⟩
    change 0 < (1 + M).re
    simpa [v] using (show 0 < v.re by linarith [hvre])
  have hycenter : ‖y - (a : ℂ)‖ < 5 / 12 := by
    have hyu : ‖y - u‖ ≤ 1 / 4 := by simpa [dist_eq_norm] using hyBall
    calc
      ‖y - (a : ℂ)‖ = ‖(y - u) + (u - (a : ℂ))‖ := by congr 1; ring
      _ ≤ ‖y - u‖ + ‖u - (a : ℂ)‖ := norm_add_le _ _
      _ < 1 / 4 + 1 / 6 := add_lt_add_of_le_of_lt hyu huCenter
      _ = 5 / 12 := by norm_num
  have hyreStrong : (7 / 12 : ℝ) < y.re := by
    have hrealDiff : |y.re - a| < 5 / 12 := by
      calc
        |y.re - a| = |(y - (a : ℂ)).re| := by simp [Complex.sub_re]
        _ ≤ ‖y - (a : ℂ)‖ := Complex.abs_re_le_norm _
        _ < 5 / 12 := hycenter
    have h := (abs_lt.mp hrealDiff).1
    linarith [ha]
  have hyimAbs : |y.im| < 5 / 12 := by
    calc
      |y.im| = |(y - (a : ℂ)).im| := by simp [Complex.sub_im]
      _ ≤ ‖y - (a : ℂ)‖ := Complex.abs_im_le_norm _
      _ < 5 / 12 := hycenter
  have himProduct : -(5 / 12 : ℝ) * (1 / 16) ≤ y.im * v.im := by
    have habs : |y.im * v.im| ≤ (5 / 12 : ℝ) * (1 / 16) := by
      rw [abs_mul]
      calc
        |y.im| * |v.im| ≤ (5 / 12 : ℝ) * |v.im| :=
          mul_le_mul_of_nonneg_right hyimAbs.le (abs_nonneg _)
        _ ≤ (5 / 12 : ℝ) * (1 / 16) :=
          mul_le_mul_of_nonneg_left hvimAbs.le (by norm_num)
    linarith [neg_abs_le (y.im * v.im)]
  have hrealProduct : 0 < y.re * v.re + y.im * v.im := by
    have hyre' : 0 < y.re - (7 / 12 : ℝ) := by linarith [hyreStrong]
    have hvre' : 0 < v.re - (15 / 16 : ℝ) := by linarith [hvre]
    have h1 := mul_pos hyre' (by linarith [hvre] : 0 < v.re)
    have h2 := mul_pos (by norm_num : (0 : ℝ) < 7 / 12) hvre'
    nlinarith
  have hvnormsq : 0 < Complex.normSq v := by
    rw [Complex.normSq_eq_norm_sq]
    positivity
  have hratioRe : 0 < (y / v).re := by
    rw [Complex.div_re, ← add_div]
    exact div_pos hrealProduct hvnormsq
  have hyquot : ‖y / v‖ ≤ 2 := by
    have hnum : ‖y‖ ≤ a + 5 / 12 := by
      calc
        ‖y‖ = ‖(a : ℂ) + (y - (a : ℂ))‖ := by congr 1; ring
        _ ≤ ‖(a : ℂ)‖ + ‖y - (a : ℂ)‖ := norm_add_le _ _
        _ ≤ a + 5 / 12 := by
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) ha)]
          exact add_le_add_right hycenter.le a
    have hvnormLower : b - 1 / 16 ≤ ‖v‖ := by
      have h := (abs_lt.mp hvreDiff).1
      have hvlow : b - 1 / 16 < v.re := by linarith
      exact le_of_lt (hvlow.trans_le (Complex.re_le_norm v))
    have hnumDiv : ‖y‖ ≤ 2 * ‖v‖ := by
      calc
        ‖y‖ ≤ a + 5 / 12 := hnum
        _ ≤ b + 5 / 12 := by linarith [hab]
        _ ≤ 2 * (b - 1 / 16) := by nlinarith [hb]
        _ ≤ 2 * ‖v‖ := by nlinarith [hvnormLower]
    rw [norm_div]
    exact (div_le_iff₀ hvnormpos).2 hnumDiv
  have htimeNorm : (1 / 2 : ℝ) ≤ ‖complexActionTime w‖ := by
    rw [htimeEq]
    exact (hyre.trans_le (Complex.re_le_norm y)).le
  have hδre : -(1 / 16 : ℝ) < δ.re := by
    have h := Complex.abs_re_le_norm δ
    have habs : |δ.re| < 1 / 16 := lt_of_le_of_lt h hδ
    exact (abs_lt.mp habs).1
  have hforcingDenRe : (1 / 2 : ℝ) < (y + δ).re := by
    rw [Complex.add_re]
    nlinarith [hyreStrong, hδre]
  have hforcingDenPos : 0 < ‖y + δ‖ :=
    lt_trans (by norm_num) (hforcingDenRe.trans_le (Complex.re_le_norm (y + δ)))
  have hforcingDenLower : (1 / 2 : ℝ) < ‖y + δ‖ :=
    hforcingDenRe.trans_le (Complex.re_le_norm (y + δ))
  have hforcingNorm : ‖M / (y + δ)‖ ≤ 16 := by
    have hMnorm0 : ‖(M0 : ℂ)‖ = M0 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM0.1]
    have hMnorm : ‖M‖ < 4 := by
      calc
        ‖M‖ = ‖(M0 : ℂ) + (M - (M0 : ℂ))‖ := by congr 1; ring
        _ ≤ ‖(M0 : ℂ)‖ + ‖M - (M0 : ℂ)‖ := norm_add_le _ _
        _ < 3 + 1 / 16 := add_lt_add_of_le_of_lt (by rw [hMnorm0]; exact hM0.2) hM
        _ < 4 := by norm_num
    rw [norm_div]
    apply (div_le_iff₀ hforcingDenPos).2
    nlinarith [hforcingDenLower]
  have hprofile : w ∈ complexActionProfileDomain := by
    refine ⟨hratioDomain, ?_⟩
    simpa [complexActionEndRatio, htimeEq, w, v] using hratioRe
  refine ⟨hprofile, ?_, htimeNorm, ?_⟩
  · simpa [complexActionForcingCoefficient, htimeEq, w] using hforcingNorm
  · simpa [complexActionEndRatio, htimeEq, w, v] using hyquot

end Hilbert16.BoxKernels
