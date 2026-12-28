import Hilbert16.TerminalModels.ComplexActionInverse
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionTime
import Hilbert16.TerminalModels.ComplexActionUniqueness
/-!
# The holomorphic action coordinate on the residual layer room: `ly_action_room`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.TerminalModels
open scoped Real

private lemma ly_complex_log_lipschitz {x y : ℂ}
    (hx : (3 / 5 : ℝ) < x.re) (hy : (3 / 5 : ℝ) < y.re) :
    ‖Complex.log y - Complex.log x‖ ≤ (5 / 3 : ℝ) * ‖y - x‖ := by
  let U : Set ℂ := {z | (3 / 5 : ℝ) < z.re}
  have hslit (z : ℂ) (hz : z ∈ U) : z ∈ Complex.slitPlane :=
    Or.inl (lt_trans (by norm_num) hz)
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => Complex.differentiableAt_log (hslit z hz))
    (s := U) (C := (5 / 3 : ℝ)) ?_ (convex_halfSpace_re_gt (3 / 5)) hx hy
  intro z hz
  rw [Complex.deriv_log (hslit z hz), norm_inv]
  have hnorm : (3 / 5 : ℝ) ≤ ‖z‖ := (le_of_lt hz).trans (Complex.re_le_norm z)
  simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 5) hnorm

private lemma ly_complex_log_norm_bound {y : ℂ}
    (hyre : (3 / 5 : ℝ) < y.re) (hynorm : ‖y‖ < 11) :
    ‖Complex.log y‖ < 4 := by
  have hypos : (0 : ℝ) < ‖y‖ := by
    exact lt_trans (by norm_num) (lt_of_lt_of_le hyre (Complex.re_le_norm y))
  have hlogLow : -1 < Real.log ‖y‖ := by
    have hmono : Real.log (3 / 5) ≤ Real.log ‖y‖ :=
      Real.log_le_log (by norm_num) (le_of_lt (lt_of_lt_of_le hyre (Complex.re_le_norm y)))
    have hinv : Real.log (3 / 5) = -Real.log (5 / 3) := by
      rw [show (3 / 5 : ℝ) = (5 / 3)⁻¹ by norm_num, Real.log_inv]
    have h53 : Real.log (5 / 3) ≤ (2 / 3 : ℝ) := by
      calc
        Real.log (5 / 3) ≤ 5 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
        _ = 2 / 3 := by norm_num
    rw [hinv] at hmono
    linarith
  have hExpHalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    linarith
  have hExpPow : (3 / 2 : ℝ) ^ 6 ≤ Real.exp (1 / 2) ^ 6 := by
    gcongr
  have hExpHalfSix : Real.exp (1 / 2) ^ 6 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hExpThree : (11 : ℝ) < Real.exp 3 := by
    calc
      11 < (3 / 2 : ℝ) ^ 6 := by norm_num
      _ ≤ Real.exp (1 / 2) ^ 6 := hExpPow
      _ = Real.exp 3 := hExpHalfSix
  have hlogHigh : Real.log ‖y‖ < 3 := by
    apply (Real.log_lt_iff_lt_exp hypos).2
    exact lt_trans hynorm hExpThree
  have hlogAbs : |Real.log ‖y‖| < 3 := abs_lt.mpr ⟨by linarith, hlogHigh⟩
  have hlogReLo : (-3 : ℝ) ≤ (Complex.log y).re := by
    rw [Complex.log_re]
    exact (abs_lt.mp hlogAbs).1.le
  have hlogReHi : (Complex.log y).re ≤ 3 := by
    rw [Complex.log_re]
    exact (abs_lt.mp hlogAbs).2.le
  have harg : |y.arg| ≤ (2 : ℝ) := by
    calc
      |y.arg| ≤ π / 2 :=
        Complex.abs_arg_le_pi_div_two_iff.mpr (le_of_lt (lt_trans (by norm_num) hyre))
      _ ≤ 2 := by have := Real.pi_lt_four; linarith
  have hlogImLo : (-2 : ℝ) ≤ (Complex.log y).im := by
    rw [Complex.log_im]
    exact (abs_le.mp harg).1
  have hlogImHi : (Complex.log y).im ≤ 2 := by
    rw [Complex.log_im]
    exact (abs_le.mp harg).2
  have hReSq : (Complex.log y).re ^ 2 ≤ 3 ^ 2 :=
    sq_le_sq' hlogReLo hlogReHi
  have hImSq : (Complex.log y).im ^ 2 ≤ 2 ^ 2 :=
    sq_le_sq' hlogImLo hlogImHi
  have hnormSq : ‖Complex.log y‖ ^ 2 =
      (Complex.log y).re ^ 2 + (Complex.log y).im ^ 2 := by
    have h := Complex.sq_norm_sub_sq_re (Complex.log y)
    nlinarith
  have hnormSmall : ‖Complex.log y‖ < 4 := by
    by_contra h
    have hlarge : (4 : ℝ) ≤ ‖Complex.log y‖ := le_of_not_gt h
    have hsquare : (4 : ℝ) ^ 2 ≤ ‖Complex.log y‖ ^ 2 :=
      (sq_le_sq₀ (by norm_num) (norm_nonneg _)).2 hlarge
    rw [hnormSq] at hsquare
    nlinarith
  exact hnormSmall

private lemma ly_exp_log_bound {ξ : ℂ} {c : ℝ}
    (hlo : (1 / 20 : ℝ) ≤ ‖ξ‖) (hhi : ‖ξ‖ ≤ 11) :
    ‖Complex.exp (Complex.log ξ * (c : ℂ))‖ ≤ Real.rpow 64 |c| := by
  have hxiPos : (0 : ℝ) < ‖ξ‖ := lt_of_lt_of_le (by norm_num) hlo
  have hxiLo : (1 / 64 : ℝ) ≤ ‖ξ‖ := by norm_num at hlo ⊢; linarith
  have hxiHi : ‖ξ‖ ≤ (64 : ℝ) := hhi.trans (by norm_num)
  have hlogLo : Real.log (1 / 64) ≤ Real.log ‖ξ‖ :=
    Real.log_le_log (by norm_num) hxiLo
  have hlogHi : Real.log ‖ξ‖ ≤ Real.log 64 :=
    Real.log_le_log hxiPos hxiHi
  have hinv : Real.log (1 / 64) = -Real.log 64 := by
    rw [show (1 / 64 : ℝ) = (64 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlog64 : (0 : ℝ) ≤ Real.log 64 := Real.log_nonneg (by norm_num)
  have habs : |Real.log ‖ξ‖| ≤ Real.log 64 := by
    rw [abs_le]
    constructor
    · rw [hinv] at hlogLo
      linarith
    · exact hlogHi
  have hprod : Real.log ‖ξ‖ * c ≤ Real.log 64 * |c| := by
    calc
      Real.log ‖ξ‖ * c ≤ |Real.log ‖ξ‖ * c| := le_abs_self _
      _ = |Real.log ‖ξ‖| * |c| := abs_mul _ _
      _ ≤ Real.log 64 * |c| := mul_le_mul_of_nonneg_right habs (abs_nonneg c)
  calc
    ‖Complex.exp (Complex.log ξ * (c : ℂ))‖ = Real.exp (Real.log ‖ξ‖ * c) := by
      rw [Complex.norm_exp]
      simp only [Complex.mul_re, Complex.log_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    _ ≤ Real.exp (Real.log 64 * |c|) := Real.exp_le_exp.mpr hprod
    _ = Real.rpow 64 |c| :=
      (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 64) |c|).symm

/- Proof sketch. Write `u = 1 + M t`, `t = s + ζ` (`s ∈ [0,1]`, `‖ζ‖ < 1/128`), `M = M0 + μ`
(`‖μ‖ < 1/64`). Then `‖u - (1 + M0 s)‖ ≤ 9 ‖ζ‖ + ‖μ‖ ‖t‖ < 1/10`, so `Re u > 9/10` and
`‖u‖ < 10 + 1/10`. On the closed disc `D = closedBall u (1/4)`: `Re y > 3/5`, `‖y‖ < 21/2`,
`‖Complex.log y‖ ≤ |Real.log ‖y‖| + π/2 < 4`, so `‖δ log y‖ < 1/4`; the map
`T y = u - δ log y` sends `D` into `D` and is `1/8`-Lipschitz there (`‖log y - log y'‖ ≤
(5/3) ‖y - y'‖` on `Re > 3/5`). Its fixed point (Banach, `ContractingWith`) solves
`complexLogAction δ y = u` with `Re y > 1/2`, so `(δ, u) ∈ complexActionDomain` and, by
uniqueness (`complexLogAction_injective` or the local root lemma), it is
`complexActionCoordinate (δ, u) = complexActionTime ((δ, M), t)`. Membership in
`complexActionTimeDomain` needs `3/4 < Re u`; `complexActionRatioDomain` needs
`0 < Re (1 + M)` (`≥ 1 - 1/64`); the end ratio `y / (1 + M)` has positive real part (`|arg y|`
and `|arg (1 + M)|` are both `< π/4`: `|Im y| < 1/10 + 1/4 < Re y`, `|Im M| < 1/64`).
Bounds: `3/5 ≤ ‖y‖ ≤ 21/2`, `‖δ / y‖ ≤ 2 ‖δ‖`, `‖y / (y + δ)‖ = 1/‖1 + δ/y‖ < 2`;
`‖y / (1 + M)‖ ∈ [3/5 / (10 + 1/64), (21/2)/(1 - 1/64)] ⊆ [1/20, 11]`; for real `c`,
`‖exp (c log ξ)‖ = ‖ξ‖^c ≤ 64^{|c|}` when `‖ξ‖ ∈ [1/20, 11]`
(`Complex.norm_exp`, `Complex.log_re`, `Real.rpow` monotonicity). -/
/-- The holomorphic bounded-action coordinate on the residual layer room: for
`|δ| < 1/16`, `M` within `1/64` of `[0, 9]` and `t` within `1/128` of `[0, 1]`,
the point lies in the profile domain, the coordinate has norm between `1/2`
and `11`, the action factor `y / (y + δ)` has norm below `2`, and both
anchoring powers of exponent `c` have norm at most `64^{|c|}`. -/
theorem ly_action_room {δ M t : ℂ} {M0 : ℝ} (hM0 : M0 ∈ Icc (0 : ℝ) 9)
    (hδ : ‖δ‖ < 1 / 16) (hM : ‖M - (M0 : ℂ)‖ < 1 / 64)
    (ht : ∃ s ∈ Icc (0 : ℝ) 1, ‖t - (s : ℂ)‖ < 1 / 128) :
    ((δ, M), t) ∈ complexActionProfileDomain ∧
      (1 / 2 : ℝ) ≤ ‖complexActionTime ((δ, M), t)‖ ∧
      ‖complexActionTime ((δ, M), t)‖ ≤ 11 ∧
      ‖complexActionTime ((δ, M), t) / (complexActionTime ((δ, M), t) + δ)‖ < 2 ∧
      ∀ c : ℝ, ‖complexActionStartProfile c ((δ, M), t)‖ ≤ Real.rpow 64 |c| ∧
        ‖complexActionEndProfile c ((δ, M), t)‖ ≤ Real.rpow 64 |c| := by
  rcases ht with ⟨s, hs, hts⟩
  let u : ℂ := 1 + M * t
  let u₀ : ℂ := (1 : ℂ) + (M0 : ℂ) * (s : ℂ)
  have hu₀real : u₀ = ((1 + M0 * s : ℝ) : ℂ) := by
    dsimp [u₀]
    push_cast
    ring
  have hu₀bounds : 1 ≤ 1 + M0 * s ∧ 1 + M0 * s ≤ 10 := by
    constructor <;> nlinarith [hM0.1, hM0.2, hs.1, hs.2]
  have hu₀norm : ‖u₀‖ ≤ 10 := by
    rw [hu₀real, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) hu₀bounds.1)]
    exact hu₀bounds.2
  have hu₀re : u₀.re = 1 + M0 * s := by rw [hu₀real]; simp
  have hu₀im : u₀.im = 0 := by rw [hu₀real]; simp
  have hsnorm : ‖(s : ℂ)‖ = s := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
  have htnorm : ‖t‖ ≤ 1 + 1 / 128 := by
    calc
      ‖t‖ = ‖(t - (s : ℂ)) + (s : ℂ)‖ := by congr 1 <;> ring
      _ ≤ ‖t - (s : ℂ)‖ + ‖(s : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 128 := by
        rw [hsnorm]
        calc
          ‖t - (s : ℂ)‖ + s ≤ 1 / 128 + 1 := add_le_add hts.le hs.2
          _ = 1 + 1 / 128 := by ring
  have huDiff : u - u₀ = (M - (M0 : ℂ)) * t + (M0 : ℂ) * (t - (s : ℂ)) := by
    dsimp [u, u₀]
    push_cast
    ring
  have hM₀norm : ‖(M0 : ℂ)‖ = M0 := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM0.1]
  have huDiffNorm : ‖u - u₀‖ < 1 / 10 := by
    calc
      ‖u - u₀‖ = ‖(M - (M0 : ℂ)) * t + (M0 : ℂ) * (t - (s : ℂ))‖ := by rw [huDiff]
      _ ≤ ‖(M - (M0 : ℂ)) * t‖ + ‖(M0 : ℂ) * (t - (s : ℂ))‖ := norm_add_le _ _
      _ = ‖M - (M0 : ℂ)‖ * ‖t‖ + ‖(M0 : ℂ)‖ * ‖t - (s : ℂ)‖ := by rw [norm_mul, norm_mul]
      _ ≤ (1 / 64) * (1 + 1 / 128) + 9 * (1 / 128) := by
        rw [hM₀norm]
        exact add_le_add
          (mul_le_mul_of_nonneg hM.le htnorm (norm_nonneg (M - (M0 : ℂ))) (by norm_num))
          (mul_le_mul_of_nonneg hM0.2 hts.le hM0.1 (by norm_num))
      _ < 1 / 10 := by norm_num
  have huRe : (9 / 10 : ℝ) < u.re := by
    have h := Complex.abs_re_le_norm (u - u₀)
    rw [Complex.sub_re, hu₀re] at h
    have h' : |u.re - (1 + M0 * s)| < 1 / 10 := lt_of_le_of_lt h huDiffNorm
    have hlow := (abs_lt.mp h').1
    linarith [hu₀bounds.1, hlow]
  have huNorm : ‖u‖ < 101 / 10 := by
    calc
      ‖u‖ = ‖(u - u₀) + u₀‖ := by congr 1 <;> ring
      _ ≤ ‖u - u₀‖ + ‖u₀‖ := norm_add_le _ _
      _ < 101 / 10 := by linarith [huDiffNorm, hu₀norm]
  have hM₀complexNorm : ‖(M0 : ℂ)‖ = M0 := hM₀norm
  have hMnorm : ‖M‖ < 9 + 1 / 64 := by
    calc
      ‖M‖ = ‖(M0 : ℂ) + (M - (M0 : ℂ))‖ := by congr 1 <;> ring
      _ ≤ ‖(M0 : ℂ)‖ + ‖M - (M0 : ℂ)‖ := norm_add_le _ _
      _ < 9 + 1 / 64 := by rw [hM₀complexNorm]; exact add_lt_add_of_le_of_lt hM0.2 hM
  have hMre : -1 / 64 < M.re := by
    have h := Complex.abs_re_le_norm (M - (M0 : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h
    have h' : |M.re - M0| < 1 / 64 := lt_of_le_of_lt h hM
    have h'' := (abs_lt.mp h').1
    linarith [hM0.1]
  have hdRe : (63 / 64 : ℝ) < (1 + M).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith [hMre]
  have hdNorm : ‖(1 : ℂ) + M‖ < 10 + 1 / 64 := by
    have h := norm_add_le (1 : ℂ) M
    simpa using (lt_of_le_of_lt h (by rw [norm_one]; linarith [hMnorm]))
  let K : Set ℂ := Metric.closedBall u (1 / 4)
  let F : ℂ → ℂ := fun y => u - δ * Complex.log y
  have hKcomplete : IsComplete K := by
    dsimp [K]
    exact Metric.isClosed_closedBall.isComplete
  have huK : u ∈ K := by simp [K, Metric.mem_closedBall]
  have hKdist : ∀ y ∈ K, ‖y - u‖ ≤ 1 / 4 := by
    intro y hy
    simpa [K, Metric.mem_closedBall, dist_eq_norm] using hy
  have hyRoomRe : ∀ y ∈ K, (3 / 5 : ℝ) < y.re := by
    intro y hy
    have hdist := hKdist y hy
    have hRe := Complex.abs_re_le_norm (y - u)
    rw [Complex.sub_re] at hRe
    have hbound : |y.re - u.re| ≤ 1 / 4 := hRe.trans hdist
    have hlow := (abs_le.mp hbound).1
    linarith [huRe, hlow]
  have hyRoomNorm : ∀ y ∈ K, ‖y‖ < 21 / 2 := by
    intro y hy
    have hdist := hKdist y hy
    have hnorm : ‖y‖ ≤ ‖(y - u) + u‖ := by rw [sub_add_cancel]
    calc
      ‖y‖ ≤ ‖y - u‖ + ‖u‖ := by simpa [sub_add_cancel] using norm_add_le (y - u) u
      _ < 21 / 2 := by linarith [hdist, huNorm]
  have hlogRoom : ∀ y ∈ K, ‖Complex.log y‖ < 4 := by
    intro y hy
    exact ly_complex_log_norm_bound (hyRoomRe y hy)
      (lt_trans (hyRoomNorm y hy) (by norm_num))
  have hmaps : MapsTo F K K := by
    intro y hy
    have hmove : ‖F y - u‖ < 1 / 4 := by
      calc
        ‖F y - u‖ = ‖-(δ * Complex.log y)‖ := by
          have heq : F y - u = -(δ * Complex.log y) := by dsimp [F]; ring
          rw [heq]
        _ = ‖δ * Complex.log y‖ := norm_neg _
        _ = ‖δ‖ * ‖Complex.log y‖ := norm_mul _ _
        _ ≤ ‖δ‖ * 4 := mul_le_mul_of_nonneg_left (hlogRoom y hy).le (norm_nonneg δ)
        _ < (1 / 16) * 4 := mul_lt_mul_of_pos_right hδ (by norm_num)
        _ = 1 / 4 := by norm_num
    simpa [K, F, Metric.mem_closedBall, dist_eq_norm] using hmove.le
  have hcontract : ContractingWith (1 / 8 : NNReal) (hmaps.restrict F K K) := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro ⟨y, hy⟩ ⟨z, hz⟩
    have hlog := ly_complex_log_lipschitz (hyRoomRe z hz) (hyRoomRe y hy)
    have hdiff : F y - F z = -δ * (Complex.log y - Complex.log z) := by
      dsimp [F]
      ring
    have hcoef : ‖δ‖ * (5 / 3 : ℝ) ≤ 1 / 8 := by
      calc
        ‖δ‖ * (5 / 3 : ℝ) ≤ (1 / 16) * (5 / 3) :=
          mul_le_mul_of_nonneg_right hδ.le (by norm_num)
        _ ≤ 1 / 8 := by norm_num
    change dist (F y) (F z) ≤ (1 / 8 : ℝ) * dist y z
    rw [dist_eq_norm, dist_eq_norm, hdiff, norm_mul, norm_neg]
    calc
      ‖δ‖ * ‖Complex.log y - Complex.log z‖ ≤
          ‖δ‖ * ((5 / 3 : ℝ) * ‖y - z‖) :=
        mul_le_mul_of_nonneg_left hlog (norm_nonneg δ)
      _ = (‖δ‖ * (5 / 3 : ℝ)) * ‖y - z‖ := by ring
      _ ≤ (1 / 8 : ℝ) * ‖y - z‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
  obtain ⟨y, hyK, hfix, _, _⟩ :=
    hcontract.exists_fixedPoint' hKcomplete hmaps huK (edist_ne_top u (F u))
  have hfixEq : u - δ * Complex.log y = y := by
    change F y = y at hfix
    simpa [F] using hfix
  have hroot : complexLogAction δ y = u := by
    dsimp [complexLogAction]
    have hsum : y + δ * Complex.log y = (u - δ * Complex.log y) + δ * Complex.log y :=
      congrArg (fun q : ℂ => q + δ * Complex.log y) hfixEq.symm
    exact hsum.trans (sub_add_cancel _ _)
  have hyRe : (1 / 2 : ℝ) < y.re := by
    have := hyRoomRe y hyK
    linarith
  have hdeltaQuarter : ‖δ‖ < 1 / 4 := lt_trans hδ (by norm_num)
  have hdomain : (δ, u) ∈ complexActionDomain :=
    ⟨hdeltaQuarter, y, hyRe, hroot⟩
  have hcoordSpec := complexActionCoordinate_spec (δ, u) hdomain
  have hcoord : complexActionCoordinate (δ, u) = y := by
    apply complexLogAction_injective δ hdeltaQuarter hcoordSpec.1 hyRe
    exact hcoordSpec.2.trans hroot.symm
  have htime : complexActionTime ((δ, M), t) = y := by
    simpa [complexActionTime, complexActionArgument, u] using hcoord
  have htimeDomain : ((δ, M), t) ∈ complexActionTimeDomain := by
    refine ⟨?_, ?_⟩
    · simpa [complexActionArgument, u] using hdomain
    · change (3 / 4 : ℝ) < u.re
      exact lt_trans (by norm_num) huRe
  have hdPos : (0 : ℝ) < (1 + M).re := by
    have : (63 / 64 : ℝ) < (1 + M).re := hdRe
    linarith
  have hratioDomain : ((δ, M), t) ∈ complexActionRatioDomain := ⟨htimeDomain, hdPos⟩
  let d : ℂ := 1 + M
  have hdre : (63 / 64 : ℝ) < d.re := by simpa [d] using hdRe
  have hdne : d ≠ 0 := by
    intro h
    rw [h] at hdre
    norm_num at hdre
  have hMim : |M.im| < 1 / 64 := by
    have h := Complex.abs_im_le_norm (M - (M0 : ℂ))
    have heq : (M - (M0 : ℂ)).im = M.im := by simp
    rw [heq] at h
    exact lt_of_le_of_lt h hM
  have hdIm : |d.im| < 1 / 64 := by simpa [d, Complex.add_im] using hMim
  have huIm : |u.im| < 1 / 10 := by
    have h := Complex.abs_im_le_norm (u - u₀)
    have heq : (u - u₀).im = u.im := by rw [Complex.sub_im, hu₀im]; simp
    rw [heq] at h
    exact lt_of_le_of_lt h huDiffNorm
  have hyIm : |y.im| < 7 / 20 := by
    have hdist := hKdist y hyK
    have h := Complex.abs_im_le_norm (y - u)
    have heq : y.im = u.im + (y - u).im := by simp [Complex.sub_im] <;> ring
    rw [heq]
    calc
      |u.im + (y - u).im| ≤ |u.im| + |(y - u).im| := abs_add_le _ _
      _ < 1 / 10 + 1 / 4 := add_lt_add_of_lt_of_le huIm (h.trans hdist)
      _ = 7 / 20 := by norm_num
  have hyreStrong : (13 / 20 : ℝ) < y.re := by
    have hdist := hKdist y hyK
    have h := Complex.abs_re_le_norm (y - u)
    rw [Complex.sub_re] at h
    have h' : |y.re - u.re| ≤ 1 / 4 := h.trans hdist
    have hlow := (abs_le.mp h').1
    linarith [huRe, hlow]
  have hcross : -((7 / 20 : ℝ) * (1 / 64)) ≤ y.im * d.im := by
    have habs : |y.im * d.im| ≤ (7 / 20 : ℝ) * (1 / 64) := by
      rw [abs_mul]
      exact mul_le_mul hyIm.le hdIm.le (abs_nonneg _) (by norm_num)
    have hneg := neg_abs_le (y.im * d.im)
    linarith
  have hrealProduct : (13 / 20 : ℝ) * (63 / 64) < y.re * d.re := by
    calc
      (13 / 20 : ℝ) * (63 / 64) < (13 / 20) * d.re := by gcongr
      _ < y.re * d.re := by gcongr
  have hratioNumerator : (0 : ℝ) < y.re * d.re + y.im * d.im := by
    nlinarith [hrealProduct, hcross]
  have hdNormPos : (0 : ℝ) < ‖d‖ := lt_trans (by norm_num) (lt_of_lt_of_le hdre (Complex.re_le_norm d))
  have hratioPos : (0 : ℝ) < (y / d).re := by
    rw [Complex.div_re, ← add_div]
    apply div_pos hratioNumerator
    rw [Complex.normSq_eq_norm_sq]
    exact sq_pos_of_pos hdNormPos
  have hprofileDomain : ((δ, M), t) ∈ complexActionProfileDomain := by
    refine ⟨hratioDomain, ?_⟩
    change (0 : ℝ) < (complexActionEndRatio ((δ, M), t)).re
    rw [complexActionEndRatio, htime]
    simpa [d] using hratioPos
  have hyNormLo : (3 / 5 : ℝ) < ‖y‖ := lt_of_lt_of_le (hyRoomRe y hyK) (Complex.re_le_norm y)
  have hyNormHi : ‖y‖ ≤ 11 := le_of_lt (lt_trans (hyRoomNorm y hyK) (by norm_num))
  have hdNormLo : (63 / 64 : ℝ) < ‖d‖ := lt_of_lt_of_le hdre (Complex.re_le_norm d)
  have hdNormHi : ‖d‖ < 11 := lt_trans hdNorm (by norm_num)
  have hratioNormLo : (1 / 20 : ℝ) < ‖y / d‖ := by
    rw [Complex.norm_div]
    apply (lt_div_iff₀ hdNormPos).2
    calc
      (1 / 20 : ℝ) * ‖d‖ < 11 / 20 := by nlinarith [hdNormHi]
      _ < 3 / 5 := by norm_num
      _ < ‖y‖ := hyNormLo
  have hratioNormHi : ‖y / d‖ ≤ 11 := by
    rw [Complex.norm_div]
    apply (div_le_iff₀ hdNormPos).2
    nlinarith [hyRoomNorm y hyK, hdNormLo]
  have hyne : y ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hyNormLo)
  have hdeltaOverY : ‖δ / y‖ < 5 / 48 := by
    rw [Complex.norm_div]
    apply (div_lt_iff₀ (lt_trans (by norm_num) hyNormLo)).2
    calc
      ‖δ‖ < 1 / 16 := hδ
      _ = (5 / 48 : ℝ) * (3 / 5) := by norm_num
      _ < (5 / 48 : ℝ) * ‖y‖ := by gcongr
  have hdenLower : (1 / 2 : ℝ) < ‖(1 : ℂ) + δ / y‖ := by
    have htriangle : (1 : ℝ) ≤ ‖(1 : ℂ) + δ / y‖ + ‖δ / y‖ := by
      have hcancel : ((1 : ℂ) + δ / y) - δ / y = 1 := by ring
      calc
        1 = ‖(1 : ℂ)‖ := by simp
        _ = ‖((1 : ℂ) + δ / y) - δ / y‖ := by rw [hcancel]
        _ ≤ ‖(1 : ℂ) + δ / y‖ + ‖δ / y‖ := norm_sub_le _ _
    linarith [hdeltaOverY]
  have hdenne : (1 : ℂ) + δ / y ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hdenLower)
  have hsumEq : y + δ = y * ((1 : ℂ) + δ / y) := by
    field_simp [hyne] <;> ring
  have hsumne : y + δ ≠ 0 := by rw [hsumEq]; exact mul_ne_zero hyne hdenne
  have hfactorEq : y / (y + δ) = ((1 : ℂ) + δ / y)⁻¹ := by
    field_simp [hyne, hsumne, hdenne] <;> ring
  have hfactor : ‖y / (y + δ)‖ < 2 := by
    calc
      ‖y / (y + δ)‖ = 1 / ‖(1 : ℂ) + δ / y‖ := by rw [hfactorEq, norm_inv, one_div]
      _ < 1 / (1 / 2) := one_div_lt_one_div_of_lt (by norm_num) hdenLower
      _ = 2 := by norm_num
  have hfactorTime :
      ‖complexActionTime ((δ, M), t) /
          (complexActionTime ((δ, M), t) + δ)‖ < 2 := by
    simpa [htime] using hfactor
  refine ⟨hprofileDomain, ?_, ?_, hfactorTime, ?_⟩
  · rw [htime]
    exact le_trans (by norm_num : (1 / 2 : ℝ) ≤ 3 / 5) hyNormLo.le
  · rw [htime]
    exact hyNormHi
  · intro c
    constructor
    · change ‖Complex.exp (Complex.log (complexActionTime ((δ, M), t)) * (c : ℂ))‖ ≤ _
      rw [htime]
      exact ly_exp_log_bound (by linarith [hyNormLo]) hyNormHi
    · change ‖Complex.exp (Complex.log (complexActionEndRatio ((δ, M), t)) * (c : ℂ))‖ ≤ _
      rw [complexActionEndRatio, htime]
      exact ly_exp_log_bound hratioNormLo.le hratioNormHi

end Hilbert16.PowerAnnuli
