import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Tools.InitialRoomLogSlope
import Hilbert16.CleanRoom.Tools.JointLawRaisedSidePhase
import Hilbert16.FlagContours.Band
import Hilbert16.FlagContours.SideDeriv
import Hilbert16.FlagContours.Slice
import Hilbert16.FlagContours.Trig
import Hilbert16.PackageProofs.RetainedContours.Construction.SideDerivPart1
/-! # The vertical derivative of the raised side inside the old band -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FlagContours
open Hilbert16.FramePolynomial.ChartRoomAssembly (initialOldRoom_norm_logarithm_derivative)
open Set
open scoped BigOperators

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

private theorem oldRoom_real_log_slope (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u t : ℝ}
    (inside : atHeight sign u t ∈ (G.room sign j).domain) :
    |(dlg (G.determination sign j) sign j u t).re| ≤ G.error.value u * P.rate j u := by
  let L := G.determination sign j
  let z := atHeight sign u t
  have derivative := logarithm_differentiableAt L j (G.domain_inside sign j inside)
  have realDerivative : HasFDerivAt (fun y => (L.logarithm j y).re)
      (Complex.reCLM.comp (fderiv ℝ (L.logarithm j) z)) z :=
    Complex.reCLM.hasFDerivAt.comp z derivative.hasFDerivAt
  have realApply : fderiv ℝ (fun y => (L.logarithm j y).re) z Complex.I =
      (fderiv ℝ (L.logarithm j) z Complex.I).re := by
    rw [realDerivative.fderiv]
    rfl
  change |(dlg L sign j u t).re| ≤ _
  rw [dlg_eq_smul, Complex.smul_re, smul_eq_mul, abs_mul, abs_lateralSign, one_mul, ← realApply]
  simpa only [z, atHeight_re] using G.vertical_real_speed sign j j z le_rfl inside

/-- On the segment from the retained good contour to the old side,
the own vertical derivative dominates the raised later-scale terms
and the polynomial margin.
Source: 02-flags.tex:352–364,581–630,659–697. -/
theorem raisedSide_barrier_derivative_bounds_at_power (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {u t w ratio K : ℝ} (powerLower : 2 ≤ K) (powerUpper : K ≤ 4)
    (past : (G.room sign j).start < u) (weight : 0 ≤ w) (ratioPos : 0 ≤ ratio)
    (smaller : w * m * ratio ≤ 1 / 32) (error : G.error.value u ≤ 1 / 100)
    (large : 11 ≤ P.referenceLog j u) (inside : atHeight sign u t ∈ (G.room sign j).domain)
    (sine : 1 / 2 ≤ Real.sin (th (G.determination sign j) sign j u t))
    (later : ∀ l, j < l → Real.exp (rl (G.determination sign j) sign l u t) ≤
      ratio * Real.exp (rl (G.determination sign j) sign j u t)) :
    ∃ d, HasDerivAt (fun v => ((G.determination sign j).barrier j w K (atHeight sign u v)).re) d t ∧
      -(3 * (Real.exp (rl (G.determination sign j) sign j u t) * P.rate j u)) ≤ d ∧
      d ≤ -(1 / 8) * (Real.exp (rl (G.determination sign j) sign j u t) * P.rate j u) := by
  let L := G.determination sign j
  let z := atHeight sign u t
  let speed := P.rate j u
  let E := Real.exp (rl L sign j u t)
  let X := E * speed
  let e := G.error.value u
  have domain := G.domain_inside sign j inside
  have elog : 0 ≤ e := G.error.nonnegative u
  have speedPos : 0 < speed := G.rates_positive sign j u past
  have expPos : 0 < E := Real.exp_pos _
  have xPos : 0 < X := mul_pos expPos speedPos
  have angular := G.angular_speed sign j j z le_rfl inside
  rw [show z.re = u from atHeight_re sign u t, ← signed_im_dlg L sign j domain] at angular
  have phaseSpeed : (1 - e) * speed ≤ lateralSign sign * (dlg L sign j u t).im := by
    linarith only [(abs_le.mp angular).1]
  have signedNonneg : 0 ≤ lateralSign sign * (dlg L sign j u t).im :=
    (mul_nonneg (by linarith) speedPos.le).trans phaseSpeed
  have realContribution : Real.cos (th L sign j u t) * (dlg L sign j u t).re ≤ e * speed := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (one_mul _) |>.trans
      (oldRoom_real_log_slope G inside)
  have imagContribution : 1 / 2 * ((1 - e) * speed) ≤
      Real.sin (th L sign j u t) * (lateralSign sign * (dlg L sign j u t).im) :=
    mul_le_mul sine phaseSpeed (mul_nonneg (by linarith) speedPos.le) (sine.trans' (by norm_num))
  have errorTerm : e * speed ≤ speed / 100 := by
    have h := mul_le_mul_of_nonneg_right error speedPos.le
    linarith only [h]
  have ownTerm : (Complex.exp (lg L sign j u t) * dlg L sign j u t).re ≤ -(1 / 4) * X := by
    rw [re_exp_mul]
    calc
      _ ≤ E * (-(1 / 4) * speed) := by
        apply mul_le_mul_of_nonneg_left _ expPos.le
        linarith only [realContribution, imagContribution, errorTerm, speedPos]
      _ = _ := by dsimp [X]; ring
  have twoRate (l : Fin m) (jl : j ≤ l) : ‖dlg L sign l u t‖ ≤ 2 * speed := by
    have slower : P.rate l u ≤ speed := by
      rcases jl.lt_or_eq with h | rfl
      · exact (G.real_rate_order sign j j l u past h).le
      · exact le_rfl
    have laterPast : (G.room sign l).start < u := by
      rw [G.common_start, ← G.common_start sign j]
      exact past
    apply (initialOldRoom_norm_logarithm_derivative G jl inside).trans
    exact mul_le_mul (by linarith) slower (G.rates_positive sign l u laterPast).le (by norm_num)
  have ownLower : -(2 * X) ≤ (Complex.exp (lg L sign j u t) * dlg L sign j u t).re := by
    have h := Complex.abs_re_le_norm (Complex.exp (lg L sign j u t) * dlg L sign j u t)
    rw [norm_mul, Complex.norm_exp] at h
    have normBound := h.trans (mul_le_mul_of_nonneg_left (twoRate j le_rfl) expPos.le)
    have upper : |(Complex.exp (lg L sign j u t) * dlg L sign j u t).re| ≤ 2 * X :=
      normBound.trans_eq (by dsimp [X, E, rl]; ring)
    exact (abs_le.mp upper).1
  let terms := Finset.univ.filter (j < ·)
  let laterDeriv (l : Fin m) := (Complex.exp (lg L sign l u t) * dlg L sign l u t).re
  have laterBound : |w * ∑ l ∈ terms, laterDeriv l| ≤ X / 16 := by
    rw [abs_mul, abs_of_nonneg weight]
    have card : (terms.card : ℝ) ≤ m := by
      have h := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (j < ·)
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact_mod_cast h
    calc
      _ ≤ w * ∑ l ∈ terms, |laterDeriv l| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) weight
      _ ≤ w * ∑ _l ∈ terms, ratio * (2 * X) := by
        apply mul_le_mul_of_nonneg_left _ weight
        apply Finset.sum_le_sum
        intro l included
        have jl := (Finset.mem_filter.mp included).2
        apply (Complex.abs_re_le_norm _).trans
        rw [norm_mul, Complex.norm_exp]
        exact (mul_le_mul (later l jl) (twoRate l jl.le) (norm_nonneg _) (mul_nonneg ratioPos expPos.le)).trans_eq
          (by dsimp [X]; ring)
      _ = (w * (terms.card : ℝ) * ratio) * (2 * X) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (1 / 32) * (2 * X) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left card weight) ratioPos).trans smaller
      _ = _ := by ring
  have logRe : 10 ≤ (lg L sign j u t).re := by
    have near := G.angular_real sign j j z le_rfl inside
    rw [show z.re = u from atHeight_re sign u t] at near
    exact (by linarith [(abs_le.mp near).1] : 10 ≤ (L.logarithm j z).re)
  have logNorm := logRe.trans (Complex.re_le_norm _)
  have slit : lg L sign j u t ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have polynomial : ‖margin L j K z‖ ≤ E / 100 := by
    change ‖Complex.exp (lg L sign j u t) / Complex.exp ((K : ℂ) * Complex.log (lg L sign j u t))‖ ≤ _
    rw [norm_exp_div_cpowK _ _ (Complex.slitPlane_ne_zero slit)]
    have inverse : ‖lg L sign j u t‖ ^ (-K) ≤ 1 / 100 := by
      calc
        _ ≤ ‖lg L sign j u t‖ ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [powerLower])
        _ = 1 / ‖lg L sign j u t‖ ^ 2 := by rw [Real.rpow_neg (norm_nonneg _), one_div]; norm_cast
        _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
    exact (mul_le_mul_of_nonneg_left inverse expPos.le).trans_eq (by dsimp [E, rl]; ring)
  have normalizer : ‖(1 : ℂ) - (K : ℂ) / lg L sign j u t‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    have h : ‖(K : ℂ) / lg L sign j u t‖ ≤ 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [powerLower]),
        div_le_iff₀ (by linarith), one_mul]
      linarith [powerUpper]
    simpa only [norm_one, one_add_one_eq_two] using add_le_add (le_refl (1 : ℝ)) h
  have marginBound : |(margin L j K z * dlg L sign j u t *
      (1 - (K : ℂ) / lg L sign j u t)).re| ≤ X / 25 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, norm_mul]
    have h := mul_le_mul polynomial (twoRate j le_rfl) (norm_nonneg _) (by positivity : 0 ≤ E / 100)
    exact (mul_le_mul h normalizer (norm_nonneg _) (by positivity)).trans_eq (by dsimp [X]; ring)
  refine ⟨_, barrier_hasDerivAt L sign j w K domain slit, ?_⟩
  let d := (Complex.exp (lg L sign j u t) * dlg L sign j u t).re - w * ∑ l ∈ terms, laterDeriv l -
    (margin L j K z * dlg L sign j u t * (1 - (K : ℂ) / lg L sign j u t)).re
  change -(3 * X) ≤ d ∧ d ≤ -(1 / 8) * X
  dsimp only [d]
  exact ⟨by linarith only [ownLower, (abs_le.mp laterBound).2, (abs_le.mp marginBound).2, xPos],
    by linarith only [ownTerm, (abs_le.mp laterBound).1, (abs_le.mp marginBound).1, xPos]⟩

/-- Derivative bounds at the earlier band's prescribed side power. -/
theorem raisedSide_barrier_derivative_bounds (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {u t w ratio : ℝ} (past : (G.room sign j).start < u) (weight : 0 ≤ w) (ratioPos : 0 ≤ ratio)
    (smaller : w * m * ratio ≤ 1 / 32) (error : G.error.value u ≤ 1 / 100)
    (large : 11 ≤ P.referenceLog j u) (inside : atHeight sign u t ∈ (G.room sign j).domain)
    (sine : 1 / 2 ≤ Real.sin (th (G.determination sign j) sign j u t))
    (later : ∀ l, j < l → Real.exp (rl (G.determination sign j) sign l u t) ≤
      ratio * Real.exp (rl (G.determination sign j) sign j u t)) :
    ∃ d, HasDerivAt (fun v => ((G.determination sign j).barrier j w G.sidePower (atHeight sign u v)).re) d t ∧
      -(3 * (Real.exp (rl (G.determination sign j) sign j u t) * P.rate j u)) ≤ d ∧
      d ≤ -(1 / 8) * (Real.exp (rl (G.determination sign j) sign j u t) * P.rate j u) :=
  raisedSide_barrier_derivative_bounds_at_power G G.sidePower_lower G.sidePower_upper
    past weight ratioPos smaller error large inside sine later

#print axioms raisedSide_barrier_derivative_bounds_at_power
#print axioms raisedSide_barrier_derivative_bounds
end Hilbert16.CleanRoom.JointGrowth
