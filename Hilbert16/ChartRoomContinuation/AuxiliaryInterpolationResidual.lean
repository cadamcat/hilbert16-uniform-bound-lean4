import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationCorrectionDegrees
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AuxiliaryInterpolation
import Hilbert16.ChartRoomContinuation.InterpolationInitialTaylorAtHeight
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationCoefficients
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationScheme
import Hilbert16.ImplicitRoots.InterpolationTarget
import Hilbert16.ImplicitRoots.InterpolationTerms
import Hilbert16.ImplicitRoots.StripTanh
/-! # The residual of the primary interpolant at an auxiliary height -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped BigOperators

private theorem abs_tan_le_twice {x : ℝ} (small : |x| ≤ Real.pi / 4) :
    |Real.tan x| ≤ 2 * |x| := by
  have lower : (1 / 2 : ℝ) ≤ Real.cos x := by
    rw [← Real.cos_abs x, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have positive : 0 < Real.cos x := (by norm_num : (0 : ℝ) < 1 / 2).trans_le lower
  rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos positive, div_le_iff₀ positive]
  exact Real.abs_sin_le_abs.trans (by nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr lower)])

private theorem parityBasis_at_height (u : ℝ) {c c₀ g : ℝ} {r d : ℕ}
    (hc₀ : 0 ≤ c₀) (scale : c₀ ≤ c) (scaleSmall : c ≤ 1) (strip : c * |g| ≤ Real.pi / 4)
    (short : |g| ≤ 1) (low : r < d) (high : d ≤ r + 2) :
    ‖interpolationBasis c c₀ u d ((u : ℂ) + Complex.I * g)‖ ≤ 2 ^ (r + 3) * |g| ^ (r + 1) := by
  have hc : 0 ≤ c := hc₀.trans scale
  have shift : (u : ℂ) + Complex.I * g - u = Complex.I * g := by ring
  have bump : ‖bumpC c₀ (Complex.I * g)‖ ≤ 2 := by
    apply norm_one_sub_tanh_sq_le_two
    have im : (Complex.I * (g : ℂ)).im = g := by simp
    rw [im_mul_ofReal, im, abs_mul, abs_of_nonneg hc₀]
    exact (mul_le_mul_of_nonneg_right scale (abs_nonneg g)).trans strip
  have scaled : |c * g| = c * |g| := by rw [abs_mul, abs_of_nonneg hc]
  have tangent : |Real.tan (c * g)| ≤ 2 * |g| :=
    (abs_tan_le_twice (scaled.trans_le strip)).trans <|
      mul_le_mul_of_nonneg_left (scaled.trans_le (mul_le_of_le_one_left (abs_nonneg g) scaleSmall))
        (by norm_num)
  rw [interpolationBasis_eq, shift, basisC, norm_mul, norm_pow, tanh_I_mul, norm_mul,
    Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  calc
    _ ≤ 2 * (2 * |g|) ^ d :=
      mul_le_mul bump (pow_le_pow_left₀ (abs_nonneg _) tangent _) (pow_nonneg (abs_nonneg _) _) (by norm_num)
    _ = 2 ^ (d + 1) * |g| ^ d := by rw [mul_pow, pow_succ']; ring
    _ ≤ 2 ^ (r + 3) * |g| ^ (r + 1) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
        (pow_le_pow_of_le_one (abs_nonneg _) short (by omega)) (pow_nonneg (abs_nonneg _) _) (by positivity)

/-- The auxiliary term gains two powers on a vertical window containing the
primary height. The higher basis degree supplies the gain in the first
summand, and the squared tangent at the primary height supplies it in the
second. Source: `04-calculus.tex:714–745,795–812`. -/
theorem auxiliaryInterpolationBasis_norm_on_vertical_window (u : ℝ)
    {c c₀ h v ρ : ℝ} {r d : ℕ}
    (hc₀ : 0 ≤ c₀) (scale : c₀ ≤ c) (scaleSmall : c ≤ 1) (strip : c * ρ ≤ Real.pi / 4)
    (short : ρ ≤ 1) (primaryHeight : |h| ≤ ρ) (evaluationHeight : |v| ≤ ρ)
    (low : r < d) (high : d ≤ r + 2) :
    ‖auxiliaryInterpolationBasis c c₀ u h d ((u : ℂ) + Complex.I * v)‖ ≤
      2 ^ (r + 6) * ρ ^ (r + 3) := by
  have cNonnegative := hc₀.trans scale
  have radiusNonnegative := (abs_nonneg v).trans evaluationHeight
  have vStrip := (mul_le_mul_of_nonneg_left evaluationHeight cNonnegative).trans strip
  have vShort := evaluationHeight.trans short
  have hStrip : |c * h| ≤ Real.pi / 4 := by
    rw [abs_mul, abs_of_nonneg cNonnegative]
    exact (mul_le_mul_of_nonneg_left primaryHeight cNonnegative).trans strip
  have tangent : |Real.tan (c * h)| ≤ 2 * ρ :=
    (abs_tan_le_twice hStrip).trans (mul_le_mul_of_nonneg_left
      (by rw [abs_mul, abs_of_nonneg cNonnegative]
          exact (mul_le_of_le_one_left (abs_nonneg h) scaleSmall).trans primaryHeight) (by norm_num))
  have tangentSq : |Real.tan (c * h) ^ 2| ≤ 4 * ρ ^ 2 := by
    rw [abs_pow]
    calc
      _ ≤ (2 * ρ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) tangent _
      _ = _ := by ring
  have base :
      ‖interpolationBasis c c₀ u d ((u : ℂ) + Complex.I * v)‖ ≤ 2 ^ (r + 3) * ρ ^ (r + 1) :=
    (parityBasis_at_height u hc₀ scale scaleSmall vStrip vShort low high).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) evaluationHeight _) (by positivity))
  have higher :
      ‖interpolationBasis c c₀ u (d + 2) ((u : ℂ) + Complex.I * v)‖ ≤
        2 ^ (r + 5) * ρ ^ (r + 3) := by
    have hb := parityBasis_at_height u hc₀ scale scaleSmall vStrip vShort
      (r := r + 2) (d := d + 2) (by omega) (by omega)
    exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) evaluationHeight _) (by positivity))
  rw [auxiliaryInterpolationBasis]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ 2 ^ (r + 5) * ρ ^ (r + 3) + (4 * ρ ^ 2) * (2 ^ (r + 3) * ρ ^ (r + 1)) := by
      apply add_le_add higher
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul tangentSq base (norm_nonneg _) (by positivity)
    _ = _ := by
      have exponent : ρ ^ (r + 3) = ρ ^ (r + 1) * ρ ^ 2 := by
        exact pow_add ρ (r + 1) 2
      have coefficient : (2 : ℝ) ^ (r + 5) = 2 ^ (r + 3) * 4 := by
        rw [show r + 5 = (r + 3) + 2 by omega, pow_add]
        norm_num
      rw [show (2 : ℝ) ^ (r + 6) = 2 ^ (r + 5) * 2 from pow_succ _ _, coefficient, exponent]
      ring

/-- At any evaluation height in a window containing the primary height, the
finite interpolant approximates a target with the same Taylor data. The
window radius controls both the Taylor remainder and the parity corrections.
Source: `04-calculus.tex:695–712,729–745,775–784`. -/
theorem lowerJetInterpolant_residual_on_vertical_window
    {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}
    (D : OrdinaryInterpolationDatum Q) {c₀ C g ρ K L : ℝ} (hc₀ : 0 < c₀) (scale : c₀ ≤ iScale Q)
    (constant : 0 ≤ C) (targetConstant : 0 ≤ K)
    (height : |g| < Q.width) (short : ρ ≤ 1) (primaryHeight : |D.height| ≤ ρ) (window : |g| ≤ ρ)
    (J : LowerJetInterpolant Q D (iScale Q) c₀ C) (target : ComplexSpace n)
    (initialBound : bumpConst (Q.matchOrder + 1) * c₀ * ‖D.jet 0 - b‖ +
      basisConst Q.width (Q.matchOrder + 1) * iSize Q J.coefficient 0 0 ≤ L)
    (targetBound : ∀ j, ‖target j - ∑ a ∈ Finset.range (Q.matchOrder + 1),
        (Complex.I * (g : ℂ)) ^ a / (a.factorial : ℂ) * (D.jet a j : ℂ)‖ ≤
      K * ρ ^ (Q.errorOrder - 1)) :
    ‖target - J.test.value ((D.anchor : ℂ) + Complex.I * g)‖ ≤
      (K + L + C * (1 + Q.targetError) * 2 ^ (Q.lowerOrder + 3)) * ρ ^ (Q.errorOrder - 1) := by
  have radiusNonnegative : 0 ≤ ρ := (abs_nonneg g).trans window
  let c := iScale Q
  let z : ℂ := (D.anchor : ℂ) + Complex.I * g
  let r := Q.lowerOrder
  let E := Q.errorOrder
  let B := bumpConst (Q.matchOrder + 1) * c₀ * ‖D.jet 0 - b‖ +
    basisConst Q.width (Q.matchOrder + 1) * iSize Q J.coefficient 0 0
  let A := C * (1 + Q.targetError)
  let series (j : Fin n) := ∑ a ∈ Finset.range (Q.matchOrder + 1),
    (Complex.I * (g : ℂ)) ^ a / (a.factorial : ℂ) * (D.jet a j : ℂ)
  have Bnonnegative : 0 ≤ B := by
    have h₁ := bumpConst_nonneg (Q.matchOrder + 1)
    have h₂ := basisConst_nonneg Q.width_positive (Q.matchOrder + 1)
    have h₃ := iSize_nonneg Q J.coefficient (0 : Space n) 0
    dsimp [B]
    positivity
  have Lnonnegative := Bnonnegative.trans initialBound
  have Anonnegative : 0 ≤ A := mul_nonneg constant (by have := Q.targetError_nonnegative; positivity)
  have fact : (1 : ℝ) ≤ Q.matchOrder.factorial := by
    exact_mod_cast Nat.factorial_pos Q.matchOrder
  have seriesEq (j : Fin n) :
      realTaylor Q.matchOrder (fun t => interpolationInitial D c c₀ J.coefficient t j) D.anchor g =
        series j := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [J.initial_match a (Nat.le_of_lt_succ (Finset.mem_range.mp ha)) j]
  have initialError (j : Fin n) :
      ‖interpolationInitial D c c₀ J.coefficient z j - series j‖ ≤ L * ρ ^ (E - 1) := by
    have taylor := interpolationInitial_taylor_at_height D hc₀ scale height J.coefficient j
    rw [seriesEq] at taylor
    calc
      _ ≤ B * |g| ^ (Q.matchOrder + 1) / Q.matchOrder.factorial := taylor
      _ ≤ B * |g| ^ (Q.matchOrder + 1) :=
        div_le_self (mul_nonneg Bnonnegative (pow_nonneg (abs_nonneg _) _)) fact
      _ ≤ L * ρ ^ (Q.matchOrder + 1) :=
        mul_le_mul initialBound (pow_le_pow_left₀ (abs_nonneg _) window _) (pow_nonneg (abs_nonneg _) _) Lnonnegative
      _ ≤ L * ρ ^ (E - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one radiusNonnegative short
          ((Nat.sub_le _ _).trans Q.matched_remainder)) Lnonnegative
  obtain ⟨evenLow, evenHigh, oddLow, oddHigh⟩ := interpolation_correction_degrees r
  have strip : c * |g| ≤ Real.pi / 4 := by
    have := iScale_mul_width' Q
    have compare := mul_le_mul_of_nonneg_left height.le (iScale_pos Q).le
    dsimp [c]
    linarith [Real.pi_pos]
  have correction (v : Space n) {d : ℕ} (low : r < d) (high : d ≤ r + 2) (j : Fin n) :
      ‖(v j : ℂ) * interpolationBasis c c₀ D.anchor d z‖ ≤ ‖v‖ * (2 ^ (r + 3) * ρ ^ (r + 1)) := by
    rw [norm_mul, Complex.norm_real]
    have basis := parityBasis_at_height D.anchor hc₀.le scale (iScale_le_one Q) strip (window.trans short) low high
    exact mul_le_mul (norm_le_pi_norm _ j)
      (basis.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) window _) (by positivity)))
      (norm_nonneg _) (norm_nonneg _)
  have correctionSize : ‖J.evenCorrection‖ + ‖J.oddCorrection‖ ≤ A * ρ ^ (E - r - 2) :=
    J.correction_bound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) primaryHeight _) Anonnegative)
  have exponent : E - r - 2 + (r + 1) = E - 1 := by
    have := Q.error_margin
    dsimp [E, r]
    omega
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  let d := target j - series j
  let e := interpolationInitial D c c₀ J.coefficient z j - series j
  let ev := (J.evenCorrection j : ℂ) * interpolationBasis c c₀ D.anchor (interpolationEven r) z
  let od := (J.oddCorrection j : ℂ) * interpolationBasis c c₀ D.anchor (interpolationOdd r) z
  have correctionError : ‖ev + od‖ ≤ A * 2 ^ (r + 3) * ρ ^ (E - 1) := by
    calc
      _ ≤ ‖ev‖ + ‖od‖ := norm_add_le _ _
      _ ≤ (‖J.evenCorrection‖ + ‖J.oddCorrection‖) * (2 ^ (r + 3) * ρ ^ (r + 1)) := by
        rw [add_mul]
        exact add_le_add (correction _ evenLow evenHigh j) (correction _ oddLow oddHigh j)
      _ ≤ (A * ρ ^ (E - r - 2)) * (2 ^ (r + 3) * ρ ^ (r + 1)) :=
        mul_le_mul_of_nonneg_right correctionSize (by positivity)
      _ = _ := by rw [← exponent, pow_add]; ring
  change ‖target j - J.test.value z j‖ ≤ _
  have split : target j - J.test.value z j = d - e - (ev + od) := by
    rw [J.formula]
    dsimp [d, e, ev, od, r, c]
    ring
  calc
    _ = ‖d - e - (ev + od)‖ := congrArg norm split
    _ ≤ ‖d‖ + ‖e‖ + ‖ev + od‖ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le d e) le_rfl)
    _ ≤ K * ρ ^ (E - 1) + L * ρ ^ (E - 1) + A * 2 ^ (r + 3) * ρ ^ (E - 1) :=
      add_le_add (add_le_add (targetBound j) (initialError j)) correctionError
    _ = _ := by dsimp [A, E, r]; ring

/-- At an auxiliary height at least as large in magnitude as the primary
height, the original finite interpolant approximates a target with the same
Taylor data. The primary parity corrections cost at most one power of the
auxiliary height, since their two degrees are between `r + 1` and `r + 2`.
Source: `04-calculus.tex:695–712,729–745,775–784`. -/
theorem lowerJetInterpolant_residual_at_auxiliary_height
    {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}
    (D : OrdinaryInterpolationDatum Q) {c₀ C g K L : ℝ} (hc₀ : 0 < c₀) (scale : c₀ ≤ iScale Q)
    (constant : 0 ≤ C) (targetConstant : 0 ≤ K)
    (height : |g| < Q.width) (short : |g| ≤ 1) (ordered : |D.height| ≤ |g|)
    (J : LowerJetInterpolant Q D (iScale Q) c₀ C) (target : ComplexSpace n)
    (initialBound : bumpConst (Q.matchOrder + 1) * c₀ * ‖D.jet 0 - b‖ +
      basisConst Q.width (Q.matchOrder + 1) * iSize Q J.coefficient 0 0 ≤ L)
    (targetBound : ∀ j, ‖target j - ∑ a ∈ Finset.range (Q.matchOrder + 1),
        (Complex.I * (g : ℂ)) ^ a / (a.factorial : ℂ) * (D.jet a j : ℂ)‖ ≤
      K * |g| ^ (Q.errorOrder - 1)) :
    ‖target - J.test.value ((D.anchor : ℂ) + Complex.I * g)‖ ≤
      (K + L + C * (1 + Q.targetError) * 2 ^ (Q.lowerOrder + 3)) * |g| ^ (Q.errorOrder - 1) :=
  lowerJetInterpolant_residual_on_vertical_window D hc₀ scale constant targetConstant height short
    ordered le_rfl J target initialBound targetBound

#print axioms auxiliaryInterpolationBasis_norm_on_vertical_window
#print axioms lowerJetInterpolant_residual_on_vertical_window
#print axioms lowerJetInterpolant_residual_at_auxiliary_height

end Hilbert16.FramePolynomial.ChartRoomAssembly
