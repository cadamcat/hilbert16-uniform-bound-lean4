import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialSmallerHeightCorrection
import Hilbert16.ChartRoomContinuation.InterpolationInitialTaylorAtHeight
import Hilbert16.ImplicitRoots.InterpolationCoefficients
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationScheme
/-! # The complete Taylor residual at a smaller auxiliary height -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped BigOperators

/-- The canonical primary interpolant retains the full Taylor error order
at an auxiliary height of smaller absolute value. Source
`04-calculus.tex:695–745,775–784`. -/
theorem initialInterpolant_residual_at_smaller_height
    {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}
    (D : OrdinaryInterpolationDatum Q) {c₀ g K L : ℝ} (hc₀ : 0 < c₀) (scale : c₀ ≤ iScale Q)
    (primaryHeight : |D.height| < iRadius Q) (amplitude : interpolationAmplitude D c₀ < iRadius Q)
    (auxiliaryHeight : |g| ≤ |D.height|) (targetConstant : 0 ≤ K) (initialConstant : 0 ≤ L)
    (initialBound : bumpConst (Q.matchOrder + 1) * c₀ * ‖D.jet 0 - b‖ +
      basisConst Q.width (Q.matchOrder + 1) * iSize Q (iCoeff Q D c₀) 0 0 ≤ L)
    (target : ComplexSpace n)
    (targetBound : ∀ j, ‖target j - ∑ a ∈ Finset.range (Q.matchOrder + 1),
      (Complex.I * (g : ℂ)) ^ a / (a.factorial : ℂ) * (D.jet a j : ℂ)‖ ≤ K * |D.height| ^ Q.errorOrder) :
    ‖target - (iInterpolant Q D hc₀ scale primaryHeight amplitude).test.value
        ((D.anchor : ℂ) + Complex.I * g)‖ ≤
      (K + L + 2 * ((1 + taylorConst Q) * (1 + Q.targetError))) * |D.height| ^ Q.errorOrder := by
  let J := iInterpolant Q D hc₀ scale primaryHeight amplitude
  let z : ℂ := (D.anchor : ℂ) + Complex.I * g
  let c := iScale Q
  let p := |D.height| ^ Q.errorOrder
  let B := bumpConst (Q.matchOrder + 1) * c₀ * ‖D.jet 0 - b‖ +
    basisConst Q.width (Q.matchOrder + 1) * iSize Q (iCoeff Q D c₀) 0 0
  let series : ComplexSpace n := fun j => ∑ a ∈ Finset.range (Q.matchOrder + 1),
    (Complex.I * (g : ℂ)) ^ a / (a.factorial : ℂ) * (D.jet a j : ℂ)
  let initial : ComplexSpace n := fun j => interpolationInitial D c c₀ (iCoeff Q D c₀) z j
  let correction : ComplexSpace n := fun j =>
    (J.evenCorrection j : ℂ) * interpolationBasis c c₀ D.anchor (interpolationEven Q.lowerOrder) z +
      (J.oddCorrection j : ℂ) * interpolationBasis c c₀ D.anchor (interpolationOdd Q.lowerOrder) z
  have pNonnegative : 0 ≤ p := by dsimp only [p]; positivity
  have Bnonnegative : 0 ≤ B := by
    have := bumpConst_nonneg (Q.matchOrder + 1)
    have := basisConst_nonneg Q.width_positive (Q.matchOrder + 1)
    have := iSize_nonneg Q (iCoeff Q D c₀) (0 : Space n) 0
    dsimp only [B]
    positivity
  have auxWidth := auxiliaryHeight.trans_lt (height_lt_width hc₀ scale primaryHeight amplitude)
  have unit : |D.height| ≤ 1 := (height_le hc₀ scale primaryHeight amplitude).trans (by norm_num)
  have remainderPower : |g| ^ (Q.matchOrder + 1) ≤ p :=
    (pow_le_pow_left₀ (abs_nonneg _) auxiliaryHeight _).trans
      (pow_le_pow_of_le_one (abs_nonneg _) unit Q.matched_remainder)
  have factorial : (1 : ℝ) ≤ Q.matchOrder.factorial := by exact_mod_cast Nat.factorial_pos _
  have initialError : ‖initial - series‖ ≤ L * p := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg initialConstant pNonnegative)).mpr fun j => ?_
    have seriesEq : realTaylor Q.matchOrder (fun t => interpolationInitial D c c₀ (iCoeff Q D c₀) t j)
        D.anchor g = series j := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have jet : realJet a (fun t => interpolationInitial D c c₀ (iCoeff Q D c₀) t j)
          D.anchor = (D.jet a j : ℂ) := J.initial_match a (Nat.le_of_lt_succ (Finset.mem_range.mp ha)) j
      rw [jet]
    have taylor := interpolationInitial_taylor_at_height D hc₀ scale auxWidth (iCoeff Q D c₀) j
    rw [seriesEq] at taylor
    calc
      ‖(initial - series) j‖ ≤ B * |g| ^ (Q.matchOrder + 1) / Q.matchOrder.factorial := taylor
      _ ≤ B * |g| ^ (Q.matchOrder + 1) :=
        div_le_self (mul_nonneg Bnonnegative (pow_nonneg (abs_nonneg _) _)) factorial
      _ ≤ L * p := mul_le_mul initialBound remainderPower (pow_nonneg (abs_nonneg _) _) initialConstant
  have correctionError : ‖correction‖ ≤ 2 * ((1 + taylorConst Q) * (1 + Q.targetError)) * p := by
    have corr : ‖correction‖ ≤ 2 * ‖iDefect Q D c₀‖ :=
      initialCorrection_norm_le_defect_at_smaller_height D.anchor hc₀.le scale (iScale_pos Q)
        D.height_ne auxiliaryHeight (scale_height hc₀ scale primaryHeight amplitude)
        Q.lowerOrder (iDefect Q D c₀)
    exact corr.trans ((mul_le_mul_of_nonneg_left (norm_iDefect_le hc₀ scale primaryHeight amplitude)
      (by norm_num)).trans_eq (by ring))
  have targetError : ‖target - series‖ ≤ K * p :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg targetConstant pNonnegative)).mpr targetBound
  have formula : target - J.test.value z = (target - series) - (initial - series) - correction := by
    funext j
    simp only [Pi.sub_apply, initial, correction, c]
    rw [J.formula]
    change target j - (interpolationInitial D (iScale Q) c₀ (iCoeff Q D c₀) z j + _ + _) = _
    ring
  change ‖target - J.test.value z‖ ≤ _
  rw [formula]
  calc
    _ ≤ ‖target - series‖ + ‖initial - series‖ + ‖correction‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := (add_le_add (add_le_add targetError initialError) correctionError).trans_eq (by ring)

#print axioms initialInterpolant_residual_at_smaller_height

end Hilbert16.FramePolynomial.ChartRoomAssembly
