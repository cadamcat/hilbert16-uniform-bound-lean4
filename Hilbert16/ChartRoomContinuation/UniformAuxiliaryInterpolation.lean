import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AuxiliaryInterpolation
import Hilbert16.ChartRoomContinuation.AuxiliaryInterpolationAssembly
import Hilbert16.ChartRoomContinuation.AuxiliaryInterpolationResidual
import Hilbert16.ImplicitRoots.InterpolationCoefficients
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationScheme
/-! # Uniform interpolation at a primary and an auxiliary height -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped BigOperators

/-- Common constants control the two-target interpolant on a vertical
window containing the primary and auxiliary heights. The auxiliary
correction retains the lower jets and gives a residual of order E minus
three in the window radius.
Source: `04-calculus.tex:695–712,714–745,751–784,795–812`. -/
theorem uniformAuxiliaryInterpolation_on_vertical_window_exists {n : ℕ} {b : Space n}
    (Q : OrdinaryInterpolationRequest n b) {K η : ℝ}
    (targetNonnegative : 0 ≤ K) (targetSlack : K < Q.targetError) (gapPositive : 0 < η)
    (order : Q.lowerOrder + 6 < Q.errorOrder) (matched : Q.lowerOrder + 4 ≤ Q.matchOrder) :
    ∃ δ A L : ℝ, 0 < δ ∧ 0 < A ∧ 0 ≤ L ∧ ∀ (D : OrdinaryInterpolationDatum Q) (c₀ g : ℝ),
      0 < c₀ → c₀ ≤ iScale Q → interpolationAmplitude D c₀ < δ →
      |D.height| ≤ |g| → |g| < δ →
      η * |g| ^ 3 ≤ |Real.tan (iScale Q * D.height) ^ 2 - Real.tan (iScale Q * g) ^ 2| →
      ‖D.target - (fun j => ∑ a ∈ Finset.range (Q.matchOrder + 1),
        (Complex.I * (D.height : ℂ)) ^ a / (a.factorial : ℂ) * (D.jet a j : ℂ))‖ ≤
          K * |D.height| ^ Q.errorOrder →
      ∀ target : ComplexSpace n,
        (∀ j, ‖target j - ∑ a ∈ Finset.range (Q.matchOrder + 1),
          (Complex.I * (g : ℂ)) ^ a / (a.factorial : ℂ) * (D.jet a j : ℂ)‖ ≤
            K * |g| ^ (Q.errorOrder - 1)) →
        ∃ (D' : OrdinaryInterpolationDatum Q) (J' : LowerJetInterpolant Q D' (iScale Q) c₀ (iConst Q)),
          D'.anchor = D.anchor ∧ D'.height = D.height ∧ D'.target = D.target ∧
          (∀ a, a ≤ Q.lowerOrder → D'.jet a = D.jet a) ∧
          J'.test.value ((D.anchor : ℂ) + Complex.I * g) = target ∧
          interpolationAmplitude D' c₀ ≤ A * (interpolationAmplitude D c₀ + |g|) ∧
          PreservesInterpolationAffineEquations D target J'.test.value ∧
          ∀ (v ρ : ℝ), |g| ≤ ρ → |v| ≤ ρ → ρ ≤ 1 → ρ < Q.width →
            ∀ compared : ComplexSpace n,
              (∀ j, ‖compared j - ∑ a ∈ Finset.range (Q.matchOrder + 1),
                (Complex.I * (v : ℂ)) ^ a / (a.factorial : ℂ) * (D.jet a j : ℂ)‖ ≤
                  K * ρ ^ (Q.errorOrder - 1)) →
              ‖compared - J'.test.value ((D.anchor : ℂ) + Complex.I * v)‖ ≤
                L * ρ ^ (Q.errorOrder - 3) := by
  let c := iScale Q
  let p := Q.errorOrder - 1 - Q.lowerOrder - 5
  let L₀ := taylorConst Q
  let M := K + L₀ + iConst Q * (1 + Q.targetError) * 2 ^ (Q.lowerOrder + 3)
  let W := 2 * M / (η * c ^ (Q.lowerOrder + 2))
  let admitted (D : OrdinaryInterpolationDatum Q) (g : ℝ) (target : ComplexSpace n) : Prop :=
    |D.height| ≤ |g| ∧
      η * |g| ^ 3 ≤ |Real.tan (c * D.height) ^ 2 - Real.tan (c * g) ^ 2| ∧
      ∀ j, ‖target j - ∑ a ∈ Finset.range (Q.matchOrder + 1),
        (Complex.I * (g : ℂ)) ^ a / (a.factorial : ℂ) * (D.jet a j : ℂ)‖ ≤ K * |g| ^ (Q.errorOrder - 1)
  have ln : 0 ≤ L₀ := taylorConst_nonneg Q
  have mn : 0 ≤ M := by
    have := (iConst_pos Q).le
    have := Q.targetError_nonnegative
    dsimp only [M, L₀]
    positivity
  have cpos : 0 < c := iScale_pos Q
  have wn : 0 ≤ W := by dsimp only [W]; positivity
  have pPositive : 1 ≤ p := by dsimp only [p]; omega
  have windowEq : p + (Q.lowerOrder + 3) = Q.errorOrder - 3 := by dsimp only [p]; omega
  have windowOrder : p + (Q.lowerOrder + 3) ≤ Q.errorOrder - 1 := by rw [windowEq]; omega
  have solve : ∀ (D : OrdinaryInterpolationDatum Q) (c₀ g : ℝ)
      (hc₀ : 0 < c₀) (scale : c₀ ≤ iScale Q)
      (height : |D.height| < iRadius Q) (amplitude : interpolationAmplitude D c₀ < iRadius Q),
      |g| < iRadius Q → ∀ target : ComplexSpace n, admitted D g target →
        let J := iInterpolant Q D hc₀ scale height amplitude
        let z := (D.anchor : ℂ) + Complex.I * g
        ∃ ev od : Space n,
          (∀ j, (ev j : ℂ) * auxiliaryInterpolationBasis c c₀ D.anchor D.height
              (interpolationEven Q.lowerOrder) (interpolationPoint D) +
            (od j : ℂ) * auxiliaryInterpolationBasis c c₀ D.anchor D.height
              (interpolationOdd Q.lowerOrder) (interpolationPoint D) = 0) ∧
          (∀ j, (ev j : ℂ) * auxiliaryInterpolationBasis c c₀ D.anchor D.height
              (interpolationEven Q.lowerOrder) z +
            (od j : ℂ) * auxiliaryInterpolationBasis c c₀ D.anchor D.height
              (interpolationOdd Q.lowerOrder) z = target j - J.test.value z j) ∧
          ‖ev‖ + ‖od‖ ≤ W * (max |D.height| |g|) ^ p := by
    intro D c₀ g hc₀ scale primaryHeight amplitude gRadius target allowed
    obtain ⟨ordered, gap, targetBound⟩ := allowed
    have xBound := iX_le hc₀ scale primaryHeight amplitude
    have offset : c₀ * ‖D.jet 0 - b‖ ≤ iX Q D c₀ :=
      le_add_of_nonneg_right (positiveJetSize_nonneg _ _)
    have mass : iSize Q (iCoeff Q D c₀) 0 0 ≤ coeffSum Q * iX Q D c₀ := by
      simpa only [iSize, norm_zero, add_zero] using sum_iCoeff_le hc₀ scale primaryHeight amplitude
    have initialBound : bumpConst (Q.matchOrder + 1) * c₀ * ‖D.jet 0 - b‖ +
        basisConst Q.width (Q.matchOrder + 1) * iSize Q (iCoeff Q D c₀) 0 0 ≤ L₀ := by
      calc
        _ ≤ bumpConst (Q.matchOrder + 1) * iX Q D c₀ +
            basisConst Q.width (Q.matchOrder + 1) * (coeffSum Q * iX Q D c₀) :=
          add_le_add (by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left offset (bumpConst_nonneg _))
            (mul_le_mul_of_nonneg_left mass (basisConst_nonneg Q.width_positive _))
        _ = L₀ * iX Q D c₀ := by dsimp only [L₀, taylorConst]; ring
        _ ≤ _ := mul_le_of_le_one_right ln (by linarith only [xBound])
    let J := iInterpolant Q D hc₀ scale primaryHeight amplitude
    let z := (D.anchor : ℂ) + Complex.I * g
    have gWidth : |g| < Q.width := by
      linarith [gRadius.trans_le (iRadius_le_width Q), Q.width_positive]
    have gShort : |g| ≤ 1 := gRadius.le.trans ((iRadius_le_half Q).trans (by norm_num))
    have gNonzero := abs_pos.mp ((abs_pos.mpr D.height_ne).trans_le ordered)
    have gPole : |c * g| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos cpos]
      have h := mul_le_mul_of_nonneg_left gWidth.le cpos.le
      have scaleWidth := iScale_mul_width' Q
      dsimp only [c] at h ⊢
      linarith [Real.pi_pos]
    have residual : ‖target - J.test.value z‖ ≤ M * |g| ^ (Q.errorOrder - 1) :=
      lowerJetInterpolant_residual_at_auxiliary_height D hc₀ scale (iConst_pos Q).le targetNonnegative
        gWidth gShort ordered J target initialBound targetBound
    have coefficients := auxiliaryInterpolation_exists D.anchor c₀ D.height
      (c := c) (g := g) (η := η) (K := M) Q.lowerOrder (Q.errorOrder - 1) cpos
      (iScale_le_one Q) gapPositive gNonzero gShort gPole (by omega) gap _ residual
    simpa only [max_eq_right ordered, interpolationPoint, Pi.sub_apply] using coefficients
  obtain ⟨δ, A, L, δPositive, aPositive, lNonnegative, build⟩ :=
    uniformAuxiliaryInterpolation_of_coefficients Q targetNonnegative targetSlack wn
      pPositive windowOrder matched admitted solve
  refine ⟨δ, A, L, δPositive, aPositive, lNonnegative, ?_⟩
  intro D c₀ g hc₀ scale small ordered short gap primaryBound target targetBound
  obtain ⟨D', J', anchor, height, primary, jets, auxiliary, amplitude, rows, window⟩ :=
    build D c₀ g hc₀ scale small (by rwa [max_eq_right ordered]) primaryBound target
      ⟨ordered, gap, targetBound⟩
  have gPositive := (abs_pos.mpr D.height_ne).trans_le ordered
  have separated := sub_ne_zero.mp (abs_pos.mp ((mul_pos gapPositive (pow_pos gPositive _)).trans_le gap))
  refine ⟨D', J', anchor, height, primary, jets, auxiliary, ?_, rows (abs_pos.mp gPositive) separated, ?_⟩
  · simpa only [max_eq_right ordered] using amplitude
  · simpa only [max_eq_right ordered, windowEq] using window

/-- Choose smallness constants before the interpolation data and the two
heights. With a cubic squared-tangent gap, the actual bounded interpolant
attains both targets and retains the prescribed lower jets.
Source: `04-calculus.tex:695–712,714–745,751–784,795–812`. -/
theorem uniformAuxiliaryInterpolation_exists {n : ℕ} {b : Space n}
    (Q : OrdinaryInterpolationRequest n b) {K η : ℝ}
    (targetNonnegative : 0 ≤ K) (targetSlack : K < Q.targetError) (gapPositive : 0 < η)
    (order : Q.lowerOrder + 6 < Q.errorOrder) (matched : Q.lowerOrder + 4 ≤ Q.matchOrder) :
    ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧ ∀ (D : OrdinaryInterpolationDatum Q) (c₀ g : ℝ),
      0 < c₀ → c₀ ≤ iScale Q → interpolationAmplitude D c₀ < δ →
      |D.height| ≤ |g| → |g| < δ →
      η * |g| ^ 3 ≤ |Real.tan (iScale Q * D.height) ^ 2 - Real.tan (iScale Q * g) ^ 2| →
      ‖D.target - (fun j => ∑ a ∈ Finset.range (Q.matchOrder + 1),
        (Complex.I * (D.height : ℂ)) ^ a / (a.factorial : ℂ) * (D.jet a j : ℂ))‖ ≤
          K * |D.height| ^ Q.errorOrder →
      ∀ target : ComplexSpace n,
        (∀ j, ‖target j - ∑ a ∈ Finset.range (Q.matchOrder + 1),
          (Complex.I * (g : ℂ)) ^ a / (a.factorial : ℂ) * (D.jet a j : ℂ)‖ ≤
            K * |g| ^ (Q.errorOrder - 1)) →
        ∃ (D' : OrdinaryInterpolationDatum Q) (J' : LowerJetInterpolant Q D' (iScale Q) c₀ (iConst Q)),
          D'.anchor = D.anchor ∧ D'.height = D.height ∧ D'.target = D.target ∧
          (∀ a, a ≤ Q.lowerOrder → D'.jet a = D.jet a) ∧
          J'.test.value ((D.anchor : ℂ) + Complex.I * g) = target ∧
          interpolationAmplitude D' c₀ ≤ A * (interpolationAmplitude D c₀ + |g|) := by
  obtain ⟨δ, A, L, δPositive, APositive, _, selected⟩ :=
    uniformAuxiliaryInterpolation_on_vertical_window_exists Q targetNonnegative targetSlack gapPositive order matched
  refine ⟨δ, A, δPositive, APositive, ?_⟩
  intro D c₀ g hc₀ scale small ordered short gap targetBound target auxiliaryBound
  obtain ⟨D', J', anchor, height, primary, jets, auxiliary, amplitude, _⟩ :=
    selected D c₀ g hc₀ scale small ordered short gap targetBound target auxiliaryBound
  exact ⟨D', J', anchor, height, primary, jets, auxiliary, amplitude⟩

#print axioms uniformAuxiliaryInterpolation_on_vertical_window_exists
#print axioms uniformAuxiliaryInterpolation_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
