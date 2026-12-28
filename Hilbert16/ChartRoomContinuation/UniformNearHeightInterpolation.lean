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
import Hilbert16.ChartRoomContinuation.InitialNearHeightAuxiliaryCoefficients
import Hilbert16.ChartRoomContinuation.InitialSmallerHeightResidual
import Hilbert16.ImplicitRoots.InterpolationCoefficients
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationScheme
/-! # Uniform exact interpolation at a smaller comparable height -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped BigOperators

/-- With an eighth-power squared tangent gap, an auxiliary side target
of comparable smaller height can be matched exactly with common constants
chosen before both heights. The bounded interpolant retains the prescribed
lower jets and has a vertical comparison of order `E - 7`.
Source `04-calculus.tex:695–745,751–784,795–812`. -/
theorem uniformNearHeightInterpolation_on_vertical_window_exists
    {n : ℕ} {b : Space n} (Q : OrdinaryInterpolationRequest n b) {K η q : ℝ}
    (targetNonnegative : 0 ≤ K) (targetSlack : K < Q.targetError)
    (gapPositive : 0 < η) (qPositive : 0 < q)
    (order : Q.lowerOrder + 10 < Q.errorOrder) (matched : Q.lowerOrder + 4 ≤ Q.matchOrder) :
    ∃ δ A L : ℝ, 0 < δ ∧ 0 < A ∧ 0 ≤ L ∧ ∀ (D : OrdinaryInterpolationDatum Q) (c₀ g : ℝ),
      0 < c₀ → c₀ ≤ iScale Q → interpolationAmplitude D c₀ < δ →
      q * |D.height| ≤ |g| → |g| ≤ |D.height| → |D.height| < δ →
      η * |D.height| ^ 8 ≤ |Real.tan (iScale Q * D.height) ^ 2 - Real.tan (iScale Q * g) ^ 2| →
      ‖D.target - (fun j => ∑ a ∈ Finset.range (Q.matchOrder + 1),
        (Complex.I * (D.height : ℂ)) ^ a / (a.factorial : ℂ) * (D.jet a j : ℂ))‖ ≤
          K * |D.height| ^ Q.errorOrder →
      ∀ target : ComplexSpace n,
        (∀ j, ‖target j - ∑ a ∈ Finset.range (Q.matchOrder + 1),
          (Complex.I * (g : ℂ)) ^ a / (a.factorial : ℂ) * (D.jet a j : ℂ)‖ ≤
            K * |D.height| ^ Q.errorOrder) →
        ∃ (D' : OrdinaryInterpolationDatum Q) (J' : LowerJetInterpolant Q D' (iScale Q) c₀ (iConst Q)),
          D'.anchor = D.anchor ∧ D'.height = D.height ∧ D'.target = D.target ∧
          (∀ a, a ≤ Q.lowerOrder → D'.jet a = D.jet a) ∧
          J'.test.value ((D.anchor : ℂ) + Complex.I * g) = target ∧
          interpolationAmplitude D' c₀ ≤ A * (interpolationAmplitude D c₀ + |D.height|) ∧
          PreservesInterpolationAffineEquations D target J'.test.value ∧
          ∀ (v ρ : ℝ), |D.height| ≤ ρ → |v| ≤ ρ → ρ ≤ 1 → ρ < Q.width →
            ∀ compared : ComplexSpace n,
              (∀ j, ‖compared j - ∑ a ∈ Finset.range (Q.matchOrder + 1),
                (Complex.I * (v : ℂ)) ^ a / (a.factorial : ℂ) * (D.jet a j : ℂ)‖ ≤
                  K * ρ ^ (Q.errorOrder - 1)) →
              ‖compared - J'.test.value ((D.anchor : ℂ) + Complex.I * v)‖ ≤
                L * ρ ^ (Q.errorOrder - 7) := by
  let c := iScale Q
  let E := Q.errorOrder
  let r := Q.lowerOrder
  let p := E - r - 10
  let L₀ := taylorConst Q
  let M := K + L₀ + 2 * ((1 + taylorConst Q) * (1 + Q.targetError))
  let W := 2 * (M / q ^ E) / (η * c ^ (r + 2))
  let admitted (D : OrdinaryInterpolationDatum Q) (g : ℝ) (target : ComplexSpace n) : Prop :=
    q * |D.height| ≤ |g| ∧ |g| ≤ |D.height| ∧
      η * |D.height| ^ 8 ≤ |Real.tan (c * D.height) ^ 2 - Real.tan (c * g) ^ 2| ∧
      ∀ j, ‖target j - ∑ a ∈ Finset.range (Q.matchOrder + 1),
        (Complex.I * (g : ℂ)) ^ a / (a.factorial : ℂ) * (D.jet a j : ℂ)‖ ≤ K * |D.height| ^ E
  have ln : 0 ≤ L₀ := taylorConst_nonneg Q
  have mn : 0 ≤ M := by
    have := Q.targetError_nonnegative
    dsimp only [M, L₀]
    positivity
  have cpos : 0 < c := iScale_pos Q
  have wn : 0 ≤ W := by dsimp only [W]; positivity
  have pPositive : 1 ≤ p := by dsimp only [p, E, r]; omega
  have windowEq : p + (Q.lowerOrder + 3) = Q.errorOrder - 7 := by dsimp only [p, E, r]; omega
  have windowOrder : p + (Q.lowerOrder + 3) ≤ Q.errorOrder - 1 := by rw [windowEq]; omega
  obtain ⟨δ, A, L, δPositive, aPositive, lNonnegative, build⟩ :=
    uniformAuxiliaryInterpolation_of_coefficients Q targetNonnegative targetSlack wn
      pPositive windowOrder matched admitted (by
      intro D c₀ g hc₀ scale primaryHeight amplitude _ target allowed
      obtain ⟨comparable, smaller, gap, targetBound⟩ := allowed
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
      have residual : ‖target - J.test.value z‖ ≤ M * |D.height| ^ E :=
        initialInterpolant_residual_at_smaller_height D hc₀ scale primaryHeight amplitude smaller
          targetNonnegative ln initialBound target targetBound
      have coefficients := initialNearHeight_auxiliaryInterpolation_exists D.anchor c₀
        (c := c) (q := q) r E cpos (iScale_le_one Q) gapPositive qPositive D.height_ne
        ((height_le hc₀ scale primaryHeight amplitude).trans (by norm_num))
        (scale_height hc₀ scale primaryHeight amplitude) comparable smaller order gap _ residual
      simpa only [max_eq_left smaller, interpolationPoint, Pi.sub_apply] using coefficients)
  refine ⟨δ, A, L, δPositive, aPositive, lNonnegative, ?_⟩
  intro D c₀ g hc₀ scale small comparable smaller short gap primaryBound target targetBound
  obtain ⟨D', J', anchor, height, primary, jets, auxiliary, amplitude, rows, window⟩ :=
    build D c₀ g hc₀ scale small (by rwa [max_eq_left smaller]) primaryBound target
      ⟨comparable, smaller, gap, targetBound⟩
  have hPositive := abs_pos.mpr D.height_ne
  have gPositive := (mul_pos qPositive hPositive).trans_le comparable
  have separated := sub_ne_zero.mp (abs_pos.mp ((mul_pos gapPositive (pow_pos hPositive _)).trans_le gap))
  refine ⟨D', J', anchor, height, primary, jets, auxiliary, ?_, rows (abs_pos.mp gPositive) separated, ?_⟩
  · simpa only [max_eq_left smaller] using amplitude
  · simpa only [max_eq_left smaller, windowEq] using window

#print axioms uniformNearHeightInterpolation_on_vertical_window_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
