import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AuxiliaryInterpolation
/-! # Auxiliary coefficients for a smaller comparable height -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.ImplicitRoots

/-- A smaller auxiliary height comparable to the primary height permits
exact matching with an eighth-power squared tangent gap. Dividing by the
gap and the parity basis costs at most `r + 10` powers of the primary
height. Source `04-calculus.tex:695–745,775–784`. -/
theorem initialNearHeight_auxiliaryInterpolation_exists
    {n : ℕ} (u c₀ : ℝ) {c h g η K q : ℝ} (r E : ℕ)
    (scalePositive : 0 < c) (scaleSmall : c ≤ 1) (gapPositive : 0 < η) (qPositive : 0 < q)
    (nonzero : h ≠ 0) (short : |h| ≤ 1) (pole : |c * h| < Real.pi / 2)
    (comparable : q * |h| ≤ |g|) (smaller : |g| ≤ |h|) (order : r + 10 < E)
    (gap : η * |h| ^ 8 ≤ |Real.tan (c * h) ^ 2 - Real.tan (c * g) ^ 2|)
    (Δ : ComplexSpace n) (defect : ‖Δ‖ ≤ K * |h| ^ E) :
    ∃ even odd : Space n,
      (∀ j, (even j : ℂ) * auxiliaryInterpolationBasis c c₀ u h (interpolationEven r)
          ((u : ℂ) + Complex.I * h) +
        (odd j : ℂ) * auxiliaryInterpolationBasis c c₀ u h (interpolationOdd r)
          ((u : ℂ) + Complex.I * h) = 0) ∧
      (∀ j, (even j : ℂ) * auxiliaryInterpolationBasis c c₀ u h (interpolationEven r)
          ((u : ℂ) + Complex.I * g) +
        (odd j : ℂ) * auxiliaryInterpolationBasis c c₀ u h (interpolationOdd r)
          ((u : ℂ) + Complex.I * g) = Δ j) ∧
      ‖even‖ + ‖odd‖ ≤ 2 * (K / q ^ E) / (η * c ^ (r + 2)) * |h| ^ (E - r - 10) := by
  have hPos := abs_pos.mpr nonzero
  have gPos : 0 < |g| := (mul_pos qPositive hPos).trans_le comparable
  have Knonnegative : 0 ≤ K :=
    nonneg_of_mul_nonneg_left ((norm_nonneg Δ).trans defect) (pow_pos hPos _)
  have auxPole : |c * g| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos scalePositive] at pole ⊢
    exact (mul_le_mul_of_nonneg_left smaller scalePositive.le).trans_lt pole
  have auxDefect : ‖Δ‖ ≤ (K / q ^ E) * |g| ^ E := by
    refine defect.trans ?_
    calc
      _ = (K / q ^ E) * (q * |h|) ^ E := by
        rw [mul_pow]
        field_simp [qPositive.ne']
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg qPositive.le hPos.le) comparable _) (by positivity)
  let η' := η * |g| ^ 5
  have η'Positive : 0 < η' := mul_pos gapPositive (pow_pos gPos _)
  have auxGap : η' * |g| ^ 3 ≤ |Real.tan (c * h) ^ 2 - Real.tan (c * g) ^ 2| := by
    calc
      _ = η * |g| ^ 8 := by dsimp only [η']; rw [mul_assoc, ← pow_add]
      _ ≤ η * |h| ^ 8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ gPos.le smaller _) gapPositive.le
      _ ≤ _ := gap
  obtain ⟨even, odd, primary, auxiliary, size⟩ := auxiliaryInterpolation_exists u c₀ h
    (g := g) (η := η') (K := K / q ^ E) r E scalePositive scaleSmall η'Positive
    (abs_pos.mp gPos) (smaller.trans short) auxPole (by omega) auxGap Δ auxDefect
  refine ⟨even, odd, primary, auxiliary, size.trans ?_⟩
  calc
    _ = 2 * (K / q ^ E) / (η * c ^ (r + 2)) * |g| ^ (E - r - 10) := by
      have exponent : E - r - 5 = (E - r - 10) + 5 := by omega
      rw [exponent, pow_add]
      dsimp only [η']
      field_simp [gapPositive.ne', scalePositive.ne', gPos.ne', qPositive.ne']
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ gPos.le smaller _) (by positivity)

#print axioms initialNearHeight_auxiliaryInterpolation_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
