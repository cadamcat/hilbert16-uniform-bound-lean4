import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationTarget
import Hilbert16.ImplicitRoots.InterpolationTerms
/-! # Finite interpolation terms at an auxiliary height -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.ImplicitRoots

/-- This linear combination of two bump terms vanishes at the primary height. -/
def auxiliaryInterpolationBasis (c c₀ u h : ℝ) (d : ℕ) (z : ℂ) : ℂ :=
  interpolationBasis c c₀ u (d + 2) z +
    (Real.tan (c * h) ^ 2 : ℝ) * interpolationBasis c c₀ u d z

private theorem auxiliaryInterpolationBasis_at_height (c c₀ u h v : ℝ) (d : ℕ) :
    auxiliaryInterpolationBasis c c₀ u h d ((u : ℂ) + Complex.I * v) =
      basisC c c₀ d (Complex.I * v) *
        (↑(Real.tan (c * h) ^ 2 - Real.tan (c * v) ^ 2 : ℝ) : ℂ) := by
  have shift : (u : ℂ) + Complex.I * v - u = Complex.I * v := by ring
  rw [auxiliaryInterpolationBasis, interpolationBasis_eq, interpolationBasis_eq, shift]
  simp only [basisC, pow_add, tanh_I_mul, mul_pow, Complex.I_sq]
  push_cast
  ring

/-- A pair of real coefficient vectors pays the residual at a second height
while preserving the primary value. A cubic gap between the squared tangents
costs three additional powers in the coefficient bound. The degrees used are
the first even and odd degrees above `r` and those degrees increased by two.
Source: `04-calculus.tex:695–712,714–744`. -/
theorem auxiliaryInterpolation_exists {n : ℕ} (u c₀ h : ℝ) {c g η K : ℝ} (r E : ℕ)
    (scalePositive : 0 < c) (scaleSmall : c ≤ 1) (gapPositive : 0 < η)
    (heightNonzero : g ≠ 0) (heightSmall : |g| ≤ 1) (pole : |c * g| < Real.pi / 2)
    (order : r + 5 < E)
    (gap : η * |g| ^ 3 ≤ |Real.tan (c * h) ^ 2 - Real.tan (c * g) ^ 2|)
    (Δ : ComplexSpace n) (defect : ‖Δ‖ ≤ K * |g| ^ E) :
    ∃ even odd : Space n,
      (∀ j, (even j : ℂ) * auxiliaryInterpolationBasis c c₀ u h (interpolationEven r)
          ((u : ℂ) + Complex.I * h) +
        (odd j : ℂ) * auxiliaryInterpolationBasis c c₀ u h (interpolationOdd r)
          ((u : ℂ) + Complex.I * h) = 0) ∧
      (∀ j, (even j : ℂ) * auxiliaryInterpolationBasis c c₀ u h (interpolationEven r)
          ((u : ℂ) + Complex.I * g) +
        (odd j : ℂ) * auxiliaryInterpolationBasis c c₀ u h (interpolationOdd r)
          ((u : ℂ) + Complex.I * g) = Δ j) ∧
      ‖even‖ + ‖odd‖ ≤ 2 * K / (η * c ^ (r + 2)) * |g| ^ (E - r - 5) := by
  let σ := Real.tan (c * h) ^ 2 - Real.tan (c * g) ^ 2
  have heightPositive := abs_pos.mpr heightNonzero
  have gapLowerPositive : 0 < η * |g| ^ 3 := mul_pos gapPositive (pow_pos heightPositive _)
  have σabs : 0 < |σ| := gapLowerPositive.trans_le gap
  have σne : σ ≠ 0 := abs_pos.mp σabs
  let scaled : ComplexSpace n := σ⁻¹ • Δ
  have Knonnegative : 0 ≤ K :=
    nonneg_of_mul_nonneg_left ((norm_nonneg Δ).trans defect) (pow_pos heightPositive _)
  have scaledBound : ‖scaled‖ ≤ (K / η) * |g| ^ (E - 3) := by
    rw [show ‖scaled‖ = ‖Δ‖ / |σ| by
      simp only [scaled, norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_eq_div]]
    apply (div_le_iff₀ σabs).mpr
    calc
      ‖Δ‖ ≤ K * |g| ^ E := defect
      _ = (K / η * η) * (|g| ^ (E - 3) * |g| ^ 3) := by
        rw [div_mul_cancel₀ _ gapPositive.ne', ← pow_add, Nat.sub_add_cancel (by omega)]
      _ = (K / η) * |g| ^ (E - 3) * (η * |g| ^ 3) := by ring
      _ ≤ (K / η) * |g| ^ (E - 3) * |σ| :=
        mul_le_mul_of_nonneg_left gap (by positivity)
  refine ⟨evenCorr c c₀ g r scaled, oddCorr c c₀ g r scaled, ?_, ?_, ?_⟩
  · intro j
    simp only [auxiliaryInterpolationBasis_at_height, sub_self, Complex.ofReal_zero,
      mul_zero, add_zero]
  · intro j
    have scalePower (d : ℕ) : 0 < (c * |g|) ^ d :=
      pow_pos (mul_pos scalePositive heightPositive) d
    have evenNe := abs_pos.mp ((scalePower _).trans_le (abs_evenDen_ge (c₀ := c₀) scalePositive r pole))
    have oddNe := abs_pos.mp ((scalePower _).trans_le (abs_oddDen_ge (c₀ := c₀) scalePositive r pole))
    simp only [auxiliaryInterpolationBasis_at_height, basisC_even_I, basisC_odd_I, evenCorr, oddCorr]
    change (↑((scaled j).re / evenDen c c₀ g r) : ℂ) * (↑(evenDen c c₀ g r) * (σ : ℂ)) +
      (↑((scaled j).im / oddDen c c₀ g r) : ℂ) * (↑(oddDen c c₀ g r) * Complex.I * (σ : ℂ)) = Δ j
    have evenCancel : (↑((scaled j).re / evenDen c c₀ g r) : ℂ) * ↑(evenDen c c₀ g r) =
        ((scaled j).re : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ evenNe]
    have oddCancel : (↑((scaled j).im / oddDen c c₀ g r) : ℂ) * ↑(oddDen c c₀ g r) =
        ((scaled j).im : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ oddNe]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, evenCancel, oddCancel,
      ← add_mul, Complex.re_add_im]
    change ((σ⁻¹ : ℝ) • Δ j) * (σ : ℂ) = Δ j
    rw [Complex.real_smul, Complex.ofReal_inv, mul_right_comm, inv_mul_cancel₀ (by exact_mod_cast σne),
      one_mul]
  · convert norm_corr_le scalePositive scaleSmall r (E - 3) (by omega) heightNonzero
      heightSmall pole scaledBound using 1
    have exponent : E - 3 - r - 2 = E - r - 5 := by omega
    rw [exponent]
    ring

#print axioms auxiliaryInterpolation_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
