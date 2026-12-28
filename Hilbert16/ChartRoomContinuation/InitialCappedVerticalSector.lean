import Hilbert16.ChartRoomContinuation.InitialCappedSectorRate
import Hilbert16.FlagPaths.CxCapAux
import Hilbert16.FlagPaths.CxCapped
import Hilbert16.FlagPaths.CxFree
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealFree
/-! # Scale and sector of the entire cap on a vertical slice -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.FlagPaths

/-- Where the complex cap derivative needs a sector condition, the real
input-to-cap ratio is at least one quarter. The real gap rate therefore
makes the child's phase small enough on the slice.
Source: `02-flags.tex:305–322,366–407,426–447,470–492`. -/
theorem initialCap_vertical_sector_exists {J W : ℝ} (cap : 0 ≤ J) (p : ℕ) :
    ∃ floor : ℝ, ∀ {U : Set ℝ} {x₀ a τ : ℝ} {f : ℝ → ℝ} {G : ℝ → ℂ}
      {u left Λ : ℝ}, 0 < x₀ → 0 < τ → Smooth f →
      let gap := capFun x₀ a τ f u
      let childRate := deriv f u
      1 ≤ gap → gap ≤ left → floor ≤ left → 0 ≤ childRate → left / 2 ≤ Λ →
      JetsAt 2 J p (capFun x₀ a τ f) u →
      (∀ w ∈ U, |w| * Λ ≤ W ∧ |w| ≤ 1 / 4 ∧ |(G w).re - f u| ≤ 1 / 4 ∧
        |(G w).im - w * childRate| ≤ 1 / 4) →
      let X := vexp x₀ (u - a)
      let Y := fun w => (τ : ℂ) * Complex.exp (G w)
      ∀ w ∈ U, min ‖X w‖ ‖Y w‖ ≤ 4 * gap ∧
        (‖Y w‖ ≤ 2 * ‖X w‖ → ‖X w / Y w‖ / 2 ≤ (X w / Y w).re) := by
  obtain ⟨floor, small⟩ := initialCap_child_angle_of_gap_rate_exists (W := W) cap p
  refine ⟨floor, ?_⟩
  intro U x₀ a τ f G u left Λ hx hτ smooth gap childRate gapOne gapBelow late rate leftRate jets close X Y w hw
  let x := expGap x₀ a u
  let y := τ * Real.exp (f u)
  have xPositive : 0 < x := expGap_pos hx a u
  have yPositive : 0 < y := capValue_pos hτ u
  have minBound : min x y ≤ 2 * gap := by
    have lower : min x y / 2 ≤ gap := capFun_lower (a := a) (f := f) hx hτ u
    linarith only [lower]
  have xNorm : ‖X w‖ = x := by
    change ‖vexp x₀ (u - a) w‖ = _
    simp only [norm_vexp, abs_of_pos hx, x, expGap]
  have yNorm : ‖Y w‖ = τ * Real.exp (G w).re := by
    change ‖(τ : ℂ) * Complex.exp (G w)‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ, Complex.norm_exp]
  obtain ⟨wide, height, real, imaginary⟩ := close w hw
  have yBounds : y / 2 ≤ ‖Y w‖ ∧ ‖Y w‖ ≤ 2 * y := by
    have real' := abs_le.mp real
    have eSmall := exp_half_le_two
    have inverse : 1 / 2 ≤ Real.exp (-(1 / 2)) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      linarith only [eSmall]
    have lower := Real.exp_le_exp.mpr (show f u - 1 / 2 ≤ (G w).re by linarith only [real'.1])
    have upper := Real.exp_le_exp.mpr (show (G w).re ≤ f u + 1 / 2 by linarith only [real'.2])
    rw [sub_eq_add_neg, Real.exp_add] at lower
    rw [Real.exp_add] at upper
    rw [yNorm]
    have h₁ := mul_le_mul_of_nonneg_left lower hτ.le
    have h₂ := mul_le_mul_of_nonneg_left upper hτ.le
    have h₃ := mul_le_mul_of_nonneg_left inverse yPositive.le
    have h₄ := mul_le_mul_of_nonneg_left eSmall yPositive.le
    change y / 2 ≤ τ * Real.exp (G w).re ∧ τ * Real.exp (G w).re ≤ 2 * y
    dsimp only [y] at h₁ h₂ h₃ h₄ ⊢
    constructor <;> linarith only [h₁, h₂, h₃, h₄]
  refine ⟨?_, ?_⟩
  · rw [xNorm]
    rcases le_total x y with left | right
    · rw [min_eq_left left] at minBound
      linarith only [min_le_left x ‖Y w‖, minBound, gapOne]
    · rw [min_eq_right right] at minBound
      linarith only [min_le_right x ‖Y w‖, yBounds.2, minBound]
  · intro comparable
    have ratio : (1 / 4 : ℝ) ≤ x / y := by
      rw [le_div_iff₀ yPositive]
      rw [xNorm] at comparable
      linarith only [comparable, yBounds.1]
    have gapRate := (le_abs_self _).trans (jets 1 le_rfl (by norm_num))
    rw [iteratedDeriv_one] at gapRate
    have angle := small hx hτ smooth late gapOne gapBelow leftRate wide rate ratio gapRate
    have imSmall : |(G w).im| ≤ 1 / 2 := by
      calc
        _ ≤ |(G w).im - w * childRate| + |w * childRate| := by
          have h := abs_add_le ((G w).im - w * childRate) (w * childRate)
          rwa [sub_add_cancel] at h
        _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg rate]
          linarith only [imaginary, angle]
    have phase : |w - (G w).im| ≤ 1 := by linarith only [abs_sub w ((G w).im), height, imSmall]
    have ratioEq : X w / Y w = ((x₀ / τ : ℝ) : ℂ) *
        Complex.exp ((((u - a : ℝ) : ℂ) + Complex.I * w) - G w) := by
      change vexp x₀ (u - a) w / ((τ : ℂ) * Complex.exp (G w)) = _
      rw [vexp, Complex.exp_sub]
      push_cast
      have cNonzero : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
      field_simp [cNonzero, Complex.exp_ne_zero]
    rw [ratioEq]
    apply re_ge_of_im _ (div_pos hx hτ)
    simpa only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add] using phase

#print axioms initialCap_vertical_sector_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
