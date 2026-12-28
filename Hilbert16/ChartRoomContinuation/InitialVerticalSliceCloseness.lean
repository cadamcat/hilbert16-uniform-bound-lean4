import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialVerticalTaylor
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
/-! # Closeness to the real value and first rate on a short vertical slice -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.FlagPaths

/-- Beyond a fixed reference floor, the normalized Taylor errors are small
on every segment with a fixed angular width. It suffices to bound the
reference, independently of the real column.
Source: `02-flags.tex:366–407`. -/
theorem initialVerticalSlice_closeness_exists
    {K W ε : ℝ} (cap : 0 ≤ K) (width : 0 ≤ W) (accuracy : 0 < ε) (p N : ℕ)
    (order : 2 ≤ N) :
    ∃ floor : ℝ, ∀ {g : ℝ → ℂ} {ρ f Λ : ℝ},
      floor ≤ f → VSm g (Ioo (-ρ) ρ) → VJ N (K * f * plog p f) g (Ioo (-ρ) ρ) →
      g 0 = (f : ℂ) → deriv g 0 = Complex.I * (Λ : ℂ) → f / 2 ≤ Λ →
      ∀ w ∈ Ioo (-ρ) ρ, |w| * Λ ≤ W →
        |(g w).re - f| ≤ ε ∧ |(g w).im - w * Λ| ≤ ε ∧
          ‖deriv g w - Complex.I * (Λ : ℂ)‖ ≤ ε * Λ := by
  obtain ⟨ω, taylor⟩ := initialVerticalTaylor_exists cap width p N order
  let tolerance := ε / (1 + W)
  have positive : 0 < tolerance := div_pos accuracy (by positivity)
  have e := ω.tends_zero.comp Real.tendsto_log_atTop
  obtain ⟨L, small⟩ := eventually_atTop.mp (e.eventually (gt_mem_nhds positive))
  refine ⟨max 1 L, ?_⟩
  intro g ρ f Λ late smooth jets value speed rate w inside angular
  have one : 1 ≤ f := (le_max_left _ _).trans late
  have fPositive := zero_lt_one.trans_le one
  have ΛPositive : 0 < Λ := by linarith only [one, rate]
  have eSmall : ω.value (Real.log f) ≤ tolerance := (small f ((le_max_right _ _).trans late)).le
  have paid : tolerance * (1 + W) = ε := by dsimp [tolerance]; field_simp
  have eLe : ω.value (Real.log f) ≤ ε := by
    have product := mul_nonneg positive.le width
    linarith only [eSmall, paid, product]
  have eWidth : ω.value (Real.log f) * W ≤ ε := by
    have product := mul_le_mul_of_nonneg_right eSmall width
    linarith only [product, paid, positive.le]
  obtain ⟨real, imaginary, derivative⟩ :=
    taylor (u := Real.log f) inside smooth jets value speed one (Real.exp_log fPositive).le rate angular
  refine ⟨real.trans eLe, ?_, derivative.trans (mul_le_mul_of_nonneg_right eLe ΛPositive.le)⟩
  exact imaginary.trans (by
    calc
      _ = ω.value (Real.log f) * (|w| * Λ) := by ring
      _ ≤ ω.value (Real.log f) * W := mul_le_mul_of_nonneg_left angular (ω.nonnegative _)
      _ ≤ ε := eWidth)

#print axioms initialVerticalSlice_closeness_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
