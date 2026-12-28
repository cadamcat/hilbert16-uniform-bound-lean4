import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagPaths.CxDerived
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.Uniform
import Hilbert16.FlagPaths.VertCalc
/-! # Common angular errors from vertical Taylor bounds -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Filter Hilbert16.Blueprint Hilbert16.FlagPaths

/-- On a segment of bounded angular width, a polylogarithmic jet bound
gives one vanishing error for the real part, the relative imaginary
Taylor remainder, and the relative vertical rate. Source: `02-flags.tex:366–407`. -/
theorem initialVerticalTaylor_exists {B W : ℝ} (rateCap : 0 ≤ B) (wide : 0 ≤ W) (p N : ℕ)
    (order : 2 ≤ N) :
    ∃ ω : VanishingModulus, ∀ {g : ℝ → ℂ} {ρ f Λ u w : ℝ},
      w ∈ Ioo (-ρ) ρ → VSm g (Ioo (-ρ) ρ) → VJ N (B * f * plog p f) g (Ioo (-ρ) ρ) →
      g 0 = (f : ℂ) → deriv g 0 = Complex.I * (Λ : ℂ) → 1 ≤ f → Real.exp u ≤ f →
      f / 2 ≤ Λ → |w| * Λ ≤ W →
      |(g w).re - f| ≤ ω.value u ∧ |(g w).im - w * Λ| ≤ ω.value u * |w| * Λ ∧
        ‖deriv g w - Complex.I * (Λ : ℂ)‖ ≤ ω.value u * Λ := by
  obtain ⟨D, DOne, exponential⟩ := exists_poly_exp_half p
  let ω := expModulus (4 * B * D * (W ^ 2 + W)) (by positivity) id tendsto_id
  refine ⟨ω, ?_⟩
  intro g ρ f Λ u w inside smooth jets gZero gRate one floor rate width
  obtain ⟨real, imaginary, derivative⟩ := taylor_consequences order smooth jets gZero gRate inside
  obtain ⟨realBound, derivativeBound, _⟩ :=
    arith_node rateCap one rate wide width (plog_nonneg one p) (plog_le_mul_exp exponential one floor)
  let e := Real.exp (-(u / 2))
  have ΛPositive : 0 < Λ := by linarith only [one, rate]
  have major₁ : 4 * B * D * e * W ^ 2 ≤ ω.value u := by
    change 4 * B * D * e * W ^ 2 ≤ 4 * B * D * (W ^ 2 + W) * e
    nlinarith only [mul_nonneg (show 0 ≤ 4 * B * D * e by positivity) wide]
  have major₂ : 4 * B * D * e * W ≤ ω.value u := by
    change 4 * B * D * e * W ≤ 4 * B * D * (W ^ 2 + W) * e
    nlinarith only [mul_nonneg (show 0 ≤ 4 * B * D * e by positivity) (sq_nonneg W)]
  have scale : 4 * B * D * e * W * Λ ≤ ω.value u * Λ :=
    mul_le_mul_of_nonneg_right major₂ ΛPositive.le
  refine ⟨real.trans (realBound.trans major₁), ?_, derivative.trans (derivativeBound.trans scale)⟩
  calc
    _ ≤ B * f * plog p f * w ^ 2 := imaginary
    _ = (B * f * plog p f * |w|) * |w| := by rw [← sq_abs]; ring
    _ ≤ (ω.value u * Λ) * |w| :=
      mul_le_mul_of_nonneg_right (derivativeBound.trans scale) (abs_nonneg _)
    _ = ω.value u * |w| * Λ := by ring

/-- The gap's own second-jet bound and half-gap growth yield the relative
imaginary Taylor error even if the gap is much smaller than its left
logarithm. Source: `02-flags.tex:366–387,409–424`. -/
theorem initialVerticalGapTaylor_exists {B W : ℝ} (rateCap : 0 ≤ B) (wide : 0 ≤ W) (p N : ℕ)
    (order : 2 ≤ N) :
    ∃ ω : VanishingModulus, ∀ {g : ℝ → ℂ} {ρ f δ Λ Δ u w : ℝ},
      w ∈ Ioo (-ρ) ρ → VSm g (Ioo (-ρ) ρ) → VJ N (B * δ * plog p δ) g (Ioo (-ρ) ρ) →
      g 0 = (δ : ℂ) → deriv g 0 = Complex.I * (Δ : ℂ) → 1 ≤ δ → δ ≤ f →
      Real.exp u ≤ f → f / 2 ≤ Λ → δ / 2 ≤ Δ → |w| * Λ ≤ W →
      |(g w).im - w * Δ| ≤ ω.value u * |w| * Δ := by
  obtain ⟨D, DOne, exponential⟩ := exists_poly_exp_half p
  let ω := expModulus (4 * B * W * D) (by positivity) id tendsto_id
  refine ⟨ω, ?_⟩
  intro g ρ f δ Λ Δ u w inside smooth jets zero speed one gap floor rate gapRate width
  have fOne := one.trans gap
  have poly := (plog_mono one gap p).trans (plog_le_mul_exp exponential fOne floor)
  have bound := arith_gap rateCap one rate (zero_le_one.trans fOne) width gapRate
    (plog_nonneg one p) poly (by positivity)
  exact (taylor_consequences order smooth jets zero speed inside).2.1.trans bound

#print axioms initialVerticalTaylor_exists
#print axioms initialVerticalGapTaylor_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
