import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BinWindowAnalyticGrowth
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
/-! # Bin-weighted products on intersecting analytic balls -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint

/-- Intersect the two moving balls by taking `ρ = min ρ₀ ρ₁` and
`c = max c₀ c₁`. Restrict all analytic and value bounds to this ball.
The product is analytic there and has norm at most
`(M₁*M₀)*exp((C₁+C₀)*t)`. Apply
`binWindow_logPlusNorm_bound_of_analytic_balls` with that envelope.
The ball inclusions use `t ≥ 0`, monotonicity of the exponential,
and positivity of the radii. Source: `06-additive.tex:1436–1450,1534–1550`;
`07-regular.tex:459–477`; `04-calculus.tex:280–313`. -/
theorem binWindow_product_logPlusNorm_bound_of_analytic_balls
    (N : ℕ) (ρ₀ ρ₁ M₀ M₁ c₀ c₁ C₀ C₁ : ℝ)
    (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁) (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (d : ℕ) (L f : ComplexSpace d → ℂ)
        (term : ℤ → ComplexSpace d → ℂ) (x : ComplexSpace d) (t : ℝ), 0 ≤ t →
        AnalyticOnNhd ℂ L (Metric.ball x (ρ₀ * Real.exp (-(c₀ * t)))) →
        (∀ y ∈ Metric.ball x (ρ₀ * Real.exp (-(c₀ * t))), ‖L y - L x‖ ≤ 1) →
        AnalyticOnNhd ℂ f (Metric.ball x (ρ₁ * Real.exp (-(c₁ * t)))) →
        (∀ y ∈ Metric.ball x (ρ₁ * Real.exp (-(c₁ * t))),
          ‖f y‖ ≤ M₁ * Real.exp (C₁ * t)) →
        (∀ p ∈ Finset.Icc (⌊(L x).re⌋ - 1) (⌊(L x).re⌋ + 2),
          AnalyticOnNhd ℂ (term p) (Metric.ball x (ρ₀ * Real.exp (-(c₀ * t)))) ∧
            ∀ y ∈ Metric.ball x (ρ₀ * Real.exp (-(c₀ * t))),
              ‖term p y‖ ≤ M₀ * Real.exp (C₀ * t)) →
        ∀ word : List (ComplexDerivativeSlot d), word.length ≤ N →
          logPlusNorm (complexIndependentJet word
            (fun y => ∑ᶠ p : ℤ, (binBump ((L y).re - p) : ℂ) * (f y * term p y)) x) ≤
              A + B * t := by
  let ρ := min ρ₀ ρ₁
  let c := max c₀ c₁
  have hρ : 0 < ρ := lt_min hρ₀ hρ₁
  have hc : 0 ≤ c := hc₀.trans (le_max_left _ _)
  obtain ⟨A, B, hA, hB, hbin⟩ :=
    binWindow_logPlusNorm_bound_of_analytic_balls N ρ (M₁ * M₀) c (C₀ + C₁)
      hρ (one_le_mul_of_one_le_of_one_le hM₁ hM₀) hc (add_nonneg hC₀ hC₁)
  refine ⟨A, B, hA, hB, ?_⟩
  intro d L f term x t ht hL hLd hf hfb hterm word hw
  have hsub₀ : Metric.ball x (ρ * Real.exp (-(c * t))) ⊆
      Metric.ball x (ρ₀ * Real.exp (-(c₀ * t))) := by
    apply Metric.ball_subset_ball
    exact mul_le_mul (min_le_left _ _)
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)))
      (Real.exp_nonneg _) hρ₀.le
  have hsub₁ : Metric.ball x (ρ * Real.exp (-(c * t))) ⊆
      Metric.ball x (ρ₁ * Real.exp (-(c₁ * t))) := by
    apply Metric.ball_subset_ball
    exact mul_le_mul (min_le_right _ _)
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)))
      (Real.exp_nonneg _) hρ₁.le
  refine hbin d L (fun p y => f y * term p y) x t ht (hL.mono hsub₀)
    (fun y hy => hLd y (hsub₀ hy)) ?_ word hw
  intro p hp
  refine ⟨(hf.mono hsub₁).mul ((hterm p hp).1.mono hsub₀), ?_⟩
  intro y hy
  have hy₁ := hfb y (hsub₁ hy)
  have hy₀ := (hterm p hp).2 y (hsub₀ hy)
  show ‖f y * term p y‖ ≤ M₁ * M₀ * Real.exp ((C₀ + C₁) * t)
  calc
    ‖f y * term p y‖ = ‖f y‖ * ‖term p y‖ := norm_mul _ _
    _ ≤ (M₁ * Real.exp (C₁ * t)) * (M₀ * Real.exp (C₀ * t)) :=
        mul_le_mul hy₁ hy₀ (norm_nonneg _) (mul_nonneg (by linarith) (Real.exp_nonneg _))
    _ = M₁ * M₀ * Real.exp ((C₀ + C₁) * t) := by
        rw [show (C₀ + C₁) * t = C₀ * t + C₁ * t by ring, Real.exp_add]
        ring

end Hilbert16.AdditiveA
