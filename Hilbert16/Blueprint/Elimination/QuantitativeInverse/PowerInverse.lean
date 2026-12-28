import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Hilbert16.Blueprint.Systems

/-!
# `PowerInverse`

One declaration of `Hilbert16.Blueprint.Elimination.QuantitativeInverse`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- An actual inverse on a source and an image ball, with a linear correction
bound and fixed finite derivative bounds. -/
structure PowerInverse {n : ℕ} (f : Space n → Space n) (anchor : Space n)
    (r sourceRadius imageRadius correctionConstant : ℝ) (k c : ℕ)
    (inverseExponent : ℕ → ℕ) (inverseConstant : ℝ) where
  inverse : Space n → Space n
  smooth : ContDiffOn ℝ k inverse (Metric.ball (f anchor) imageRadius)
  maps_to : ∀ y ∈ Metric.ball (f anchor) imageRadius,
    inverse y ∈ Metric.ball anchor sourceRadius
  right_inverse : ∀ y ∈ Metric.ball (f anchor) imageRadius, f (inverse y) = y
  left_inverse : ∀ x ∈ Metric.ball anchor sourceRadius,
    f x ∈ Metric.ball (f anchor) imageRadius → inverse (f x) = x
  injective : Set.InjOn f (Metric.ball anchor sourceRadius)
  correction : ∀ y ∈ Metric.ball (f anchor) imageRadius,
    ‖inverse y - anchor‖ ≤ correctionConstant * (r ^ c)⁻¹ * ‖y - f anchor‖
  derivative_bound : ∀ j, 1 ≤ j → j ≤ k → ∀ y ∈ Metric.ball (f anchor) imageRadius,
    ‖iteratedFDeriv ℝ j inverse y‖ ≤ inverseConstant * (r ^ inverseExponent j)⁻¹
