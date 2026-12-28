import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Systems

/-!
# `InverseScaleBounds`

One declaration of `Hilbert16.Blueprint.Elimination.QuantitativeInverse`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- Forward hypotheses for a finite differentiated inverse request. The
linearization is the actual Jacobian at the anchor; higher bounds hold on
the available source neighborhood, not just at the anchor.
Source: `05-elimination.tex:184–201`. -/
structure InverseScaleBounds {n : ℕ} (r : NumericalWidth)
    (f : ℕ → Space n → Space n) (anchor : ℕ → Space n)
    (k a c : ℕ) (b : ℕ → ℕ) where
  domain : ℕ → Set (Space n)
  domain_open : ∀ q, IsOpen (domain q)
  sourceConstant : ℝ
  sourceConstant_positive : 0 < sourceConstant
  source_room : ∀ q, Metric.ball (anchor q) (sourceConstant * r.value q ^ a) ⊆
    domain q
  smooth : ∀ q, ContDiffOn ℝ (max k 2) (f q) (domain q)
  linearization : ℕ → (Space n ≃L[ℝ] Space n)
  derivative : ∀ q, fderiv ℝ (f q) (anchor q) = (linearization q).toContinuousLinearMap
  constant : ℝ
  constant_positive : 0 < constant
  inverse_bound : ∀ q, ‖(linearization q).symm.toContinuousLinearMap‖ ≤
    constant * (r.value q ^ c)⁻¹
  forward_bound : ∀ q j, 1 ≤ j → j ≤ max k 2 → ∀ x,
    x ∈ Metric.ball (anchor q) (sourceConstant * r.value q ^ a) →
      ‖iteratedFDeriv ℝ j (f q) x‖ ≤ constant * (r.value q ^ b j)⁻¹
