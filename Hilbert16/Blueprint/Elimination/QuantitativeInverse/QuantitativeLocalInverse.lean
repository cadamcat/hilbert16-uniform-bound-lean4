import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.InverseScaleBounds
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationNumerics.QuantitativeInverse

/-!
# `quantitative_local_inverse`

One declaration of `Hilbert16.Blueprint.Elimination.QuantitativeInverse`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

end Elimination

namespace Packages

open Elimination Filter
open scoped Topology

/-- Quantitative local inversion with retained source room and hit correction.
All source, image and inverse-derivative exponents are chosen from the input
power exponents before the maps, constants and widths. In particular an error
of order `r^T` costs only the specified
inverse-Jacobian power in its correcting displacement.
Source: `05-elimination.tex:184–218`. -/
theorem quantitative_local_inverse (k a c : ℕ) (b : ℕ → ℕ) (hk : 1 ≤ k) :
    ∃ (sourceExponent imageExponent : ℕ) (inverseExponent : ℕ → ℕ),
    ∀ (n : ℕ) (r : NumericalWidth) (f : ℕ → Space n → Space n)
      (anchor : ℕ → Space n) (B : InverseScaleBounds r f anchor k a c b),
    ∃ (sourceConstant imageConstant inverseConstant : ℝ),
      0 < sourceConstant ∧ 0 < imageConstant ∧ 0 < inverseConstant ∧
      ∀ᶠ q in atTop,
        Metric.ball (anchor q) (sourceConstant * r.value q ^ sourceExponent) ⊆ B.domain q ∧
        Nonempty (PowerInverse (f q) (anchor q) (r.value q)
          (sourceConstant * r.value q ^ sourceExponent)
          (imageConstant * r.value q ^ imageExponent)
          (2 * B.constant) k c inverseExponent inverseConstant) := by apply @_root_.Hilbert16.Blueprint.Packages.quantitative_local_inverse_proof <;> assumption
