import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastSeries
/-!
# Weighted absolute coefficient norms of fast series

The norm of a fast series on a set of fast indices is the sum of the absolute
values of its coefficients there, weighted by a fixed power of the total
degree. It takes values in `ℝ≥0∞`, so no summability bookkeeping is needed.
On a lower set the norm is submultiplicative. A state series carries an
additional geometric weight in the state degree.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The weight of a fast exponent. -/
def expWeight (w : ℝ≥0) (d : Fin n →₀ ℕ) : ℝ≥0∞ := (w : ℝ≥0∞) ^ additiveFastDegree ⇑d

/-- Weighted absolute coefficient norm of a fast series on a set of fast indices. -/
def snorm (T : Set (Fin n → ℕ)) (w : ℝ≥0) (s : FastSeries n) : ℝ≥0∞ :=
  ∑' d : Fin n →₀ ℕ, {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
    (fun d => (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d) d

/-- The fast indices of `T` of total degree at most `D`. -/
def degLE (T : Set (Fin n → ℕ)) (D : ℕ) : Set (Fin n → ℕ) :=
  {μ | μ ∈ T ∧ additiveFastDegree μ ≤ D}

theorem isLowerSet_degLE {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (D : ℕ) :
    IsLowerSet (degLE T D) := by
  intro μ ν hνμ hμ
  refine ⟨hT hνμ hμ.1, le_trans ?_ hμ.2⟩
  exact Finset.sum_le_sum fun i _ => hνμ i

/-- Joint norm of a state series, with geometric weight `r` in the state degree. -/
def jnorm (T : Set (Fin n → ℕ)) (w r : ℝ≥0) (f : StateSeries n) : ℝ≥0∞ :=
  ∑' m : ℕ, snorm T w (PowerSeries.coeff m f) * (r : ℝ≥0∞) ^ m

end Hilbert16.MixedLayers
