import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.JointProductSeries
/-!
# Weighted norms of joint fast/fiber series

A joint series in the fast variables and one further variable (a state or a
fiber variable) carries the weighted absolute coefficient norm of its slices,
with a geometric weight in the degree of the last variable. It is the norm of
the corresponding state series.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/-- Joint norm of a joint series: fast weight `w` on the fast indices in `T`,
geometric weight `r` in the degree of the last variable. -/
def knorm (T : Set (Fin n → ℕ)) (w r : ℝ≥0) (s : FastSeries (n + 1)) : ℝ≥0∞ :=
  ∑' m : ℕ, snorm T w (slice m s) * (r : ℝ≥0∞) ^ m

theorem coeff_toState (s : FastSeries (n + 1)) (m : ℕ) :
    PowerSeries.coeff m (toState s) = slice m s := by
  rw [toState, jser, PowerSeries.coeff_mk]
  rfl

theorem knorm_eq_jnorm (T : Set (Fin n → ℕ)) (w r : ℝ≥0) (s : FastSeries (n + 1)) :
    knorm T w r s = jnorm T w r (toState s) := by
  simp only [knorm, jnorm, coeff_toState]

theorem snorm_slice_le (T : Set (Fin n → ℕ)) (w r : ℝ≥0) (s : FastSeries (n + 1)) (m : ℕ) :
    snorm T w (slice m s) * (r : ℝ≥0∞) ^ m ≤ knorm T w r s :=
  ENNReal.le_tsum (f := fun m => snorm T w (slice m s) * (r : ℝ≥0∞) ^ m) m

theorem snorm_coeff_le_jnorm (T : Set (Fin n → ℕ)) (w r : ℝ≥0) (f : StateSeries n) (m : ℕ) :
    snorm T w (PowerSeries.coeff m f) * (r : ℝ≥0∞) ^ m ≤ jnorm T w r f :=
  ENNReal.le_tsum (f := fun m => snorm T w (PowerSeries.coeff m f) * (r : ℝ≥0∞) ^ m) m

end Hilbert16.MixedLayers
