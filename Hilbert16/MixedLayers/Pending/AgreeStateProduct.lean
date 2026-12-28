import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.AgreeMul
/-!
# Agreement of state products on lower sets
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `PowerSeries.coeff_mul`: the `j`-th coefficient is the finite sum over the
antidiagonal of `coeff i A * coeff k B`; each product agrees by `AgreeOn.mul hJ`; `cf` is
additive (`map_sum`), so finite sums agree. -/
/-- On a lower set, state products agree coefficientwise when their factors do. -/
theorem AgreeOn.coeff_mul_state {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsLowerSet J)
    {A A' B B' : StateSeries n}
    (hA : ∀ k, AgreeOn J (PowerSeries.coeff k A) (PowerSeries.coeff k A'))
    (hB : ∀ k, AgreeOn J (PowerSeries.coeff k B) (PowerSeries.coeff k B')) (j : ℕ) :
    AgreeOn J (PowerSeries.coeff j (A * B)) (PowerSeries.coeff j (A' * B')) := by
  intro μ hμ
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  simp only [cf, map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  exact AgreeOn.mul hJ (hA p.1) (hB p.2) μ hμ

end Hilbert16.MixedLayers
