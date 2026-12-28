import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.AgreeMul
/-!
# Agreement of state products with a derivative on lower sets
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Expand the state coefficient of the product over its antidiagonal, then expand
each fast-series product coefficient over its antidiagonal. For a fast pair `q₁ + q₂ = μ`, both
indices are coordinatewise at most `μ`, so they lie in the lower set `J`. The first factors then
agree by `hA`; the derivative factors agree by `hB`, `PowerSeries.coeff_derivative`, and scalar
multiplication of coefficients. Thus each summand agrees, and so do the finite sums. -/
/-- On a lower set, state products with a derivative agree coefficientwise when their
factors do. -/
theorem AgreeOn.coeff_mul_derivative {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsLowerSet J)
    {A A' B B' : StateSeries n} (hA : ∀ k, AgreeOn J (PowerSeries.coeff k A) (PowerSeries.coeff k A'))
    (hB : ∀ k, AgreeOn J (PowerSeries.coeff k B) (PowerSeries.coeff k B')) (j : ℕ) :
    AgreeOn J (PowerSeries.coeff j (A * PowerSeries.derivative B))
      (PowerSeries.coeff j (A' * PowerSeries.derivative B')) := by
  have hD : ∀ k, AgreeOn J (PowerSeries.coeff k (PowerSeries.derivative B))
      (PowerSeries.coeff k (PowerSeries.derivative B')) := by
    intro k μ hμ
    simp only [cf]
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
    have hnat : (↑k + 1 : FastSeries n) = MvPowerSeries.C ((k + 1 : ℕ) : ℂ) := by
      rw [map_natCast (MvPowerSeries.C : ℂ →+* FastSeries n) (k + 1)]
      push_cast
      rfl
    simp only [hnat, MvPowerSeries.coeff_mul_C]
    have hb : MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ)
        (PowerSeries.coeff (k + 1) B) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ)
        (PowerSeries.coeff (k + 1) B') := by
      simpa only [cf] using hB (k + 1) μ hμ
    rw [hb]
  intro μ hμ
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  simp only [cf, map_sum, MvPowerSeries.coeff_apply]
  refine Finset.sum_congr rfl ?_
  intro p hp
  refine Finset.sum_congr rfl ?_
  intro q hq
  have hq_sum : q.1 + q.2 = Finsupp.equivFunOnFinite.symm μ := by
    simpa only [Finset.HasAntidiagonal.mem_antidiagonal] using hq
  have hq₁ : (q.1 : Fin n → ℕ) ≤ μ := by
    intro i
    have hi : q.1 i + q.2 i = μ i := by
      simpa using congrArg (fun d : Fin n →₀ ℕ => d i) hq_sum
    rw [← hi]
    exact Nat.le_add_right _ _
  have hq₂ : (q.2 : Fin n → ℕ) ≤ μ := by
    intro i
    have hi : q.1 i + q.2 i = μ i := by
      simpa using congrArg (fun d : Fin n →₀ ℕ => d i) hq_sum
    rw [← hi]
    exact Nat.le_add_left _ _
  have hq₁J : (q.1 : Fin n → ℕ) ∈ J := hJ hq₁ hμ
  have hq₂J : (q.2 : Fin n → ℕ) ∈ J := hJ hq₂ hμ
  have h₁ : MvPowerSeries.coeff q.1 (PowerSeries.coeff p.1 A) =
      MvPowerSeries.coeff q.1 (PowerSeries.coeff p.1 A') := by
    simpa only [cf, Finsupp.equivFunOnFinite_symm_coe] using
      hA p.1 (q.1 : Fin n → ℕ) hq₁J
  have h₂ : MvPowerSeries.coeff q.2 (PowerSeries.coeff p.2 (PowerSeries.derivative B)) =
      MvPowerSeries.coeff q.2 (PowerSeries.coeff p.2 (PowerSeries.derivative B')) := by
    simpa only [cf, Finsupp.equivFunOnFinite_symm_coe] using
      hD p.2 (q.2 : Fin n → ℕ) hq₂J
  rw [h₁, h₂]

end Hilbert16.MixedLayers
