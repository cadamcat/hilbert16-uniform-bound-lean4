import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# Coefficient products are power series products
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Unfold `mixedCoefficientProduct`, `cf`, `ser`. Both sides are sums over the
antidiagonal of `equivFunOnFinite.symm μ` (`MvPolynomial.coeff_mul`,
`MvPowerSeries.coeff_mul`); for each pair `(p, q)`, `p, q ≤ μ` have degree `≤ deg μ`, so
`Hilbert16.OneRateLayers.finiteFastPolynomial_coeff` gives `a ⇑p` and `b ⇑q`. -/
/-- A coefficient product is the coefficient of the power series product. -/
theorem mixedCoefficientProduct_eq_cf {n : ℕ} (a b : (Fin n → ℕ) → ℂ) (μ : Fin n → ℕ) :
    mixedCoefficientProduct a b μ = cf (ser a * ser b) μ := by
  classical
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  have hdegree (x : Fin n →₀ ℕ) (hx : x ≤ d) :
      (∑ i : Fin n, x i) ≤ additiveFastDegree μ := by
    dsimp [additiveFastDegree]
    calc
      (∑ i : Fin n, x i) ≤ ∑ i : Fin n, d i :=
        Finset.sum_le_sum fun i _ => hx i
      _ = ∑ i : Fin n, μ i := by simp [d, Finsupp.equivFunOnFinite]
  have hleft {p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)}
      (hp : p ∈ Finset.HasAntidiagonal.antidiagonal d) : p.1 ≤ d := by
    intro i
    have hi := congrArg (fun x : Fin n →₀ ℕ => x i)
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    rw [← hi]
    exact Nat.le_add_right _ _
  have hright {p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)}
      (hp : p ∈ Finset.HasAntidiagonal.antidiagonal d) : p.2 ≤ d := by
    intro i
    have hi := congrArg (fun x : Fin n →₀ ℕ => x i)
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    rw [← hi]
    exact Nat.le_add_left _ _
  change
    (finiteFastPolynomial (additiveFastDegree μ) a *
      finiteFastPolynomial (additiveFastDegree μ) b).coeff d =
    MvPowerSeries.coeff d (ser a * ser b)
  rw [MvPolynomial.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl ?_
  intro p hp
  rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
    if_pos (hdegree p.1 (hleft hp)),
    Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
    if_pos (hdegree p.2 (hright hp))]
  simp [ser, MvPowerSeries.coeff_apply]

end Hilbert16.MixedLayers
