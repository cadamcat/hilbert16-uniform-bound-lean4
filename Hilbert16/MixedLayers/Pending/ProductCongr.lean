import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# Locality of coefficient products
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination

/- Proof sketch. Unfold `mixedCoefficientProduct`; `MvPolynomial.coeff_mul` writes the
coefficient as a sum over `Finset.antidiagonal (equivFunOnFinite.symm μ)`. For each pair
`(p, q)` in it, `p ≤ μ` and `q ≤ μ` pointwise, and by
`Hilbert16.OneRateLayers.finiteFastPolynomial_coeff` each factor is `a p` (resp. `b q`) or
`0` under the same degree test for both arrays; rewrite with `ha`, `hb`
(`Finset.sum_congr`). -/
/-- A coefficient of a product only reads the factors at smaller indices. -/
theorem mixedCoefficientProduct_congr {n : ℕ} {a a' b b' : (Fin n → ℕ) → ℂ}
    {μ : Fin n → ℕ} (ha : ∀ ν, ν ≤ μ → a ν = a' ν) (hb : ∀ ν, ν ≤ μ → b ν = b' ν) :
    mixedCoefficientProduct a b μ = mixedCoefficientProduct a' b' μ := by
  classical
  unfold mixedCoefficientProduct
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro pq hpq
  rcases pq with ⟨p, q⟩
  have hpq' : p + q = Finsupp.equivFunOnFinite.symm μ :=
    Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
  have hp : p ≤ Finsupp.equivFunOnFinite.symm μ := by
    rw [← hpq']
    exact le_add_right le_rfl
  have hq : q ≤ Finsupp.equivFunOnFinite.symm μ := by
    rw [← hpq']
    exact le_add_left le_rfl
  have hpcoord : ∀ i, p i ≤ μ i := by
    intro i
    simpa using hp i
  have hqcoord : ∀ i, q i ≤ μ i := by
    intro i
    simpa using hq i
  have hpdeg : (∑ i : Fin n, p i) ≤ additiveFastDegree μ := by
    calc
      (∑ i : Fin n, p i) ≤ ∑ i : Fin n, (Finsupp.equivFunOnFinite.symm μ) i :=
        Finset.sum_le_sum fun i _ => hp i
      _ = additiveFastDegree μ := by simp [additiveFastDegree]
  have hqdeg : (∑ i : Fin n, q i) ≤ additiveFastDegree μ := by
    calc
      (∑ i : Fin n, q i) ≤ ∑ i : Fin n, (Finsupp.equivFunOnFinite.symm μ) i :=
        Finset.sum_le_sum fun i _ => hq i
      _ = additiveFastDegree μ := by simp [additiveFastDegree]
  simp only [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
  simp only [if_pos hpdeg, if_pos hqdeg]
  rw [ha (fun i => p i) hpcoord, hb (fun i => q i) hqcoord]

end Hilbert16.MixedLayers
