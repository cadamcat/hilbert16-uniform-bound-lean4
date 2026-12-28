import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# Locality of coefficient products with a vanishing factor
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination

/- Proof sketch. As for `mixedCoefficientProduct_congr`: by `MvPolynomial.coeff_mul` and
`Hilbert16.OneRateLayers.finiteFastPolynomial_coeff` the coefficient is
`∑ (p, q) ∈ antidiagonal μ, a p * b q` (with the degree tests, which hold since `p, q ≤ μ`).
In each term either `a p = 0`, where `p = μ - q` (pointwise, `q ≤ μ`), or `b q = b' q`
by `hb q`. -/
/-- A coefficient of a product only reads the second factor where the
complementary coefficient of the first factor is nonzero. -/
theorem mixedCoefficientProduct_congr_right {n : ℕ} {a b b' : (Fin n → ℕ) → ℂ}
    {μ : Fin n → ℕ} (hb : ∀ ν, ν ≤ μ → a (μ - ν) ≠ 0 → b ν = b' ν) :
    mixedCoefficientProduct a b μ = mixedCoefficientProduct a b' μ := by
  classical
  unfold mixedCoefficientProduct
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun pq hpq => ?_
  obtain ⟨p, q⟩ := pq
  have hpqEq : p + q = Finsupp.equivFunOnFinite.symm μ :=
    (Finset.HasAntidiagonal.mem_antidiagonal).mp hpq
  have hsum : ∀ i, p i + q i = μ i := by
    intro i
    rw [← Finsupp.add_apply, hpqEq]
    rfl
  have hple : ∀ i, p i ≤ μ i := by
    intro i
    calc
      p i ≤ p i + q i := Nat.le_add_right _ _
      _ = μ i := hsum i
  have hqle : ∀ i, q i ≤ μ i := by
    intro i
    calc
      q i ≤ p i + q i := Nat.le_add_left _ _
      _ = μ i := hsum i
  have hpN : (∑ i : Fin n, p i) ≤ additiveFastDegree μ := by
    unfold additiveFastDegree
    exact Finset.sum_le_sum fun i _ => hple i
  have hqN : (∑ i : Fin n, q i) ≤ additiveFastDegree μ := by
    unfold additiveFastDegree
    exact Finset.sum_le_sum fun i _ => hqle i
  have hqμ : (fun i => q i) ≤ μ := by
    intro i
    exact hqle i
  have hp_eq : (fun i => p i) = μ - (fun i => q i) := by
    funext i
    change p i = μ i - q i
    calc
      p i = (p i + q i) - q i := (Nat.add_sub_cancel _ _).symm
      _ = μ i - q i := by rw [hsum i]
  simp only [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
    if_pos hpN, if_pos hqN]
  by_cases ha : a (fun i => p i) = 0
  · simp [ha]
  · have hval : a (fun i => p i) = a (μ - (fun i => q i)) := congrArg a hp_eq
    have hane : a (μ - (fun i => q i)) ≠ 0 := by
      intro hz
      apply ha
      rw [hval]
      exact hz
    have hbq := hb (fun i => q i) hqμ hane
    rw [hbq]

end Hilbert16.MixedLayers
