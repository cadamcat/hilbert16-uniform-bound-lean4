import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.MixedLayers.Pending.ProductCongr
import Hilbert16.OneRateLayers.Pending.CoeffMulAnalytic
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# Analytic dependence of coefficient products
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination

private theorem mixedCoefficientProduct_congr_direct {n : ℕ}
    {a a' b b' : (Fin n → ℕ) → ℂ} {μ : Fin n → ℕ}
    (ha : ∀ ν, ν ≤ μ → a ν = a' ν) (hb : ∀ ν, ν ≤ μ → b ν = b' ν) :
    mixedCoefficientProduct a b μ = mixedCoefficientProduct a' b' μ := by
  classical
  let N := additiveFastDegree μ
  let m := Finsupp.equivFunOnFinite.symm μ
  have hdegree (k : Fin n →₀ ℕ) (hk : k ≤ m) : ∑ i, k i ≤ N := by
    have hcoord (i : Fin n) : k i ≤ μ i := by
      have hi := hk i
      simpa [m, Finsupp.equivFunOnFinite] using hi
    calc
      (∑ i : Fin n, k i) ≤ ∑ i, μ i :=
        Finset.sum_le_sum (fun i _ => hcoord i)
      _ = N := by simp [N, additiveFastDegree]
  have hcoeffA (k : Fin n →₀ ℕ) (hk : k ≤ m) :
      (finiteFastPolynomial N a).coeff k = (finiteFastPolynomial N a').coeff k := by
    have hkN := hdegree k hk
    rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
      Hilbert16.OneRateLayers.finiteFastPolynomial_coeff, if_pos hkN, if_pos hkN]
    exact ha (fun i => k i) (by
      intro i
      have hi := hk i
      simpa [m, Finsupp.equivFunOnFinite] using hi)
  have hcoeffB (k : Fin n →₀ ℕ) (hk : k ≤ m) :
      (finiteFastPolynomial N b).coeff k = (finiteFastPolynomial N b').coeff k := by
    have hkN := hdegree k hk
    rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
      Hilbert16.OneRateLayers.finiteFastPolynomial_coeff, if_pos hkN, if_pos hkN]
    exact hb (fun i => k i) (by
      intro i
      have hi := hk i
      simpa [m, Finsupp.equivFunOnFinite] using hi)
  change (finiteFastPolynomial N a * finiteFastPolynomial N b).coeff m =
    (finiteFastPolynomial N a' * finiteFastPolynomial N b').coeff m
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hpadd : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hp1 : p.1 ≤ m := by
    intro i
    have hi := congrArg (fun q : Fin n →₀ ℕ => q i) hpadd
    have hi' : p.1 i + p.2 i = μ i := by
      simpa [m, Finsupp.equivFunOnFinite] using hi
    have hm : m i = μ i := by simp [m, Finsupp.equivFunOnFinite]
    rw [hm]
    omega
  have hp2 : p.2 ≤ m := by
    intro i
    have hi := congrArg (fun q : Fin n →₀ ℕ => q i) hpadd
    have hi' : p.1 i + p.2 i = μ i := by
      simpa [m, Finsupp.equivFunOnFinite] using hi
    have hm : m i = μ i := by simp [m, Finsupp.equivFunOnFinite]
    rw [hm]
    omega
  rw [hcoeffA p.1 hp1, hcoeffB p.2 hp2]

/- Proof sketch. Put `ã ν x = if ν ≤ μ then a ν x else 0` and `b̃` likewise; these are
analytic on `U` for every `ν` (`analyticOnNhd_const`). By `mixedCoefficientProduct_congr`
the product at `μ` is unchanged pointwise (`AnalyticOnNhd.congr`/`funext`). Unfold
`mixedCoefficientProduct` and apply `Hilbert16.OneRateLayers.analyticOnNhd_coeff_mul_finiteFast`
with `N = additiveFastDegree μ` and `m = Finsupp.equivFunOnFinite.symm μ`. -/
/-- A coefficient of a product of analytically varying arrays is analytic when
the factors at smaller indices are. -/
theorem analyticOnNhd_mixedCoefficientProduct {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} {a b : (Fin n → ℕ) → E → ℂ} {μ : Fin n → ℕ}
    (ha : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (a ν) U) (hb : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (b ν) U) :
    AnalyticOnNhd ℂ (fun x => mixedCoefficientProduct (fun ν => a ν x) (fun ν => b ν x) μ) U := by
  classical
  let a' : (Fin n → ℕ) → E → ℂ := fun ν x => if ν ≤ μ then a ν x else 0
  let b' : (Fin n → ℕ) → E → ℂ := fun ν x => if ν ≤ μ then b ν x else 0
  have ha' : ∀ ν, AnalyticOnNhd ℂ (a' ν) U := by
    intro ν
    by_cases hν : ν ≤ μ
    · simpa [a', hν] using ha ν hν
    · simpa [a', hν] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  have hb' : ∀ ν, AnalyticOnNhd ℂ (b' ν) U := by
    intro ν
    by_cases hν : ν ≤ μ
    · simpa [b', hν] using hb ν hν
    · simpa [b', hν] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  have hEq :
      (fun x => mixedCoefficientProduct (fun ν => a ν x) (fun ν => b ν x) μ) =
        (fun x => mixedCoefficientProduct (fun ν => a' ν x) (fun ν => b' ν x) μ) := by
    funext x
    apply mixedCoefficientProduct_congr_direct
    · intro ν hν
      simp [a', hν]
    · intro ν hν
      simp [b', hν]
  rw [hEq]
  exact Hilbert16.OneRateLayers.analyticOnNhd_coeff_mul_finiteFast
    (N := additiveFastDegree μ) a' b' ha' hb'
    (Finsupp.equivFunOnFinite.symm μ)

end Hilbert16.MixedLayers
