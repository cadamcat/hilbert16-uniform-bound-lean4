import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.ProductSeries
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# State Taylor series of coefficient products
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma fastCoeff_mul {n : ℕ} (a b : (Fin n → ℕ) → ℂ) (μ : Fin n → ℕ) :
    cf (ser a * ser b) μ =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
        a (Finsupp.equivFunOnFinite p.1) * b (Finsupp.equivFunOnFinite p.2) := by
  classical
  change MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ) (ser a * ser b) = _
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl ?_
  intro p hp
  rfl

private lemma finiteFastPolynomial_coeff_of_degree {n : ℕ} (N : ℕ)
    (a : (Fin n → ℕ) → ℂ) (μ : Fin n → ℕ)
    (hμ : additiveFastDegree μ ≤ N) :
    (finiteFastPolynomial N a).coeff (Finsupp.equivFunOnFinite.symm μ) = a μ := by
  rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
  have hsum : (∑ i : Fin n, (Finsupp.equivFunOnFinite.symm μ) i) =
      additiveFastDegree μ := by
    change (∑ i : Fin n, μ i) = ∑ i : Fin n, μ i
    rfl
  have hfun : (fun i => (Finsupp.equivFunOnFinite.symm μ) i) = μ := by
    funext i
    rfl
  rw [hsum, hfun]
  simp [hμ]

private lemma additiveFastDegree_le_of_mem_antidiagonal {n : ℕ}
    (μ : Fin n → ℕ) (p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ))
    (hp : p ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm μ)) :
    additiveFastDegree (Finsupp.equivFunOnFinite p.1) ≤ additiveFastDegree μ := by
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  unfold additiveFastDegree
  apply Finset.sum_le_sum
  intro i hi
  have hcoord : Finsupp.equivFunOnFinite p.1 i + Finsupp.equivFunOnFinite p.2 i = μ i := by
    have h := congrArg (fun f : Fin n → ℕ => f i)
      (congrArg Finsupp.equivFunOnFinite hp')
    simpa using h
  omega

private lemma additiveFastDegree_right_le_of_mem_antidiagonal {n : ℕ}
    (μ : Fin n → ℕ) (p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ))
    (hp : p ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm μ)) :
    additiveFastDegree (Finsupp.equivFunOnFinite p.2) ≤ additiveFastDegree μ := by
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  unfold additiveFastDegree
  apply Finset.sum_le_sum
  intro i hi
  have hcoord : Finsupp.equivFunOnFinite p.2 i ≤ μ i := by
    have h := congrArg (fun f : Fin n → ℕ => f i)
      (congrArg Finsupp.equivFunOnFinite hp')
    have hcoord' : Finsupp.equivFunOnFinite p.1 i + Finsupp.equivFunOnFinite p.2 i = μ i := by
      simpa using h
    omega
  exact hcoord

private lemma mixedCoefficientProduct_eq_cf_direct {n : ℕ}
    (a b : (Fin n → ℕ) → ℂ) (μ : Fin n → ℕ) :
    mixedCoefficientProduct a b μ = cf (ser a * ser b) μ := by
  classical
  rw [mixedCoefficientProduct, MvPolynomial.coeff_mul, fastCoeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hpa := finiteFastPolynomial_coeff_of_degree (additiveFastDegree μ) a
    (Finsupp.equivFunOnFinite p.1)
    (additiveFastDegree_le_of_mem_antidiagonal μ p hp)
  have hpb := finiteFastPolynomial_coeff_of_degree (additiveFastDegree μ) b
    (Finsupp.equivFunOnFinite p.2)
    (additiveFastDegree_right_le_of_mem_antidiagonal μ p hp)
  have hpa' : (finiteFastPolynomial (additiveFastDegree μ) a).coeff p.1 =
      a (Finsupp.equivFunOnFinite p.1) := by simpa using hpa
  have hpb' : (finiteFastPolynomial (additiveFastDegree μ) b).coeff p.2 =
      b (Finsupp.equivFunOnFinite p.2) := by simpa using hpb
  rw [hpa', hpb']

private lemma fastSeries_ext {n : ℕ} {s t : FastSeries n}
    (h : ∀ μ, cf s μ = cf t μ) : s = t := by
  ext d
  simpa [cf, Finsupp.equivFunOnFinite_symm_coe] using h (⇑d)

private lemma cf_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → FastSeries n)
    (μ : Fin n → ℕ) :
    cf (∑ i ∈ s, f i) μ = ∑ i ∈ s, cf (f i) μ := by
  classical
  simp [cf]

private lemma normalized_iteratedDeriv_mul {f g : ℂ → ℂ} {j : ℕ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    iteratedDeriv j (f * g) 0 / (j.factorial : ℂ) =
      ∑ i ∈ Finset.range (j + 1),
        (iteratedDeriv i f 0 / (i.factorial : ℂ)) *
          (iteratedDeriv (j - i) g 0 / ((j - i).factorial : ℂ)) := by
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose :
      (j.choose i : ℂ) * (i.factorial : ℂ) * ((j - i).factorial : ℂ) =
        (j.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hij
  have hcoef : (j.choose i : ℂ) / (j.factorial : ℂ) =
      1 / ((i.factorial : ℂ) * ((j - i).factorial : ℂ)) := by
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos j).ne',
      Nat.cast_ne_zero.mpr (Nat.factorial_pos i).ne',
      Nat.cast_ne_zero.mpr (Nat.factorial_pos (j - i)).ne']
    exact hchoose
  calc
    (j.choose i : ℂ) * iteratedDeriv i f 0 * iteratedDeriv (j - i) g 0 *
        (j.factorial : ℂ)⁻¹ =
        ((j.choose i : ℂ) / (j.factorial : ℂ)) *
          (iteratedDeriv i f 0 * iteratedDeriv (j - i) g 0) := by ring
    _ = (1 / ((i.factorial : ℂ) * ((j - i).factorial : ℂ))) *
          (iteratedDeriv i f 0 * iteratedDeriv (j - i) g 0) := by rw [hcoef]
    _ = (iteratedDeriv i f 0 / (i.factorial : ℂ)) *
          (iteratedDeriv (j - i) g 0 / ((j - i).factorial : ℂ)) := by
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos i).ne',
        Nat.cast_ne_zero.mpr (Nat.factorial_pos (j - i)).ne']

/- Proof sketch. Coefficientwise at `(κ, j)`: by `mixedCoefficientProduct_eq_cf` (pointwise in
`v`) the function is `v ↦ ∑_{(p, q) ∈ antidiagonal κ} A p v * B q v`, a finite sum of products
of functions analytic at `0`. Its `j`-th derivative at `0` is the Leibniz sum
`∑_{i ≤ j} choose j i (iteratedDeriv i (A p) 0) (iteratedDeriv (j - i) (B q) 0)` (Leibniz rule
for `iteratedDeriv` of products of functions `ContDiffAt` at `0`, e.g. via `iteratedDerivWithin`
on a small ball or `HasFPowerSeriesAt.mul`/`AnalyticAt` power series coefficients:
`iteratedDeriv j f 0 / j! = (p.coeff j)` for the power series `p` of `f` at `0`, and power series of
products are Cauchy products). Dividing by `j!` gives the Cauchy product of Taylor coefficients,
which is the coefficient of `taylorSeries A * taylorSeries B` (`PowerSeries.coeff_mul`,
`MvPowerSeries.coeff_mul`, `cf_ser`). -/
/-- For state functions analytic at zero, the state Taylor series of a coefficient
product is the product of the state Taylor series. -/
theorem taylorSeries_product {n : ℕ} {A B : (Fin n → ℕ) → ℂ → ℂ}
    (hA : ∀ κ, AnalyticAt ℂ (A κ) 0) (hB : ∀ κ, AnalyticAt ℂ (B κ) 0) :
    taylorSeries (fun κ v => mixedCoefficientProduct (fun ν => A ν v) (fun ν => B ν v) κ) =
      taylorSeries A * taylorSeries B := by
  classical
  apply PowerSeries.ext
  intro j
  apply fastSeries_ext
  intro κ
  let I := Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm κ)
  have hfun : (fun v => mixedCoefficientProduct (fun ν => A ν v) (fun ν => B ν v) κ) =
      fun v => ∑ p ∈ I,
        A (Finsupp.equivFunOnFinite p.1) v * B (Finsupp.equivFunOnFinite p.2) v := by
    funext v
    rw [mixedCoefficientProduct_eq_cf_direct, fastCoeff_mul]
  have hleft :
      cf (PowerSeries.coeff j
        (taylorSeries (fun κ v => mixedCoefficientProduct
          (fun ν => A ν v) (fun ν => B ν v) κ))) κ =
        ∑ p ∈ I,
          ∑ i ∈ Finset.range (j + 1),
            (iteratedDeriv i (A (Finsupp.equivFunOnFinite p.1)) 0 / (i.factorial : ℂ)) *
              (iteratedDeriv (j - i) (B (Finsupp.equivFunOnFinite p.2)) 0 /
                ((j - i).factorial : ℂ)) := by
    simp only [taylorSeries, PowerSeries.coeff_mk, cf_ser]
    rw [hfun, iteratedDeriv_fun_sum]
    · rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro p hp
      exact normalized_iteratedDeriv_mul (hA _) (hB _)
    · intro p hp
      exact ((hA (Finsupp.equivFunOnFinite p.1)).mul
        (hB (Finsupp.equivFunOnFinite p.2))).contDiffAt.of_le le_top
  have hright :
      cf (PowerSeries.coeff j (taylorSeries A * taylorSeries B)) κ =
        ∑ i ∈ Finset.range (j + 1), ∑ p ∈ I,
          (iteratedDeriv i (A (Finsupp.equivFunOnFinite p.1)) 0 / (i.factorial : ℂ)) *
          (iteratedDeriv (j - i) (B (Finsupp.equivFunOnFinite p.2)) 0 /
            ((j - i).factorial : ℂ)) := by
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
    simp_rw [taylorSeries, PowerSeries.coeff_mk, cf_sum, fastCoeff_mul]
    rfl
  rw [hleft, hright, Finset.sum_comm]

end Hilbert16.MixedLayers
