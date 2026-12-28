import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.ProductSeries
/-!
# Sums of coefficient products

The coefficient product of two absolutely summable arrays of fast indices is absolutely summable, its sum is the
product of the two sums, and the sum of its norms is at most the product of the sums of norms (Cauchy product over
the antidiagonals of the fast indices).
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- At the index of a finitely supported exponent `d`, the coefficient product is the sum of the
products of the coefficients over the antidiagonal of `d`. -/
private lemma mixedCoefficientProduct_apply_finsupp {n : ℕ} (a b : (Fin n → ℕ) → ℂ)
    (d : Fin n →₀ ℕ) :
    mixedCoefficientProduct a b (Finsupp.equivFunOnFinite d) =
      ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal d,
        a (Finsupp.equivFunOnFinite pq.1) * b (Finsupp.equivFunOnFinite pq.2) := by
  rw [mixedCoefficientProduct_eq_cf]
  simp only [cf, Equiv.symm_apply_apply, MvPowerSeries.coeff_mul]
  rfl

/-- Cauchy product over an additive monoid with antidiagonals: if two families are absolutely
summable, the norms of their antidiagonal sums are summable. -/
private lemma summable_norm_antidiagonal_sum {A : Type*} [AddCommMonoid A]
    [Finset.HasAntidiagonal A] {f g : A → ℂ} (hf : Summable fun x => ‖f x‖)
    (hg : Summable fun x => ‖g x‖) :
    Summable fun d => ‖∑ kl ∈ Finset.HasAntidiagonal.antidiagonal d, f kl.1 * g kl.2‖ := by
  have hR : Summable fun x : A × A => ‖f x.1‖ * ‖g x.2‖ :=
    hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hD : Summable fun d => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal d, ‖f kl.1‖ * ‖g kl.2‖ :=
    summable_sum_mul_antidiagonal_of_summable_mul (f := fun x => ‖f x‖) (g := fun x => ‖g x‖) hR
  refine Summable.of_nonneg_of_le (fun d => norm_nonneg _) (fun d => ?_) hD
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun kl _ => norm_mul _ _

/- Proof sketch. Transport along `e := Finsupp.equivFunOnFinite : (Fin n →₀ ℕ) ≃ (Fin n → ℕ)`: put `a' := a ∘ e`,
`b' := b ∘ e`; summability and sums are preserved by the equivalence (`Equiv.summable_iff`, `Equiv.hasSum_iff`).
By `mixedCoefficientProduct_eq_cf` and `MvPowerSeries.coeff_mul`,
`mixedCoefficientProduct a b (e d) = ∑ pq ∈ Finset.antidiagonal d, a' pq.1 * b' pq.2` (`cf`/`ser` unfold to
coefficients: `cf s μ = MvPowerSeries.coeff (equivFunOnFinite.symm μ) s`, `ser a d = a d`). Then Mathlib's Cauchy
product on a type with `Finset.HasAntidiagonal` gives the claims:
`summable_norm_sum_mul_antidiagonal_of_summable_norm`, `tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`
(and `Summable.hasSum`), and for the norm bound `norm_sum_le` on each antidiagonal followed by
`tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm` for the real arrays `‖a'‖`, `‖b'‖`. -/
/-- The coefficient product of two absolutely summable arrays: absolutely summable, with sum the product of the sums,
and sum of norms at most the product of the sums of norms. -/
theorem mixedCoefficientProduct_hasSum {n : ℕ} {a b : (Fin n → ℕ) → ℂ}
    (ha : Summable fun μ => ‖a μ‖) (hb : Summable fun μ => ‖b μ‖) :
    Summable (fun μ => ‖mixedCoefficientProduct a b μ‖) ∧
      (∑' μ, ‖mixedCoefficientProduct a b μ‖) ≤ (∑' μ, ‖a μ‖) * ∑' μ, ‖b μ‖ ∧
      HasSum (mixedCoefficientProduct a b) ((∑' μ, a μ) * ∑' μ, b μ) := by
  have hA : Summable fun d : Fin n →₀ ℕ => ‖a (Finsupp.equivFunOnFinite d)‖ :=
    (Equiv.summable_iff (f := fun μ => ‖a μ‖) Finsupp.equivFunOnFinite).2 ha
  have hB : Summable fun d : Fin n →₀ ℕ => ‖b (Finsupp.equivFunOnFinite d)‖ :=
    (Equiv.summable_iff (f := fun μ => ‖b μ‖) Finsupp.equivFunOnFinite).2 hb
  have hA' : Summable fun d : Fin n →₀ ℕ => a (Finsupp.equivFunOnFinite d) := hA.of_norm
  have hB' : Summable fun d : Fin n →₀ ℕ => b (Finsupp.equivFunOnFinite d) := hB.of_norm
  have hsumA : ∑' d : Fin n →₀ ℕ, a (Finsupp.equivFunOnFinite d) = ∑' μ, a μ :=
    Equiv.tsum_eq Finsupp.equivFunOnFinite a
  have hsumB : ∑' d : Fin n →₀ ℕ, b (Finsupp.equivFunOnFinite d) = ∑' μ, b μ :=
    Equiv.tsum_eq Finsupp.equivFunOnFinite b
  have hsumNA : ∑' d : Fin n →₀ ℕ, ‖a (Finsupp.equivFunOnFinite d)‖ = ∑' μ, ‖a μ‖ :=
    Equiv.tsum_eq Finsupp.equivFunOnFinite (fun μ => ‖a μ‖)
  have hsumNB : ∑' d : Fin n →₀ ℕ, ‖b (Finsupp.equivFunOnFinite d)‖ = ∑' μ, ‖b μ‖ :=
    Equiv.tsum_eq Finsupp.equivFunOnFinite (fun μ => ‖b μ‖)
  have hprod : Summable fun x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) =>
      a (Finsupp.equivFunOnFinite x.1) * b (Finsupp.equivFunOnFinite x.2) :=
    summable_mul_of_summable_norm (f := fun d => a (Finsupp.equivFunOnFinite d))
      (g := fun d => b (Finsupp.equivFunOnFinite d)) hA hB
  have hcoef : ∀ d : Fin n →₀ ℕ, mixedCoefficientProduct a b (Finsupp.equivFunOnFinite d) =
      ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal d,
        a (Finsupp.equivFunOnFinite pq.1) * b (Finsupp.equivFunOnFinite pq.2) :=
    fun d => mixedCoefficientProduct_apply_finsupp a b d
  have hC : Summable fun d : Fin n →₀ ℕ =>
      ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal d,
        a (Finsupp.equivFunOnFinite pq.1) * b (Finsupp.equivFunOnFinite pq.2) :=
    summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun d => a (Finsupp.equivFunOnFinite d))
      (g := fun d => b (Finsupp.equivFunOnFinite d)) hprod
  have hMnorm : Summable fun d : Fin n →₀ ℕ =>
      ‖mixedCoefficientProduct a b (Finsupp.equivFunOnFinite d)‖ := by
    simp only [hcoef]
    exact summable_norm_antidiagonal_sum
      (f := fun d => a (Finsupp.equivFunOnFinite d))
      (g := fun d => b (Finsupp.equivFunOnFinite d)) hA hB
  refine ⟨?_, ?_, ?_⟩
  · exact (Equiv.summable_iff (f := fun μ => ‖mixedCoefficientProduct a b μ‖)
      Finsupp.equivFunOnFinite).1 hMnorm
  · have hRprod : Summable fun x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) =>
        ‖a (Finsupp.equivFunOnFinite x.1)‖ * ‖b (Finsupp.equivFunOnFinite x.2)‖ :=
      Summable.mul_of_nonneg (f := fun d => ‖a (Finsupp.equivFunOnFinite d)‖)
        (g := fun d => ‖b (Finsupp.equivFunOnFinite d)‖) hA hB
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hRsum : Summable fun d : Fin n →₀ ℕ =>
        ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal d,
          ‖a (Finsupp.equivFunOnFinite pq.1)‖ * ‖b (Finsupp.equivFunOnFinite pq.2)‖ :=
      summable_sum_mul_antidiagonal_of_summable_mul
        (f := fun d => ‖a (Finsupp.equivFunOnFinite d)‖)
        (g := fun d => ‖b (Finsupp.equivFunOnFinite d)‖) hRprod
    have hL : ∑' μ, ‖mixedCoefficientProduct a b μ‖ =
        ∑' d : Fin n →₀ ℕ, ‖mixedCoefficientProduct a b (Finsupp.equivFunOnFinite d)‖ :=
      (Equiv.tsum_eq Finsupp.equivFunOnFinite
        (fun μ => ‖mixedCoefficientProduct a b μ‖)).symm
    have hR : (∑' μ, ‖a μ‖) * ∑' μ, ‖b μ‖ =
        ∑' d : Fin n →₀ ℕ, ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal d,
          ‖a (Finsupp.equivFunOnFinite pq.1)‖ * ‖b (Finsupp.equivFunOnFinite pq.2)‖ := by
      rw [← hsumNA, ← hsumNB]
      exact hA.tsum_mul_tsum_eq_tsum_sum_antidiagonal hB hRprod
    rw [hL, hR]
    refine Summable.tsum_le_tsum (fun d => ?_) hMnorm hRsum
    rw [hcoef]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun pq _ => norm_mul _ _
  · have hHS : HasSum (fun d : Fin n →₀ ℕ => mixedCoefficientProduct a b (Finsupp.equivFunOnFinite d))
        ((∑' μ, a μ) * ∑' μ, b μ) := by
      rw [← hsumA, ← hsumB, hA'.tsum_mul_tsum_eq_tsum_sum_antidiagonal hB' hprod]
      simp only [hcoef]
      exact hC.hasSum
    exact (Equiv.hasSum_iff (f := mixedCoefficientProduct a b) Finsupp.equivFunOnFinite).1 hHS

end Hilbert16.MixedLayers
