import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.ProductSeries
import Hilbert16.MixedLayers.Weighted.Pending.FastBaseStageDiff.ProductHasSum
import Hilbert16.MixedLayers.Weighted.Pending.FastCoefficientPowerCf
/-!
# Sums of coefficient powers

The coefficient power of an absolutely summable array of fast indices is absolutely summable, with sum the power of
the sum and sum of norms at most the power of the sum of norms.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The fast series of the coefficient array of a fast series is that series. -/
private theorem ser_cf_self {n : ℕ} (s : FastSeries n) : ser (fun κ => cf s κ) = s := by
  ext d
  simp [ser, cf, MvPowerSeries.coeff_apply]

/-- The finitely supported exponent of a fast index vanishes exactly when the index does. -/
private theorem equivFunOnFinite_symm_eq_zero_iff {n : ℕ} (μ : Fin n → ℕ) :
    Finsupp.equivFunOnFinite.symm μ = 0 ↔ μ = 0 := by
  constructor
  · intro h
    funext i
    simpa using congrArg (fun f : Fin n →₀ ℕ => f i) h
  · intro h
    subst h
    ext i
    simp

/-- Cauchy product of two absolutely summable coefficient arrays on fast indices: the product is absolutely summable,
its sum is the product of the sums, and the sum of its norms is at most the product of the sums of norms. The
convolution is taken over the antidiagonals of the finitely supported exponents. -/
private theorem coefficientProduct_hasSum_aux {n : ℕ} {a b : (Fin n → ℕ) → ℂ}
    (ha : Summable fun μ => ‖a μ‖) (hb : Summable fun μ => ‖b μ‖) :
    Summable (fun μ => ‖mixedCoefficientProduct a b μ‖) ∧
      (∑' μ, ‖mixedCoefficientProduct a b μ‖) ≤ (∑' μ, ‖a μ‖) * ∑' μ, ‖b μ‖ ∧
      HasSum (mixedCoefficientProduct a b) ((∑' μ, a μ) * ∑' μ, b μ) := by
  let e : (Fin n →₀ ℕ) ≃ (Fin n → ℕ) := Finsupp.equivFunOnFinite
  let A : (Fin n →₀ ℕ) → ℂ := fun d => a (e d)
  let B : (Fin n →₀ ℕ) → ℂ := fun d => b (e d)
  have hA : Summable fun d => ‖A d‖ := (e.summable_iff (f := fun μ => ‖a μ‖)).mpr ha
  have hB : Summable fun d => ‖B d‖ := (e.summable_iff (f := fun μ => ‖b μ‖)).mpr hb
  have hkey : ∀ d : Fin n →₀ ℕ, mixedCoefficientProduct a b (e d) =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal d, A kl.1 * B kl.2 := by
    intro d
    rw [mixedCoefficientProduct_eq_cf]
    simp only [cf, e, Equiv.symm_apply_apply]
    rw [MvPowerSeries.coeff_mul]
    simp only [MvPowerSeries.coeff_apply, ser, A, B, e]
    rfl
  have hAc : Summable fun d => A d := Summable.of_norm hA
  have hBc : Summable fun d => B d := Summable.of_norm hB
  have hAB : Summable fun x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) => A x.1 * B x.2 :=
    summable_mul_of_summable_norm hA hB
  have hr : Summable fun x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) => ‖A x.1‖ * ‖B x.2‖ :=
    Summable.mul_of_nonneg hA hB (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hs : Summable fun d : Fin n →₀ ℕ =>
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal d, ‖A kl.1‖ * ‖B kl.2‖ :=
    summable_sum_mul_antidiagonal_of_summable_mul (f := fun d => ‖A d‖) (g := fun d => ‖B d‖) hr
  have hpt : ∀ d : Fin n →₀ ℕ, ‖mixedCoefficientProduct a b (e d)‖ ≤
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal d, ‖A kl.1‖ * ‖B kl.2‖ := by
    intro d
    rw [hkey d]
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun kl _ => norm_mul _ _))
  have hC : Summable fun d : Fin n →₀ ℕ => ‖mixedCoefficientProduct a b (e d)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hs
  have hμ : Summable fun μ => ‖mixedCoefficientProduct a b μ‖ :=
    (e.summable_iff (f := fun μ => ‖mixedCoefficientProduct a b μ‖)).mp hC
  have hnorm_le : (∑' d, ‖mixedCoefficientProduct a b (e d)‖) ≤ (∑' d, ‖A d‖) * ∑' d, ‖B d‖ := by
    rw [Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hA hB hr]
    exact Summable.tsum_le_tsum hpt hC hs
  have hsumAB : HasSum (fun d => mixedCoefficientProduct a b (e d)) ((∑' d, A d) * ∑' d, B d) := by
    have hfun : (fun d => mixedCoefficientProduct a b (e d)) =
        fun d => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal d, A kl.1 * B kl.2 := funext hkey
    rw [hfun, Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hAc hBc hAB]
    exact (summable_sum_mul_antidiagonal_of_summable_mul (f := A) (g := B) hAB).hasSum
  have t1 : (∑' μ, ‖mixedCoefficientProduct a b μ‖) = ∑' d, ‖mixedCoefficientProduct a b (e d)‖ :=
    (e.tsum_eq (fun μ => ‖mixedCoefficientProduct a b μ‖)).symm
  have t2 : (∑' μ, ‖a μ‖) = ∑' d, ‖A d‖ := (e.tsum_eq (fun μ => ‖a μ‖)).symm
  have t3 : (∑' μ, ‖b μ‖) = ∑' d, ‖B d‖ := (e.tsum_eq (fun μ => ‖b μ‖)).symm
  have t4 : (∑' μ, a μ) = ∑' d, A d := (e.tsum_eq a).symm
  have t5 : (∑' μ, b μ) = ∑' d, B d := (e.tsum_eq b).symm
  refine ⟨hμ, ?_, ?_⟩
  · rw [t1, t2, t3]
    exact hnorm_le
  · rw [t4, t5]
    exact (e.hasSum_iff (f := mixedCoefficientProduct a b)).mp hsumAB

/- Proof sketch. Induction on `ell`. By `fastCoefficientPower_eq_cf`, `fastCoefficientPower a ell μ = cf (ser a ^ ell) μ`.
For `ell = 0` this is `cf 1 μ = if μ = 0 then 1 else 0` (`MvPowerSeries.coeff_one`), a single nonzero term:
`hasSum_ite_eq`, sum of norms `1`. For `ell + 1`: `ser a ^ (ell + 1) = ser a * ser a ^ ell` (`pow_succ'`) and
`ser (fun μ => cf s μ) = s` (ext; `cf`, `ser` unfold to coefficients), so with `P := fastCoefficientPower a ell`,
`fastCoefficientPower a (ell + 1) μ = cf (ser a * ser P) μ = mixedCoefficientProduct a P μ`
(`mixedCoefficientProduct_eq_cf`). Apply `mixedCoefficientProduct_hasSum` (ProductHasSum.lean) to `a` and `P`, and the
induction hypothesis (`pow_succ'`, `mul_le_mul_of_nonneg_left`). -/
/-- The coefficient power of an absolutely summable array: absolutely summable, with sum the power of the sum, and sum of
norms at most the power of the sum of norms. -/
theorem fastCoefficientPower_hasSum {S : MixedSpec} {a : MixedFastIndex S → ℂ}
    (ha : Summable fun μ => ‖a μ‖) (ell : ℕ) :
    Summable (fun μ => ‖fastCoefficientPower a ell μ‖) ∧
      (∑' μ, ‖fastCoefficientPower a ell μ‖) ≤ (∑' μ, ‖a μ‖) ^ ell ∧
      HasSum (fastCoefficientPower a ell) ((∑' μ, a μ) ^ ell) := by
  induction ell with
  | zero =>
    have hpt : ∀ μ : MixedFastIndex S, fastCoefficientPower a 0 μ = if μ = 0 then (1 : ℂ) else 0 := by
      intro μ
      rw [fastCoefficientPower_eq_cf, pow_zero]
      simp only [cf]
      rw [MvPowerSeries.coeff_one]
      simp only [equivFunOnFinite_symm_eq_zero_iff]
    have hfun : fastCoefficientPower a 0 = fun μ => if μ = 0 then (1 : ℂ) else 0 := funext hpt
    have hnorm : (fun μ => ‖fastCoefficientPower a 0 μ‖) = fun μ => if μ = 0 then (1 : ℝ) else 0 := by
      funext μ
      rw [hpt μ]
      split_ifs <;> simp
    have hsupp := hasSum_ite_eq (0 : MixedFastIndex S) (1 : ℝ)
    refine ⟨?_, ?_, ?_⟩
    · rw [hnorm]
      exact hsupp.summable
    · rw [hnorm, hsupp.tsum_eq]
      simp
    · rw [hfun, pow_zero]
      exact hasSum_ite_eq (0 : MixedFastIndex S) (1 : ℂ)
  | succ ell ih =>
    obtain ⟨hs, hle, hhas⟩ := ih
    have hser : ser (fastCoefficientPower a ell) = ser a ^ ell := by
      have hfun : fastCoefficientPower a ell = fun κ => cf (ser a ^ ell) κ :=
        funext fun κ => fastCoefficientPower_eq_cf a ell κ
      rw [hfun, ser_cf_self]
    have hrec : fastCoefficientPower a (ell + 1) =
        mixedCoefficientProduct a (fastCoefficientPower a ell) := by
      funext μ
      rw [fastCoefficientPower_eq_cf, mixedCoefficientProduct_eq_cf, hser, pow_succ']
    obtain ⟨p1, p2, p3⟩ := coefficientProduct_hasSum_aux ha (b := fastCoefficientPower a ell) hs
    rw [hrec]
    refine ⟨p1, ?_, ?_⟩
    · calc (∑' μ, ‖mixedCoefficientProduct a (fastCoefficientPower a ell) μ‖)
          ≤ (∑' μ, ‖a μ‖) * ∑' μ, ‖fastCoefficientPower a ell μ‖ := p2
        _ ≤ (∑' μ, ‖a μ‖) * (∑' μ, ‖a μ‖) ^ ell :=
            mul_le_mul_of_nonneg_left hle (tsum_nonneg fun _ => norm_nonneg _)
        _ = (∑' μ, ‖a μ‖) ^ (ell + 1) := (pow_succ' _ _).symm
    · rw [hhas.tsum_eq] at p3
      rw [pow_succ']
      exact p3

end Hilbert16.MixedLayers
