import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastSeries
/-!
# Truncation independence of state substitution
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n : ℕ}

/- Proof sketch. For `m > additiveFastDegree d`, `MvPowerSeries.coeff d (a * φ ^ m) = 0`:
every coefficient of `φ ^ m` at an index of degree `< m` vanishes when `φ` has zero constant
term (induction on `m` with `MvPowerSeries.coeff_mul`: an antidiagonal pair `(p, q)` of `e`
has `p = 0` or a positive degree; or use `MvPowerSeries.order`/`le_order_pow` and
`coeff_of_lt_order`), and `coeff_mul` for `a * φ^m` only reads `φ ^ m` at indices `≤ d`.
Then split `range (D + 1)` at `additiveFastDegree d + 1` (`Finset.sum_range_add_sum_Ico` or
`Finset.sum_subset`); `vcomp` unfolds by `MvPowerSeries.coeff_apply`. -/
private theorem finsuppDegree_eq_additiveFastDegree {n : ℕ} (d : Fin n →₀ ℕ) :
    Finsupp.degree d = additiveFastDegree (⇑d) := by
  rw [Finsupp.degree_eq_sum]
  rfl

private theorem coeff_mul_pow_eq_zero_of_additiveFastDegree_lt
    {n : ℕ} (a φ : FastSeries n) (hφ : MvPowerSeries.constantCoeff φ = 0)
    (m : ℕ) {d : Fin n →₀ ℕ} (hd : additiveFastDegree (⇑d) < m) :
    MvPowerSeries.coeff d (a * φ ^ m) = 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' : p.1 + p.2 = d := by simpa using hp
  have hdeg : additiveFastDegree (⇑p.2) ≤ additiveFastDegree (⇑d) := by
    calc
      additiveFastDegree (⇑p.2) = Finsupp.degree p.2 :=
        (finsuppDegree_eq_additiveFastDegree p.2).symm
      _ ≤ Finsupp.degree p.1 + Finsupp.degree p.2 := Nat.le_add_left _ _
      _ = Finsupp.degree d := by rw [← hp', map_add]
      _ = additiveFastDegree (⇑d) := finsuppDegree_eq_additiveFastDegree d
  have hpow : (m : ℕ∞) ≤ (φ ^ m).order :=
    MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero m hφ
  have horder : ((Finsupp.degree p.2 : ℕ) : ℕ∞) < (φ ^ m).order := by
    have hdegree : Finsupp.degree p.2 < m := by
      rw [finsuppDegree_eq_additiveFastDegree]
      exact lt_of_le_of_lt hdeg hd
    exact lt_of_lt_of_le (by exact_mod_cast hdegree) hpow
  rw [MvPowerSeries.coeff_of_lt_order horder, mul_zero]

/-- With zero constant term, any truncation degree at least the fast degree of
a coefficient computes that coefficient of the substitution. -/
theorem coeff_vcomp_of_le {f : StateSeries n} {φ : FastSeries n}
    (hφ : MvPowerSeries.constantCoeff φ = 0) {d : Fin n →₀ ℕ} {D : ℕ}
    (hD : additiveFastDegree (⇑d) ≤ D) :
    MvPowerSeries.coeff d (vcomp f φ) =
      ∑ m ∈ Finset.range (D + 1), MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m) := by
  change (∑ m ∈ Finset.range (additiveFastDegree (⇑d) + 1),
      MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)) = _
  apply Finset.sum_subset
  · exact Finset.range_subset_range.mpr (Nat.succ_le_succ hD)
  · intro m hm hmnot
    have hm' : additiveFastDegree (⇑d) + 1 ≤ m := by
      have : ¬ m < additiveFastDegree (⇑d) + 1 := by simpa using hmnot
      omega
    exact coeff_mul_pow_eq_zero_of_additiveFastDegree_lt
      (PowerSeries.coeff m f) φ hφ m
      (lt_of_lt_of_le (Nat.lt_succ_self _) hm')

end Hilbert16.MixedLayers
