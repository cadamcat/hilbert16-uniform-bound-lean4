import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastNormDefs
/-!
# Geometric sum over fast exponents
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

private theorem tsum_pow_sum_fin (n : ℕ) (r : ℝ≥0∞) :
    ∑' μ : Fin n → ℕ, r ^ (∑ i, μ i) = (∑' k : ℕ, r ^ k) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).tsum_eq, ENNReal.tsum_prod']
      have hcons (a : ℕ) (b : Fin n → ℕ) :
          r ^ (∑ i : Fin (n + 1), Fin.cons a b i) = r ^ a * r ^ (∑ i : Fin n, b i) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [pow_add]
      simp_rw [Fin.consEquiv_apply, hcons]
      simp_rw [ENNReal.tsum_mul_left, ih]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      rw [pow_succ]
      exact mul_comm _ _

/- Proof sketch. Transport along `Finsupp.equivFunOnFinite` (`Equiv.tsum_eq`) to `∑' μ : Fin n → ℕ, w ^ (∑ i, μ i) = ∑' μ, ∏ i, w ^ μ i`; induction on `n` with `Fin.consEquiv`/`Fin.consInduction` (or `Equiv.piFinSucc`), `ENNReal.tsum_prod`, `ENNReal.tsum_mul_left/right`, `Fin.sum_univ_succ`, `pow_add`, and the one-variable `ENNReal.tsum_geometric : ∑' k, r ^ k = (1 - r)⁻¹`. -/
/-- The total weight of all fast exponents is a product of geometric series. -/
theorem tsum_expWeight (w : ℝ≥0) (hw : w < 1) :
    ∑' d : Fin n →₀ ℕ, expWeight w d = ((1 - (w : ℝ≥0∞))⁻¹) ^ n := by
  rw [← (Finsupp.equivFunOnFinite).symm.tsum_eq (fun d => expWeight w d)]
  simp only [expWeight, additiveFastDegree, Finsupp.coe_equivFunOnFinite_symm]
  rw [tsum_pow_sum_fin, ENNReal.tsum_geometric]

end Hilbert16.MixedLayers
