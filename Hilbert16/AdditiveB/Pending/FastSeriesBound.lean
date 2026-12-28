import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.PrimitiveModels
/-! # Fixed-side fast series with summable majorants -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `‖fastMonomial v ν‖ = ∏ |v i|^{ν i} ≤ ‖v‖^{∑ ν i} ≤ ρ^{∑ ν i}`
(`norm_le_pi_norm`, `Finset.prod_le_prod`, `pow_le_pow_left`, `Finset.prod_pow_eq_pow_sum`).
So `‖f ν * fastMonomial v ν‖ ≤ ρ^{∑ ν i} * M ν` (`M ν ≥ ‖f ν‖ ≥ 0`). Summability by
`Summable.of_norm_bounded`; the bound by `norm_tsum_le_tsum_norm` and `tsum_le_tsum`. -/
private theorem norm_fastMonomial_le {k : ℕ} (v : ComplexSpace k) (ν : Fin k → ℕ) {ρ : ℝ}
    (hv : ∀ i, ‖v i‖ ≤ ρ) :
    ‖fastMonomial v ν‖ ≤ ρ ^ (∑ i, ν i) := by
  unfold fastMonomial
  calc
    ‖∏ i, v i ^ ν i‖ ≤ ∏ i, ‖v i ^ ν i‖ := Finset.norm_prod_le _ _
    _ = ∏ i, ‖v i‖ ^ ν i := by simp
    _ ≤ ∏ i, ρ ^ ν i := by
      refine Finset.prod_le_prod₀ (fun i hi => pow_nonneg (norm_nonneg _) _) ?_
      intro i hi
      exact pow_le_pow_left₀ (norm_nonneg _) (hv i) _
    _ = ρ ^ ∑ i, ν i := by rw [Finset.prod_pow_eq_pow_sum]

/-- A fixed-side fast series whose coefficients are dominated by a majorant summable on the
fast radius converges absolutely inside it, with the majorant sum as bound.
Source: `06-additive.tex:381–389`. -/
theorem fastSeries_bound {k : ℕ} (f : (Fin k → ℕ) → ℂ) (M : (Fin k → ℕ) → ℝ) (ρ : ℝ)
    (hM : ∀ ν, ‖f ν‖ ≤ M ν) (hs : Summable (fun ν => ρ ^ (∑ i, ν i) * M ν))
    (v : ComplexSpace k) (hv : ‖v‖ < ρ) :
    Summable (fun ν => f ν * fastMonomial v ν) ∧
      ‖∑' ν, f ν * fastMonomial v ν‖ ≤ ∑' ν, ρ ^ (∑ i, ν i) * M ν := by
  have hbound : ∀ ν, ‖f ν * fastMonomial v ν‖ ≤ ρ ^ (∑ i, ν i) * M ν := fun ν => by
    rw [norm_mul]
    have h1 : ‖f ν‖ ≤ M ν := hM ν
    have h2 : ‖fastMonomial v ν‖ ≤ ρ ^ (∑ i, ν i) :=
      norm_fastMonomial_le v ν fun i => (norm_le_pi_norm v i).trans hv.le
    have hprod := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    exact hprod.trans_eq (mul_comm _ _)
  exact ⟨Summable.of_norm_bounded hs hbound, tsum_of_norm_bounded hs.hasSum hbound⟩

end Hilbert16.AdditiveB
