import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
/-! # Norm bounds for convergent charge series -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint

/-- A monomial is bounded by the power of a common radius on its variables:
`‖ζ^κ‖ ≤ R^|κ|` when every `‖ζ i‖ ≤ R`. -/
private lemma chargeMonomial_norm_le {r : ℕ} (R : ℝ) (ζ : Fin r → ℂ) (hζ : ∀ i, ‖ζ i‖ ≤ R)
    (κ : Fin r → ℕ) : ‖chargeMonomial ζ κ‖ ≤ R ^ (∑ i, κ i) := by
  rw [chargeMonomial, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  simp only [norm_pow]
  gcongr with i
  exact hζ i

/-- Take `C := max 1 (sum' kappa, (1/2 : Real) ^ (sum i, kappa i))`.
This sum is finite by `summable_half_pow_sum r`. Each monomial has norm
at most `R ^ (sum i, kappa i)`, by the product norm bound. Combining this
with the coefficient hypothesis gives the summable majorant
`M * (1/2) ^ (sum i, kappa i)`. Comparison proves absolute summability;
the norm of the sum is at most the sum of the majorant, hence `C * M`.
No evaluation of the geometric sum is needed.
Source: `06-additive.tex:1209–1300`; `07-regular.tex:459–509`. -/
theorem exists_chargeSeries_norm_bound (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R M : ℝ) (coeff : (Fin r → ℕ) → ℂ) (ζ : Fin r → ℂ),
      0 < R → 0 ≤ M →
      (∀ κ, ‖coeff κ‖ ≤ M / (2 * R) ^ (∑ i, κ i)) →
      (∀ i, ‖ζ i‖ ≤ R) →
      ‖chargeSeries coeff ζ‖ ≤ C * M := by
  refine ⟨max 1 (∑' κ : Fin r → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i)), le_max_left _ _, ?_⟩
  intro R M coeff ζ hR hM hcoeff hζ
  -- Summable geometric majorant `M * (1/2)^|κ|` with sum `M * S`.
  have hg : HasSum (fun κ : Fin r → ℕ => M * (1 / 2 : ℝ) ^ (∑ i, κ i))
      (M * ∑' κ : Fin r → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i)) :=
    (summable_half_pow_sum r).hasSum.mul_left M
  -- Termwise bound: `‖coeff κ‖ * ‖ζ^κ‖ ≤ (M / (2R)^|κ|) * R^|κ| = M * (1/2)^|κ|`.
  have hbound : ∀ κ : Fin r → ℕ,
      ‖coeff κ * chargeMonomial ζ κ‖ ≤ M * (1 / 2 : ℝ) ^ (∑ i, κ i) := by
    intro κ
    have hR0 : R ≠ 0 := hR.ne'
    have h2R : (0 : ℝ) ≤ 2 * R := by linarith
    rw [norm_mul]
    calc ‖coeff κ‖ * ‖chargeMonomial ζ κ‖
        ≤ (M / (2 * R) ^ (∑ i, κ i)) * R ^ (∑ i, κ i) :=
          mul_le_mul (hcoeff κ) (chargeMonomial_norm_le R ζ hζ κ) (norm_nonneg _)
            (div_nonneg hM (pow_nonneg h2R _))
      _ = M * (1 / 2 : ℝ) ^ (∑ i, κ i) := by
          rw [mul_pow, one_div_pow]
          field_simp
  have htsum := tsum_of_norm_bounded (f := fun κ : Fin r → ℕ => coeff κ * chargeMonomial ζ κ)
    hg hbound
  unfold chargeSeries
  refine le_trans htsum ?_
  calc M * ∑' κ : Fin r → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i)
      = (∑' κ : Fin r → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i)) * M := mul_comm _ _
    _ ≤ max 1 (∑' κ : Fin r → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i)) * M :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hM

end Hilbert16.AdditiveA
