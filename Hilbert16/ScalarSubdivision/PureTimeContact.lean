import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ContactBins
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
/-! # Contact baselines selected from bounded pure-time arguments -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

def contactScale (b r : ℝ) : ℝ := Real.rpow |b| (-r⁻¹)

theorem contactScale_positive {b : ℝ} (hb : b ≠ 0) (r : ℝ) :
    0 < contactScale b r := Real.rpow_pos_of_pos (abs_pos.mpr hb) _

theorem contactScale_definable {a : ℕ} {B : Set (Space a)} {b : Space a → ℝ}
    (hb : GloballySubanalyticOn B b) (r : ℚ) :
    GloballySubanalyticOn B (fun p => contactScale (b p) (r : ℝ)) := by
  have h := globallySubanalyticOn_rpow_rat (globallySubanalyticOn_abs hb)
    (fun _ _ => abs_nonneg _) (-r⁻¹)
  simpa only [contactScale, Rat.cast_neg, Rat.cast_inv] using h

/-- Normalizing by the contact scale turns the selected pure-time
argument into an exact power of the clock ratio. -/
theorem contactScale_ratio {b τ r : ℝ} (hb : b ≠ 0) (hτ : 0 < τ) (hr : r ≠ 0) :
    τ / contactScale b r = Real.rpow (|b| * Real.rpow τ r) r⁻¹ := by
  simp only [contactScale, Real.rpow_eq_pow]
  rw [Real.mul_rpow (abs_nonneg b) (Real.rpow_nonneg hτ.le r), ← Real.rpow_mul hτ.le,
    mul_inv_cancel₀ hr, Real.rpow_one, Real.rpow_neg (abs_nonneg b),
    div_eq_mul_inv, inv_inv]
  ring

theorem contactScale_ratio_bounds {b τ r δ M : ℝ}
    (hb : b ≠ 0) (hτ : 0 < τ) (hr : r ≠ 0) (hδ : 0 < δ)
    (hbound : δ ≤ |b| * Real.rpow τ r ∧ |b| * Real.rpow τ r ≤ M) :
    τ / contactScale b r ∈ Icc
      (min (Real.rpow δ r⁻¹) (Real.rpow M r⁻¹))
      (max (Real.rpow δ r⁻¹) (Real.rpow M r⁻¹)) := by
  rw [contactScale_ratio hb hτ hr]
  simp only [mem_Icc, Real.rpow_eq_pow]
  have hbound' : δ ≤ |b| * τ ^ r ∧ |b| * τ ^ r ≤ M := hbound
  by_cases he : 0 ≤ r⁻¹
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow hδ.le hbound'.1 he),
      (Real.rpow_le_rpow (hδ.le.trans hbound'.1) hbound'.2 he).trans (le_max_right _ _)⟩
  · have he' : r⁻¹ ≤ 0 := le_of_lt (lt_of_not_ge he)
    exact ⟨(min_le_right _ _).trans
      (Real.rpow_le_rpow_of_nonpos (hδ.trans_le hbound'.1) hbound'.2 he'),
      (Real.rpow_le_rpow_of_nonpos hδ hbound'.1 he').trans (le_max_left _ _)⟩

/-- The bin constants depend on the power and the fixed argument bounds,
and cover every coefficient and clock realizing those bounds.
Source: 09-subdivision.tex:107–146. -/
theorem exists_pureTime_contact_bins {r δ M η : ℝ}
    (hr : r ≠ 0) (hδ : 0 < δ) (hM : 0 < M) (hη : 0 < η) :
    ∃ q : ℕ, ∃ c : Fin q → ℝ, (∀ i, 0 < c i) ∧
      ∀ b τ : ℝ, b ≠ 0 → 0 < τ →
        δ ≤ |b| * Real.rpow τ r → |b| * Real.rpow τ r ≤ M →
        ∃ i, 0 < τ - c i * contactScale b r ∧
          (τ - c i * contactScale b r) / (c i * contactScale b r) < η := by
  have hlo : 0 < min (Real.rpow δ r⁻¹) (Real.rpow M r⁻¹) :=
    lt_min (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hM _)
  obtain ⟨q, c, hc, hcover⟩ := exists_contact_baselines
    (hi := max (Real.rpow δ r⁻¹) (Real.rpow M r⁻¹)) hlo hη
  refine ⟨q, c, hc, fun b τ hb hτ hlow hupp => ?_⟩
  obtain ⟨i, hi⟩ := hcover _ (contactScale_ratio_bounds hb hτ hr hδ ⟨hlow, hupp⟩)
  exact ⟨i, contact_bin_shift (hc i) (contactScale_positive hb r) hi⟩

#print axioms contactScale_definable
#print axioms contactScale_ratio_bounds
#print axioms exists_pureTime_contact_bins

end Hilbert16.ScalarSubdivision
