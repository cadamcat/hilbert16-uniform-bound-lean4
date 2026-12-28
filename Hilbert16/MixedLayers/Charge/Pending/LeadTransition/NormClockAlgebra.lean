import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.ClockDecomposition
/-! # Modulus estimates for an affine clock with a leading scale -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

/-- The later modulus hierarchy controls the complete affine tail by its coefficient mass. -/
theorem affine_clock_norm_error {m : ℕ} (j : Fin m) (c : Fin m → ℝ)
    (Z : Fin m → ℂ) (L : ℂ) (ρ M : ℝ) (hρ : 0 ≤ ρ)
    (hzero : ∀ l, l < j → c l = 0)
    (hlater : ∀ l, j < l → ‖Z l‖ ≤ ρ * ‖Z j‖)
    (hord : ‖L - ∑ l, (c l : ℂ) * Z l‖ ≤ M) :
    ‖L - (c j : ℂ) * Z j‖ ≤ M + ρ * (∑ l, |c l|) * ‖Z j‖ := by
  classical
  let d := fun l => if l = j then (0 : ℂ) else (c l : ℂ) * Z l
  have hsplit : (∑ l, (c l : ℂ) * Z l) = (c j : ℂ) * Z j + ∑ l, d l := by
    have heq (l : Fin m) : (c l : ℂ) * Z l =
        (if l = j then (c j : ℂ) * Z j else 0) + d l := by
      by_cases h : l = j <;> simp [d, h]
    rw [Finset.sum_congr rfl (fun l _ => heq l)]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hterm (l : Fin m) : ‖d l‖ ≤ (ρ * ‖Z j‖) * |c l| := by
    rcases lt_trichotomy l j with hl | rfl | hl
    · simp [d, ne_of_lt hl, hzero l hl]
    · simp only [d, ite_true, norm_zero]
      exact mul_nonneg (mul_nonneg hρ (norm_nonneg _)) (abs_nonneg _)
    · simp only [d, if_neg (ne_of_gt hl), norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hlater l hl) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have htail : ‖∑ l, d l‖ ≤ ρ * (∑ l, |c l|) * ‖Z j‖ := by
    calc
      _ ≤ ∑ l, ‖d l‖ := norm_sum_le _ _
      _ ≤ ∑ l, (ρ * ‖Z j‖) * |c l| := Finset.sum_le_sum (fun l _ => hterm l)
      _ = _ := by rw [← Finset.mul_sum]; ring
  have heq : L - (c j : ℂ) * Z j =
      (L - ∑ l, (c l : ℂ) * Z l) + ∑ l, d l := by rw [hsplit]; ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hord htail)

/-- Every fixed coefficient mass is paid by a fixed logarithmic gap. -/
theorem exists_clock_modulus_gap (M η : ℝ) (hη : 0 < η) :
    ∃ gap : ℝ, 0 ≤ gap ∧ Real.exp (2 - gap) * M ≤ η := by
  have hlim : Tendsto (fun gap : ℝ => Real.exp (2 - gap) * M) atTop (𝓝 0) := by
    simp_rw [Real.exp_sub]
    simpa only [div_eq_mul_inv, ← Real.exp_neg, mul_zero, zero_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp 2)).mul_const M
  obtain ⟨g, hg⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 η hη)
  exact ⟨max 0 g, le_max_left _ _, (hg _ (le_max_right _ _)).le⟩

/-- A quarter-size affine error leaves a positive leading clock and a strict detuning ratio. -/
theorem clock_ratio_of_norm_errors {L W Z : ℂ} {α δ c : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hZ : 0 < ‖Z‖)
    (hL : ‖L - (α : ℂ) * Z‖ ≤ α / 4 * ‖Z‖)
    (hH : ‖W - (c : ℂ) * L‖ ≤ δ * α / 4 * ‖Z‖) :
    α / 2 * ‖Z‖ ≤ ‖L‖ ∧ ‖L‖ ≤ (5 * α / 4) * ‖Z‖ ∧
      ‖W - (c : ℂ) * L‖ ≤ δ / 2 * ‖L‖ ∧ ‖W / L - (c : ℂ)‖ < δ := by
  have hmain : ‖(α : ℂ) * Z‖ = α * ‖Z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
  have hlow : α / 2 * ‖Z‖ ≤ ‖L‖ := by
    have htriangle := norm_sub_le L (L - (α : ℂ) * Z)
    simp only [sub_sub_cancel] at htriangle
    rw [hmain] at htriangle
    nlinarith
  have hLp : 0 < ‖L‖ := (mul_pos (by linarith) hZ).trans_le hlow
  have hupp : ‖L‖ ≤ (5 * α / 4) * ‖Z‖ := by
    have htriangle := norm_add_le (L - (α : ℂ) * Z) ((α : ℂ) * Z)
    simp only [sub_add_cancel] at htriangle
    rw [hmain] at htriangle
    nlinarith
  have hdet : ‖W - (c : ℂ) * L‖ ≤ δ / 2 * ‖L‖ := by
    have hmul := mul_le_mul_of_nonneg_left hlow (show 0 ≤ δ / 2 by positivity)
    nlinarith
  refine ⟨hlow, hupp, hdet, ?_⟩
  have hLn : L ≠ 0 := norm_pos_iff.mp hLp
  have heq : W / L - (c : ℂ) = (W - (c : ℂ) * L) / L := by
    field_simp
  rw [heq, norm_div]
  apply (div_lt_iff₀ hLp).mpr
  have hstrict := mul_pos (show 0 < δ / 2 by positivity) hLp
  nlinarith

end Hilbert16.MixedLayers.ChargeLeadTransition
