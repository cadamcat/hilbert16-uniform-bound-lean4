import Hilbert16.PackageProofs.CommonSafeColumns.Detuning
noncomputable section

namespace Hilbert16.PackageProofs.SafeCollarWindows

open Set Filter
open scoped Topology

/-- An active exceptional constant controls the owning logarithm. -/
theorem exceptional_controls_owner {f D K F₀ : ℝ} (hf1 : 1 ≤ f) (hF₀ : F₀ ≤ f)
    (hF₀7 : ∀ y, F₀ ≤ y → y ^ 7 ≤ Real.exp (y / 2)) (hK : K + 3 ≤ 7)
    (hD : Real.exp f / Real.rpow f (K + 3) < D) :
    Real.exp (f / 2) < D ∧ Real.exp f ≤ D ^ 2 ∧ f ≤ 2 * D := by
  have hrpos : 0 < Real.rpow f (K + 3) := Real.rpow_pos_of_pos (by linarith) _
  have hr7 : Real.rpow f (K + 3) ≤ f ^ 7 := by
    have := Real.rpow_le_rpow_of_exponent_le hf1 hK
    simpa [Real.rpow_natCast] using this
  have hDpos : 0 < D := lt_of_le_of_lt (div_nonneg (Real.exp_pos f).le hrpos.le) hD
  have h1 : Real.exp f < D * Real.exp (f / 2) := by
    rw [div_lt_iff₀ hrpos] at hD
    calc Real.exp f < D * Real.rpow f (K + 3) := hD
      _ ≤ D * f ^ 7 := mul_le_mul_of_nonneg_left hr7 hDpos.le
      _ ≤ D * Real.exp (f / 2) := mul_le_mul_of_nonneg_left (hF₀7 f hF₀) hDpos.le
  have hsplit : Real.exp f = Real.exp (f / 2) * Real.exp (f / 2) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (f / 2) < D := by
    rw [hsplit] at h1
    exact lt_of_mul_lt_mul_right h1 (Real.exp_pos _).le
  refine ⟨h2, ?_, ?_⟩
  · rw [hsplit, sq]
    exact mul_le_mul h2.le h2.le (Real.exp_pos _).le hDpos.le
  · have h3 : f / 2 < Real.log D := by
      rw [Real.lt_log_iff_exp_lt hDpos]; exact h2
    have h4 := Real.log_le_sub_one_of_pos hDpos
    linarith

/-- A fast owning sweep forces a large owning logarithm. -/
theorem owner_large_of_speed {f Λ v G R F₀ : ℝ} {P : ℕ} (hG : 0 < G) (hf1 : 1 < f)
    (hR : G ^ 2 * Real.exp F₀ * F₀ ^ (P + 1) < R) (hv : R ≤ v)
    (hslope : v ≤ G * Real.exp f * Λ)
    (hΛ : Λ ≤ G * f * (1 + Real.log f) ^ P) : F₀ ≤ f := by
  by_contra hlt
  rw [not_le] at hlt
  have hlog : 1 + Real.log f ≤ f := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < f); linarith
  have hlog0 : 0 ≤ 1 + Real.log f := by
    have := Real.log_nonneg hf1.le; linarith
  have hΛ' : Λ ≤ G * f ^ (P + 1) := by
    calc Λ ≤ G * f * (1 + Real.log f) ^ P := hΛ
      _ ≤ G * f * f ^ P := by gcongr
      _ = G * f ^ (P + 1) := by ring
  have hpow : f ^ (P + 1) ≤ F₀ ^ (P + 1) := pow_le_pow_left₀ (by linarith) hlt.le _
  have hexp : Real.exp f ≤ Real.exp F₀ := Real.exp_le_exp.mpr hlt.le
  have : v ≤ G ^ 2 * Real.exp F₀ * F₀ ^ (P + 1) := by
    calc v ≤ G * Real.exp f * Λ := hslope
      _ ≤ G * Real.exp f * (G * f ^ (P + 1)) := by gcongr
      _ = G ^ 2 * Real.exp f * f ^ (P + 1) := by ring
      _ ≤ G ^ 2 * Real.exp F₀ * F₀ ^ (P + 1) := by gcongr
  linarith

/-- Polynomial times `e^{-D}` becomes arbitrarily small. -/
theorem eventually_const_mul_pow_mul_exp_neg_le (K ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ D in atTop, K * (D ^ n * Real.exp (-D)) ≤ ε := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul K
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds hε)

end Hilbert16.PackageProofs.SafeCollarWindows
