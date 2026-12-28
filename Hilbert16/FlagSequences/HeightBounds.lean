import Hilbert16.FlagSequences.FlagOperations
/-!
# Logarithmic residual chains of finite height

An upper bound by a finite exponential iterate loses one height under a
logarithmic residual step. A residual bounded by a logarithm has negligible
logarithm relative to its reference scale.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- An eventual upper bound by a constant times one finite exponential iterate. -/
def HeightBound (f T : ℕ → ℝ) (N : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop, f q ≤ C * (Real.exp^[N]) (T q)

/-- The logarithm of one divergent scale is negligible relative to another. -/
def SmallLog (f T : ℕ → ℝ) : Prop :=
  Tendsto (fun q => Real.log (f q) / Real.log (T q)) atTop (𝓝 0)

/-- Fixed finite-height bounds persist under subsequence selection. -/
theorem HeightBound.subsequence {f T : ℕ → ℝ} {N : ℕ} (h : HeightBound f T N)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) : HeightBound (f ∘ φ) (T ∘ φ) N := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, hφ.tendsto_atTop.eventually h⟩

/-- Negligible logarithmic ratios persist under subsequence selection. -/
theorem SmallLog.subsequence {f T : ℕ → ℝ} (h : SmallLog f T)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) : SmallLog (f ∘ φ) (T ∘ φ) :=
  h.comp hφ.tendsto_atTop

/-- Exponential iterates above a divergent input are themselves divergent. -/
theorem tendsto_exp_iterate {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (N : ℕ) :
    Tendsto (fun q => (Real.exp^[N]) (T q)) atTop atTop := by
  induction N with
  | zero => exact hT
  | succ N ih => simpa only [Function.iterate_succ_apply', Function.comp_def] using
      Real.tendsto_exp_atTop.comp ih

/-- A logarithmic residual step lowers a positive finite exponential height. -/
theorem HeightBound.log_step {f T R : ℕ → ℝ} {N : ℕ}
    (hf : ∀ q, 0 < f q) (hT : Tendsto T atTop atTop)
    (h : HeightBound f T (N + 1))
    (hR : ∃ D : ℝ, 0 < D ∧ ∀ᶠ q in atTop, R q ≤ D * Real.log (f q)) :
    HeightBound R T N := by
  obtain ⟨C, hC, hfC⟩ := h
  obtain ⟨D, hD, hRD⟩ := hR
  refine ⟨2 * D, by positivity, ?_⟩
  filter_upwards [hfC, hRD, (tendsto_exp_iterate hT N).eventually_ge_atTop (Real.log C)]
    with q hq hRq hlarge
  have hlog := Real.log_le_log (hf q) hq
  rw [Function.iterate_succ_apply', Real.log_mul (ne_of_gt hC) (Real.exp_ne_zero _),
    Real.log_exp] at hlog
  nlinarith

/-- The final height-zero step gives a residual bounded by a logarithm. -/
theorem HeightBound.log_step_zero {f T R : ℕ → ℝ}
    (hf : ∀ q, 0 < f q) (hT : Tendsto T atTop atTop)
    (h : HeightBound f T 0)
    (hR : ∃ D : ℝ, 0 < D ∧ ∀ᶠ q in atTop, R q ≤ D * Real.log (f q)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop, R q ≤ C * Real.log (T q) := by
  obtain ⟨C, hC, hfC⟩ := h
  obtain ⟨D, hD, hRD⟩ := hR
  refine ⟨2 * D, by positivity, ?_⟩
  have hlogT := Real.tendsto_log_atTop.comp hT
  filter_upwards [hfC, hRD, hT.eventually_gt_atTop 0,
    hlogT.eventually_ge_atTop (Real.log C)] with q hq hRq hTq hlarge
  change Real.log C ≤ Real.log (T q) at hlarge
  have hlog := Real.log_le_log (hf q) hq
  simp only [Function.iterate_zero, id_eq] at hlog
  rw [Real.log_mul (ne_of_gt hC) (ne_of_gt hTq)] at hlog
  nlinarith

/-- A positive divergent residual bounded by a reference logarithm has a
negligible logarithmic ratio to that reference. -/
theorem smallLog_of_log_bound {R T : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (hT : Tendsto T atTop atTop)
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop, R q ≤ C * Real.log (T q)) :
    SmallLog R T := by
  obtain ⟨C, hC, hbound⟩ := hbound
  have hlogT := Real.tendsto_log_atTop.comp hT
  have hconst : Tendsto (fun q => Real.log C / Real.log (T q)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hlogT).const_mul (Real.log C)
  have hloglog : Tendsto (fun q => Real.log (Real.log (T q)) / Real.log (T q))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlogT
  have hupper : Tendsto (fun q => (Real.log C + Real.log (Real.log (T q))) / Real.log (T q))
      atTop (𝓝 0) := by
    simpa only [add_div, add_zero] using hconst.add hloglog
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [hR.eventually_ge_atTop 1, hlogT.eventually_gt_atTop 0] with q hRq hTq
    exact div_nonneg (Real.log_nonneg hRq) hTq.le
  · filter_upwards [hbound, hR.eventually_gt_atTop 0, hlogT.eventually_gt_atTop 0]
      with q hq hRq hTq
    change 0 < Real.log (T q) at hTq
    have hlog := Real.log_le_log hRq hq
    rw [Real.log_mul (ne_of_gt hC) (ne_of_gt hTq)] at hlog
    exact div_le_div_of_nonneg_right hlog hTq.le

/-- Passing to an eventually smaller divergent scale preserves a negligible
logarithmic ratio. -/
theorem SmallLog.mono {f R T : ℕ → ℝ} (h : SmallLog f T)
    (hR : Tendsto R atTop atTop) (hT : Tendsto T atTop atTop)
    (hle : ∀ᶠ q in atTop, R q ≤ f q) : SmallLog R T := by
  have hlogT := Real.tendsto_log_atTop.comp hT
  apply squeeze_zero' ?_ ?_ h
  · filter_upwards [hR.eventually_ge_atTop 1, hlogT.eventually_gt_atTop 0] with q hRq hTq
    exact div_nonneg (Real.log_nonneg hRq) hTq.le
  · filter_upwards [hle, hR.eventually_gt_atTop 0, hlogT.eventually_gt_atTop 0]
      with q hq hRq hTq
    exact div_le_div_of_nonneg_right (Real.log_le_log hRq hq) hTq.le

/-- Any further logarithmic residual step preserves already negligible
logarithmic ratios to a larger reference. -/
theorem SmallLog.log_residual {f R T : ℕ → ℝ} (h : SmallLog f T)
    (hf : ∀ q, 0 < f q) (hfd : Tendsto f atTop atTop)
    (hR : Tendsto R atTop atTop) (hT : Tendsto T atTop atTop)
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop, R q ≤ C * Real.log (f q)) :
    SmallLog R T := by
  obtain ⟨C, hC, hbound⟩ := hbound
  have hratio : Tendsto (fun q => C * Real.log (f q) / f q) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero, mul_div_assoc] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hfd).const_mul C
  apply h.mono hR hT
  filter_upwards [hbound, hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with q hq hratioq
  have hlt : C * Real.log (f q) < f q := by
    simpa only [one_mul] using (div_lt_iff₀ (hf q)).mp hratioq
  exact hq.trans hlt.le

#print axioms HeightBound.log_step
#print axioms HeightBound.log_step_zero
#print axioms smallLog_of_log_bound

end Hilbert16.FlagSequences
