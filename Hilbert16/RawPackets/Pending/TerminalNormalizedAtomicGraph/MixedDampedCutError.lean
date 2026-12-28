import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
/-! # Uniform two-ended errors at a reciprocal-clock cut -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def mixedDampedCutError (r D σ A : ℝ) : ℝ :=
  r*Real.exp (-A/2)+D*(Real.exp (-σ*A/2)+Real.exp (-σ*A))

def mixedDampedClockError (r D σ L W : ℝ) : ℝ :=
  r*Real.exp (-W/4)+D*(Real.exp (-σ*L/4)+Real.exp (-σ*L/2))

theorem mixedDampedCutError_nonneg (r D σ A : ℝ) (hr : 0 ≤ r) (hD : 0 ≤ D) :
    0 ≤ mixedDampedCutError r D σ A := by
  unfold mixedDampedCutError
  positivity

theorem mixedDampedClockError_nonneg (r D σ L W : ℝ) (hr : 0 ≤ r) (hD : 0 ≤ D) :
    0 ≤ mixedDampedClockError r D σ L W := by
  unfold mixedDampedClockError
  positivity

/-- Both cut-state estimates split into a fixed-cut error and an error
vanishing with the original clocks. The split is uniform over all ratios.
Source: 08-mixed.tex:3–39; 10-terminal.tex:973–1029. -/
theorem mixed_damped_cut_error_bounds (z : ℝ → ℝ) (r D σ A L W : ℝ)
    (hr : 0 ≤ r) (hD : 0 ≤ D) (hσ : 0 < σ) (hA : 0 ≤ A) (hL : 0 < L) (hW : 0 < W)
    (hs : mixedReciprocalCut A L W ≤ 1/2)
    (hdecay : ∀ t ∈ Icc (0 : ℝ) 1, |z t| ≤ r*Real.exp (-W*(t/2))+
      D*(Real.exp (-σ*L*(t/2))+Real.exp (-σ*L*(1-t)))) :
    |z (mixedReciprocalCut A L W)| ≤
      mixedDampedCutError r D σ A+mixedDampedClockError r D σ L W ∧
    |z (1-mixedReciprocalCut A L W)| ≤
      mixedDampedCutError r D σ A+mixedDampedClockError r D σ L W := by
  let s := mixedReciprocalCut A L W
  obtain ⟨hs₀,hsL,hsW⟩ := mixedReciprocalCut_bounds A L W hA hL hW
  have hs₁ : s ∈ Icc (0 : ℝ) 1 := ⟨hs₀,by linarith⟩
  have hs₂ : 1-s ∈ Icc (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
  have hσL : 0 ≤ σ*L := mul_nonneg hσ.le hL.le
  have hfirst₁ : Real.exp (-W*(s/2)) ≤ Real.exp (-A/2) := by
    apply Real.exp_le_exp.mpr
    dsimp only [s]
    linarith only [hsW]
  have hfirst₂ : Real.exp (-σ*L*(s/2)) ≤ Real.exp (-σ*A/2) := by
    apply Real.exp_le_exp.mpr
    dsimp only [s]
    nlinarith only [mul_le_mul_of_nonneg_left hsL hσ.le]
  have hfirst₃ : Real.exp (-σ*L*(1-s)) ≤ Real.exp (-σ*L/2) := by
    apply Real.exp_le_exp.mpr
    dsimp only [s]
    nlinarith only [mul_le_mul_of_nonneg_left hs hσL]
  have hlast₁ : Real.exp (-W*((1-s)/2)) ≤ Real.exp (-W/4) := by
    apply Real.exp_le_exp.mpr
    dsimp only [s]
    nlinarith only [mul_le_mul_of_nonneg_left hs hW.le]
  have hlast₂ : Real.exp (-σ*L*((1-s)/2)) ≤ Real.exp (-σ*L/4) := by
    apply Real.exp_le_exp.mpr
    dsimp only [s]
    nlinarith only [mul_le_mul_of_nonneg_left hs hσL]
  have hlast₃ : Real.exp (-σ*L*(1-(1-s))) ≤ Real.exp (-σ*A) := by
    apply Real.exp_le_exp.mpr
    dsimp only [s]
    nlinarith only [mul_le_mul_of_nonneg_left hsL hσ.le]
  constructor
  · have hb := (hdecay s hs₁).trans (add_le_add (mul_le_mul_of_nonneg_left hfirst₁ hr)
      (mul_le_mul_of_nonneg_left (add_le_add hfirst₂ hfirst₃) hD))
    dsimp only [mixedDampedCutError,mixedDampedClockError]
    nlinarith only [hb,mul_nonneg hr (Real.exp_nonneg (-W/4)),
      mul_nonneg hD (Real.exp_nonneg (-σ*L/4)),mul_nonneg hD (Real.exp_nonneg (-σ*A))]
  · have hb := (hdecay (1-s) hs₂).trans (add_le_add (mul_le_mul_of_nonneg_left hlast₁ hr)
      (mul_le_mul_of_nonneg_left (add_le_add hlast₂ hlast₃) hD))
    dsimp only [mixedDampedCutError,mixedDampedClockError]
    nlinarith only [hb,mul_nonneg hr (Real.exp_nonneg (-A/2)),
      mul_nonneg hD (Real.exp_nonneg (-σ*A/2)),mul_nonneg hD (Real.exp_nonneg (-σ*L/2))]

theorem mixed_damped_exponential_clock_limit {α : Type*} {f : Filter α}
    (k : ℝ) (hk : 0 < k) (L : α → ℝ) (hL : Tendsto L f atTop) :
    Tendsto (fun n => Real.exp (-k*L n)) f (𝓝 0) := by
  simpa only [Function.comp_def,neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hL.const_mul_atTop hk)

theorem mixedDampedCutError_tendsto (r D σ : ℝ) (hσ : 0 < σ) :
    Tendsto (mixedDampedCutError r D σ) atTop (𝓝 0) := by
  change Tendsto (fun A => mixedDampedCutError r D σ A) atTop (𝓝 0)
  have h₁ := mixed_damped_exponential_clock_limit (1/2 : ℝ) (by norm_num) id tendsto_id
  have h₂ := mixed_damped_exponential_clock_limit (σ/2) (half_pos hσ) id tendsto_id
  have h₃ := mixed_damped_exponential_clock_limit σ hσ id tendsto_id
  simpa only [mixedDampedCutError,id_eq,div_mul_eq_mul_div,one_mul,mul_zero,add_zero,
    neg_div,neg_mul] using
    (tendsto_const_nhds (x := r)).mul h₁ |>.add ((tendsto_const_nhds (x := D)).mul (h₂.add h₃))

theorem mixedDampedClockError_tendsto (r D σ : ℝ) (hσ : 0 < σ) (L W : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) (hW : Tendsto W atTop atTop) :
    Tendsto (fun n => mixedDampedClockError r D σ (L n) (W n)) atTop (𝓝 0) := by
  have h₁ := mixed_damped_exponential_clock_limit (1/4 : ℝ) (by norm_num) W hW
  have h₂ := mixed_damped_exponential_clock_limit (σ/4) (by linarith) L hL
  have h₃ := mixed_damped_exponential_clock_limit (σ/2) (half_pos hσ) L hL
  simpa only [mixedDampedClockError,div_mul_eq_mul_div,one_mul,mul_zero,add_zero,
    neg_div,neg_mul] using
    (tendsto_const_nhds (x := r)).mul h₁ |>.add ((tendsto_const_nhds (x := D)).mul (h₂.add h₃))

end Hilbert16.RawPackets
