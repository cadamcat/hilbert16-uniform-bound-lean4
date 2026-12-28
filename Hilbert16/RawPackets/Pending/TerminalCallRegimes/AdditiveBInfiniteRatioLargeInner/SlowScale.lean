import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceKernel
/-! # A fixed multiplicative scale for all slow amplitude budgets

Moving the initial physical clock by a fixed factor and dividing the final
action clock by that factor damps every nonzero signed slow exponent.
The scale is chosen once from the independent source room.
Source: 06-additive.tex:129–168; 10-terminal.tex:517–555,973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Signed slow amplitudes for the clocks c*q and Q/c. -/
def multiplicativeSlow (P : SlowProfileList) (c : ℝ) (χ : Space P.count) : Space P.count :=
  fun i => χ i * if P.exponent i < 0 then c ^ (P.exponent i : ℝ) else c ^ (-(P.exponent i : ℝ))

private theorem multiplicativeSlow_factor (P : SlowProfileList) (c : ℝ) (χ : Space P.count) :
    multiplicativeSlow P c χ = fun i => χ i * c ^ (-|(P.exponent i : ℝ)|) := by
  funext i
  unfold multiplicativeSlow
  split_ifs with hi
  · have hh : (P.exponent i : ℝ) < 0 := by exact_mod_cast hi
    rw [abs_of_neg hh, neg_neg]
  · have hh : 0 ≤ (P.exponent i : ℝ) := by exact_mod_cast (not_lt.mp hi)
    rw [abs_of_nonneg hh]

/-- One fixed scale makes every amplitude from the original bounded range
small in both signed slow slots and in the logarithmic parameter.
Source: 10-terminal.tex:517–555,973–1029. -/
theorem multiplicative_control_scale_exists (P : SlowProfileList) (A ε : ℝ)
    (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ c : ℝ, 8 < c ∧
      (∀ χ : Space P.count, ‖χ‖ ≤ A → ‖multiplicativeSlow P c χ‖ < ε) ∧
      ∀ δ : ℝ, |δ| ≤ A → |δ / c| < ε := by
  let F : ℝ → Space P.count := fun c i => A * c ^ (-|(P.exponent i : ℝ)|)
  have hF : Tendsto F atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hr : (P.exponent i : ℝ) ≠ 0 := by exact_mod_cast P.nonzero i
    simpa only [F, mul_zero, Pi.zero_apply] using
      (tendsto_rpow_neg_atTop (abs_pos.mpr hr)).const_mul A
  have hnorm_lim : Tendsto (fun c => ‖F c‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using hF.norm
  have hnorm : ∀ᶠ c in atTop, ‖F c‖ < ε := hnorm_lim.eventually (gt_mem_nhds hε)
  have hdiv : Tendsto (fun c : ℝ => A / c) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul A
  obtain ⟨c, hc, hcF, hcδ⟩ :=
    ((eventually_gt_atTop (8 : ℝ)).and (hnorm.and (hdiv.eventually (gt_mem_nhds hε)))).exists
  have hcpos : 0 < c := (by norm_num : (0 : ℝ) < 8).trans hc
  refine ⟨c, hc, ?_, ?_⟩
  · intro χ hχ
    apply lt_of_le_of_lt ?_ hcF
    rw [multiplicativeSlow_factor]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (F c))).mpr
    intro i
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hcpos (-|(P.exponent i : ℝ)|))]
    calc
      _ ≤ A * c ^ (-|(P.exponent i : ℝ)|) :=
        mul_le_mul_of_nonneg_right ((norm_le_pi_norm χ i).trans hχ) (by positivity)
      _ ≤ |F c i| := le_abs_self _
      _ ≤ ‖F c‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (F c) i
  · intro δ hδ
    rw [abs_div, abs_of_pos hcpos]
    exact (div_le_div_of_nonneg_right hδ hcpos.le).trans_lt hcδ

/-- The old certificate's own amplitude bound supplies a scale satisfying
any newly constructed independent source budget, simultaneously for all
old admitted arguments.
Source: 10-terminal.tex:517–555,973–1029. -/
theorem actual_multiplicative_control_scale {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 8 < c ∧ ∀ x ∈ K.domain,
      ‖multiplicativeSlow S.slow c (C.layout x).2.2.2.1‖ < ε ∧
      |(C.layout x).2.2.1 / c| < ε := by
  obtain ⟨c, hc, hslow, hδ⟩ := multiplicative_control_scale_exists S.slow C.amplitude ε
    C.amplitude_positive.le hε
  refine ⟨c, hc, ?_⟩
  intro x hx
  have had := (C.admitted x).mp hx
  exact ⟨hslow _ had.2.2.2.1.le, hδ _ had.2.2.1.le⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
