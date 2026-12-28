import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOriginal
/-! # Fixed endpoint strips with uniformly small inner amplitudes -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

theorem layerProfiles_norm_le_exponential (E : ChargeList) (A : ℝ) (e : Space E.count)
    (hA : 0 ≤ A) :
    ‖layerProfiles E A 1 e‖ ≤ ‖e‖ * Real.exp (-A) := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))).mpr
  intro j
  have hw : (1 : ℝ) ≤ (E.weight j : ℝ) := by exact_mod_cast E.positive j
  have hexp : Real.exp (-(E.weight j : ℝ) * A * 1) ≤ Real.exp (-A) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    ‖layerProfiles E A 1 e j‖ = ‖e j‖ * Real.exp (-(E.weight j : ℝ) * A * 1) := by
      simp only [layerProfiles, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ ‖e j‖ * Real.exp (-A) := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
    _ ≤ ‖e‖ * Real.exp (-A) := mul_le_mul_of_nonneg_right
      (norm_le_pi_norm e j) (Real.exp_nonneg _)

/-- One fixed fast length makes both inner amplitudes uniformly small
on the original admitted amplitude box. Its choice depends on the desired
positive target radius and does not vary along the sequence.
Source: 07-regular.tex:68–81; 10-terminal.tex:890–945,973–1029. -/
theorem layer_fixed_strips_small_inner_profiles (S : LayerSpec) (M ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (e : Space S.left.count) (d : Space S.right.count),
      ‖e‖ ≤ M → ‖d‖ ≤ M →
        ‖layerProfiles S.left A 1 e‖ < ε ∧ ‖layerProfiles S.right A 1 d‖ < ε := by
  have hdecay : Tendsto (fun A : ℝ => M * Real.exp (-A)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := M)).mul Real.tendsto_exp_neg_atTop_nhds_zero
  obtain ⟨A, hA, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hdecay.eventually (Iio_mem_nhds hε))).exists
  refine ⟨A, hA, fun e d he hd => ⟨?_, ?_⟩⟩
  · exact ((layerProfiles_norm_le_exponential S.left A e hA.le).trans
      (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _))).trans_lt hsmall
  · exact ((layerProfiles_norm_le_exponential S.right A d hA.le).trans
      (mul_le_mul_of_nonneg_right hd (Real.exp_nonneg _))).trans_lt hsmall

end Hilbert16.RawPackets
