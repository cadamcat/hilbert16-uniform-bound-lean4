import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOriginal
/-! # Fixed endpoint strips with uniformly small inner amplitudes -/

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

end Hilbert16.RawPackets
