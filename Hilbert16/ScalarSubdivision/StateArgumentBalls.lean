import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Real coordinate bounds in complex state-argument balls -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem stateProfileArguments_ball_iff {n r : ℕ} (y y₀ : Space n)
    (X : Space r) (z z₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    complexify (stateProfileArguments y X z) ∈
        Metric.ball (complexify (stateProfileArguments y₀ (0 : Space r) z₀)) δ ↔
      dist y y₀ < δ ∧ ‖X‖ < δ ∧ |z - z₀| < δ := by
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rw [dist_eq_norm]
      apply (pi_norm_lt_iff hδ).mpr
      intro k
      simpa only [Pi.sub_apply, complexify, stateProfileArguments, Fin.append_left,
        ← Complex.ofReal_sub, Complex.norm_real] using h (Fin.castAdd 1 (Fin.castAdd r k))
    · apply (pi_norm_lt_iff hδ).mpr
      intro k
      simpa only [Pi.sub_apply, complexify, stateProfileArguments, Fin.append_left,
        Fin.append_right, Pi.zero_apply, Complex.ofReal_zero, sub_zero, Complex.norm_real] using
        h (Fin.castAdd 1 (Fin.natAdd n k))
    · simpa only [Pi.sub_apply, complexify, stateProfileArguments, Fin.append_right,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h (Fin.natAdd (n + r) 0)
  · rintro ⟨hy, hX, hz⟩ k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · have hk := (norm_le_pi_norm (y - y₀) k).trans_lt (by simpa only [dist_eq_norm] using hy)
        simpa only [Pi.sub_apply, complexify, stateProfileArguments, Fin.append_left,
          ← Complex.ofReal_sub, Complex.norm_real] using hk
      · have hk := (norm_le_pi_norm X k).trans_lt hX
        simpa only [Pi.sub_apply, complexify, stateProfileArguments, Fin.append_left,
          Fin.append_right, Pi.zero_apply, Complex.ofReal_zero, sub_zero, Complex.norm_real] using hk
    · simpa only [Pi.sub_apply, complexify, stateProfileArguments, Fin.append_right,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hz

#print axioms stateProfileArguments_ball_iff

end Hilbert16.ScalarSubdivision
