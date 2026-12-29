import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Hilbert16.Separation.RootLogarithms
import Hilbert16.Separation.JoinEnvelope
/-!
# Cutoff Envelope

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction

section

end

section

/-- An exponential divided by a fixed polynomial eventually dominates
every fixed affine function, with a numerical threshold. -/
theorem exists_exp_div_pow_ge_affine (a d L B : ℝ) (P : ℕ)
    (ha : 0 < a) (hd : 0 < d) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ f : ℝ, T ≤ f →
      L * f + B ≤ a * Real.exp f / (d * (1 + f) ^ P) := by
  let M := |L| + |B| + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  let D := d * (2 : ℝ) ^ P * M
  have hD : 0 < D := mul_pos (mul_pos hd (pow_pos (by norm_num) _)) hM
  have hpoly := ((isLittleO_pow_exp_pos_mul_atTop (P + 1) zero_lt_one).const_mul_left D).bound ha
  obtain ⟨T, hT⟩ := eventually_atTop.mp hpoly
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro f hf
  have hf1 : 1 ≤ f := (le_max_left _ _).trans hf
  have hf0 : 0 ≤ f := zero_le_one.trans hf1
  have hb := hT f ((le_max_right _ _).trans hf)
  rw [Real.norm_of_nonneg (mul_nonneg hD.le (pow_nonneg hf0 _)),
    Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at hb
  have hpow : (1 + f) ^ P ≤ (2 : ℝ) ^ P * f ^ P := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hlinear : L * f + B ≤ M * f := by
    have hL := mul_le_mul_of_nonneg_right (le_abs_self L) hf0
    have hB := mul_le_mul_of_nonneg_left hf1 (abs_nonneg B)
    dsimp only [M]
    nlinarith [le_abs_self B]
  apply hlinear.trans
  apply (le_div_iff₀ (mul_pos hd (pow_pos (by linarith) _))).mpr
  calc
    M * f * (d * (1 + f) ^ P) ≤ M * f * (d * ((2 : ℝ) ^ P * f ^ P)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hd.le) (mul_nonneg hM.le hf0)
    _ = D * f ^ (P + 1) := by dsimp only [D]; rw [pow_succ]; ring
    _ ≤ a * Real.exp f := hb

end

end Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction
