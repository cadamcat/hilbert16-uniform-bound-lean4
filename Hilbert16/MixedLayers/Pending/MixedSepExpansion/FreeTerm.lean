import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparablePassage
/-! # The free output outside a positive charge truncation -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem input_norm_le_of_box {S : MixedSpec} {A R U : ℝ} {x : MixedCoefficientPoint S}
    (hx : x ∈ mixedCoefficientBox S A R U) : ‖x.2.2.1‖ ≤ R + |S.stateCenter| := by
  calc
    ‖x.2.2.1‖ = ‖(x.2.2.1 - (S.stateCenter : ℂ)) + (S.stateCenter : ℂ)‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖x.2.2.1 - (S.stateCenter : ℂ)‖ + ‖(S.stateCenter : ℂ)‖ := norm_add_le _ _
    _ ≤ R + |S.stateCenter| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [hx.2.2.1]

theorem omitted_free_bound {S : MixedSpec} (c₀ N ε δ R : ℝ) (hN : 0 < N)
    (p : ℂ × ℂ) (x : MixedCoefficientPoint S) (hL : 0 ≤ p.1.re)
    (hδ : δ ≤ ε) (hx : ‖x.2.2.1‖ ≤ R)
    (hHre : |(p.2 - (c₀ : ℂ) * p.1).re| ≤ δ * p.1.re) :
    ‖mixedFreeOutput S p.2 x -
      (if (if S.damped then c₀ else 0) < N then mixedFreeOutput S p.2 x else 0)‖ ≤
        R * Real.exp (-((N - ε) * p.1.re)) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hx
  by_cases hd : (if S.damped then c₀ else 0) < N
  · simp only [if_pos hd, sub_self, norm_zero]
    exact mul_nonneg hR (Real.exp_pos _).le
  · have hdamp : S.damped = true := by
      cases h : S.damped
      · simp only [h, Bool.false_eq_true, if_false] at hd
        exact (hd hN).elim
      · rfl
    have hNc : N ≤ c₀ := le_of_not_gt (by simpa only [hdamp, if_true] using hd)
    have hlow : -(δ * p.1.re) ≤ (p.2 - (c₀ : ℂ) * p.1).re :=
      (abs_le.mp hHre).1
    have hre : (p.2 - (c₀ : ℂ) * p.1).re = p.2.re - c₀ * p.1.re := by simp
    have hdec : -p.2.re ≤ -((N - ε) * p.1.re) := by
      rw [hre] at hlow
      have h1 := mul_le_mul_of_nonneg_right hδ hL
      have h2 := mul_le_mul_of_nonneg_right hNc hL
      nlinarith
    rw [if_neg hd, sub_zero]
    simp only [mixedFreeOutput, hdamp, if_true, norm_mul,
      Complex.norm_exp, Complex.neg_re]
    calc
      Real.exp (-p.2.re) * ‖x.2.2.1‖ ≤ Real.exp (-((N - ε) * p.1.re)) * R :=
        mul_le_mul (Real.exp_le_exp.mpr hdec) hx (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := mul_comm _ _

end Hilbert16.MixedLayers.MixedSepExpansion
