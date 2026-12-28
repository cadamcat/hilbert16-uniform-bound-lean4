import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastAdmissibilityDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

/-- A positive charge unit lies below both finite lists of damped intercepts.
Source: `08-mixed.tex:773–775,1011–1015`. -/
theorem exists_fastChargeUnit {S : MixedSpec} (h : S.damped = true) :
    ∃ delta : ℝ, 0 < delta ∧ (∀ i, delta ≤ (S.left.intercept i : ℝ)) ∧
      ∀ j, delta ≤ (S.right.intercept j : ℝ) := by
  obtain ⟨hleft, hright⟩ := S.damped_rates h
  have hleft_pos : ∀ i, 0 < (S.left.intercept i : ℝ) := by
    intro i
    exact_mod_cast (hleft i).2.1
  have hright_pos : ∀ j, 0 < (S.right.intercept j : ℝ) := by
    intro j
    exact_mod_cast (hright j).2.1
  let d : ℝ := 1 +
    (∑ i : Fin S.left.count, (S.left.intercept i : ℝ)⁻¹) +
    ∑ j : Fin S.right.count, (S.right.intercept j : ℝ)⁻¹
  have hleft_sum_nonneg :
      0 ≤ ∑ i : Fin S.left.count, (S.left.intercept i : ℝ)⁻¹ := by
    apply Finset.sum_nonneg
    intro i hi
    exact inv_nonneg.mpr (le_of_lt (hleft_pos i))
  have hright_sum_nonneg :
      0 ≤ ∑ j : Fin S.right.count, (S.right.intercept j : ℝ)⁻¹ := by
    apply Finset.sum_nonneg
    intro j hj
    exact inv_nonneg.mpr (le_of_lt (hright_pos j))
  have hd : 0 < d := by
    dsimp [d]
    positivity
  refine ⟨d⁻¹, inv_pos.mpr hd, ?_, ?_⟩
  · intro i
    have hsingle : (S.left.intercept i : ℝ)⁻¹ ≤
        ∑ k : Fin S.left.count, (S.left.intercept k : ℝ)⁻¹ :=
      Finset.single_le_sum
        (f := fun k : Fin S.left.count => (S.left.intercept k : ℝ)⁻¹)
        (fun k _ => inv_nonneg.mpr (le_of_lt (hleft_pos k))) (Finset.mem_univ i)
    have hbound : (S.left.intercept i : ℝ)⁻¹ ≤ d := by
      dsimp [d]
      linarith [hsingle, hright_sum_nonneg]
    have hmul : 1 ≤ (S.left.intercept i : ℝ) * d := by
      calc
        1 = (S.left.intercept i : ℝ) * (S.left.intercept i : ℝ)⁻¹ := by
          rw [mul_inv_cancel₀ (ne_of_gt (hleft_pos i))]
        _ ≤ (S.left.intercept i : ℝ) * d :=
          mul_le_mul_of_nonneg_left hbound (le_of_lt (hleft_pos i))
    rw [← one_div, div_le_iff₀ hd]
    exact hmul
  · intro j
    have hsingle : (S.right.intercept j : ℝ)⁻¹ ≤
        ∑ k : Fin S.right.count, (S.right.intercept k : ℝ)⁻¹ :=
      Finset.single_le_sum
        (f := fun k : Fin S.right.count => (S.right.intercept k : ℝ)⁻¹)
        (fun k _ => inv_nonneg.mpr (le_of_lt (hright_pos k))) (Finset.mem_univ j)
    have hbound : (S.right.intercept j : ℝ)⁻¹ ≤ d := by
      dsimp [d]
      linarith [hsingle, hleft_sum_nonneg]
    have hmul : 1 ≤ (S.right.intercept j : ℝ) * d := by
      calc
        1 = (S.right.intercept j : ℝ) * (S.right.intercept j : ℝ)⁻¹ := by
          rw [mul_inv_cancel₀ (ne_of_gt (hright_pos j))]
        _ ≤ (S.right.intercept j : ℝ) * d :=
          mul_le_mul_of_nonneg_left hbound (le_of_lt (hright_pos j))
    rw [← one_div, div_le_iff₀ hd]
    exact hmul

end Hilbert16.MixedLayers
