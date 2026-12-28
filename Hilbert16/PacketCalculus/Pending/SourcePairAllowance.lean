import Hilbert16.PacketCalculus.SourcePairMargins
/-! # The exact side cost of the two-factor source allowance -/

namespace Hilbert16.PacketCalculus.SourceAlgebra

/- Source: 04-calculus.tex:299–309.
Unfold polySourcePairAllowance. Since G>=0 and delta>0 all denominators
are positive. Cross-multiply for the strict bounds and cancel the positive
factors in the identity. The left side is the side cost for coefficient
2G, counting both factors even when they are the same source occurrence.
-/
/-- Both source growth coefficients are paid by the existing side cost,
with a strictly positive reserve for the combined weight.
Source: 04-calculus.tex:299–309. -/
theorem polySourcePairAllowance_spec (G δ : ℝ) (hG : 0 ≤ G) (hδ : 0 < δ) :
    0 < polySourcePairAllowance G δ ∧ polySourcePairAllowance G δ < δ ∧
      2 * (2 * G + 1) / polySourcePairAllowance G δ = 4 * (G + 1) / δ := by
  have hnum : 0 < 2 * G + 1 := by linarith
  have hden : 0 < 2 * (G + 1) := by positivity
  have hδne : δ ≠ 0 := ne_of_gt hδ
  have hnumne : 2 * G + 1 ≠ 0 := ne_of_gt hnum
  have hdenne : 2 * (G + 1) ≠ 0 := ne_of_gt hden
  refine ⟨?_, ?_, ?_⟩
  · unfold polySourcePairAllowance
    positivity
  · change δ * (2 * G + 1) / (2 * (G + 1)) < δ
    rw [mul_div_assoc]
    have hratio : (2 * G + 1) / (2 * (G + 1)) < 1 := by
      rw [div_lt_iff₀ hden]
      nlinarith
    calc
      δ * ((2 * G + 1) / (2 * (G + 1))) < δ * 1 :=
        mul_lt_mul_of_pos_left hratio hδ
      _ = δ := by ring
  · unfold polySourcePairAllowance
    field_simp [hδne, hnumne, hdenne]
    ring

end Hilbert16.PacketCalculus.SourceAlgebra
