import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! # Windows of real powers

A positive number in `[A, B]` has its real powers in a window of ratio
`(B / A) ^ |α|` above an explicit lower end; products of windows are windows.
-/

noncomputable section

namespace Hilbert16.TerminalModels

/-- The lower end of the window of `x ^ α` for `x ∈ [A, B]`. -/
def mlow (A B α : ℝ) : ℝ := if 0 ≤ α then A ^ α else B ^ α

theorem mlow_pos {A B α : ℝ} (hA : 0 < A) (hB : 0 < B) : 0 < mlow A B α := by
  unfold mlow; split_ifs
  · exact Real.rpow_pos_of_pos hA _
  · exact Real.rpow_pos_of_pos hB _

theorem rpow_window {A B x : ℝ} (hA : 0 < A) (hAx : A ≤ x) (hxB : x ≤ B) (α : ℝ) :
    mlow A B α ≤ x ^ α ∧ x ^ α ≤ (B / A) ^ |α| * mlow A B α := by
  have hx : 0 < x := lt_of_lt_of_le hA hAx
  have hB : 0 < B := lt_of_lt_of_le hx hxB
  unfold mlow
  split_ifs with hα
  · refine ⟨Real.rpow_le_rpow hA.le hAx hα, ?_⟩
    rw [abs_of_nonneg hα, ← Real.mul_rpow (by positivity) hA.le, div_mul_cancel₀ _ hA.ne']
    exact Real.rpow_le_rpow hx.le hxB hα
  · push_neg at hα
    refine ⟨Real.rpow_le_rpow_of_nonpos hx hxB hα.le, ?_⟩
    have he : (B / A) ^ |α| * B ^ α = A ^ α := by
      rw [abs_of_neg hα, Real.div_rpow hB.le hA.le, Real.rpow_neg hB.le, Real.rpow_neg hA.le]
      have h1 : 0 < B ^ α := Real.rpow_pos_of_pos hB _
      have h2 : 0 < A ^ α := Real.rpow_pos_of_pos hA _
      field_simp
    rw [he]
    exact Real.rpow_le_rpow_of_nonpos hA hAx hα.le

theorem window_mul {a b la lb Ra Rb : ℝ} (hla : 0 < la) (hlb : 0 < lb)
    (ha : la ≤ a ∧ a ≤ Ra * la) (hb : lb ≤ b ∧ b ≤ Rb * lb) :
    la * lb ≤ a * b ∧ a * b ≤ (Ra * Rb) * (la * lb) := by
  have ha0 : 0 < a := lt_of_lt_of_le hla ha.1
  refine ⟨mul_le_mul ha.1 hb.1 hlb.le ha0.le, ?_⟩
  calc a * b ≤ (Ra * la) * (Rb * lb) := mul_le_mul ha.2 hb.2 (lt_of_lt_of_le hlb hb.1).le
        (le_trans ha0.le ha.2)
    _ = (Ra * Rb) * (la * lb) := by ring

end Hilbert16.TerminalModels
