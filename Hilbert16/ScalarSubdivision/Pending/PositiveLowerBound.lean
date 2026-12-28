import Mathlib.Basic.Real.Basic
/-! # Positive lower bound for a finite family of reals -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

/-- A finite family of positive reals has a positive lower bound. The empty
family may use `1`. Source: 09-subdivision.tex:540–571. -/
theorem exists_le_all_positive {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i : Fin n, 0 < a i) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ i : Fin n, a₀ ≤ a i := by
  /- Induct on `n`. If `n = 0`, use `1`; the index claim is `Fin.elim0`.
  If `n = m + 1`, apply the inductive hypothesis to `fun i => a i.castSucc`.
  Take `min` of that bound and `a (Fin.last m)`. `lt_min` keeps it positive.
  `min_le_left`, `min_le_right`, and `Fin.last_or_eq_castSucc` cover every
  index. -/
  induction n with
  | zero =>
    exact ⟨1, zero_lt_one, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨a₀, ha₀_pos, ha₀_le⟩ := ih (fun i => a i.castSucc) (fun i => ha i.castSucc)
    refine ⟨min a₀ (a (Fin.last m)), lt_min ha₀_pos (ha (Fin.last m)), ?_⟩
    intro i
    refine Fin.lastCases ?_ ?_ i
    · exact min_le_right _ _
    · intro j
      exact (min_le_left _ _).trans (ha₀_le j)

#print axioms exists_le_all_positive

end Hilbert16.ScalarSubdivision
