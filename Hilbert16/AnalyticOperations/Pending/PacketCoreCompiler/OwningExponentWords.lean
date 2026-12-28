import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawPrefixSupport
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
/-! # Positive exponent words at an owning zero prefix -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint

/-- Insert a real owning exponent after a fixed zero prefix. -/
def owningExponent : (d : ℕ) → ℝ →+ Retest.FlagExponent (d + 1)
  | 0 =>
    { toFun := fun a => toLex (a, 0)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  | d + 1 =>
    { toFun := fun a => toLex (0, owningExponent d a)
      map_zero' := by change toLex (0, owningExponent d 0) = 0; rw [map_zero]; rfl
      map_add' := fun a b => by
        change toLex ((0 : ℝ), owningExponent d (a + b)) =
          toLex (0 + 0, owningExponent d a + owningExponent d b)
        simp only [map_add, zero_add] }

/-- The insertion keeps exactly the displayed last coordinate. -/
theorem owningExponent_coordinates (d : ℕ) (a : ℝ) :
    exponentCoordinates (d + 1) (owningExponent d a) = Fin.snoc 0 a := by
  induction d with
  | zero =>
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  | succ d ih =>
    change (Fin.cons (0 : ℝ) (exponentCoordinates (d + 1) (owningExponent d a)) :
      Space (d + 2)) = _
    rw [ih, Fin.cons_snoc_eq_snoc_cons]
    congr 1
    funext i
    cases i using Fin.cases <;> simp

theorem owningExponent_eq (d : ℕ) (a : ℝ) :
    owningExponent d a = exponentOfCoordinates (d + 1) (Fin.snoc 0 a) := by
  rw [← owningExponent_coordinates d a, exponentOfCoordinates_coordinates]

/-- The scalar owning order agrees with the original lexicographic order. -/
theorem owningExponent_lt_iff (d : ℕ) (a b : ℝ) :
    owningExponent d a < owningExponent d b ↔ a < b := by
  induction d with
  | zero =>
    change toLex (a, (0 : Retest.FlagExponent 0)) < toLex (b, 0) ↔ a < b
    simp [Prod.Lex.lt_iff]
  | succ d ih =>
    change toLex ((0 : ℝ), owningExponent d a) < toLex (0, owningExponent d b) ↔ a < b
    simpa [Prod.Lex.lt_iff] using ih

theorem owningExponent_le_iff (d : ℕ) (a b : ℝ) :
    owningExponent d a ≤ owningExponent d b ↔ a ≤ b := by
  simpa only [not_lt] using not_congr (owningExponent_lt_iff d b a)

theorem owningExponent_pos_iff (d : ℕ) (a : ℝ) :
    0 < owningExponent d a ↔ 0 < a := by
  simpa only [map_zero] using owningExponent_lt_iff d 0 a

/-- A nonnegative exponent below an owning zero prefix cannot have a
nonzero earlier coordinate, even when later coordinates of general
lexicographically positive exponents can be negative. -/
theorem nonneg_le_owningExponent {d : ℕ} {ν : Retest.FlagExponent (d + 1)} {a : ℝ}
    (hν : 0 ≤ ν) (hle : ν ≤ owningExponent d a) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ a ∧ ν = owningExponent d t := by
  induction d with
  | zero =>
    have hhead : 0 ≤ (ofLex ν).1 := by
      rcases Prod.Lex.le_iff.mp hν with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    have heq : ν = owningExponent 0 (ofLex ν).1 := by
      change toLex (ofLex ν) = toLex ((ofLex ν).1, 0)
      exact congrArg toLex (Prod.ext rfl (Subsingleton.elim (α := PUnit) _ _))
    refine ⟨(ofLex ν).1, hhead, ?_, heq⟩
    exact (owningExponent_le_iff 0 _ _).mp (heq ▸ hle)
  | succ d ih =>
    have hheadLo : 0 ≤ (ofLex ν).1 := by
      rcases Prod.Lex.le_iff.mp hν with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    have hheadHi : (ofLex ν).1 ≤ 0 := by
      rcases Prod.Lex.le_iff.mp hle with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    have hhead : (ofLex ν).1 = 0 := le_antisymm hheadHi hheadLo
    have htail : 0 ≤ (ofLex ν).2 := by
      rcases Prod.Lex.le_iff.mp hν with h | ⟨_, h⟩
      · rw [hhead] at h
        exact (lt_irrefl _ h).elim
      · exact h
    have htailLe : (ofLex ν).2 ≤ owningExponent d a := by
      rcases Prod.Lex.le_iff.mp hle with h | ⟨_, h⟩
      · rw [hhead] at h
        exact (lt_irrefl _ h).elim
      · exact h
    obtain ⟨t, ht, hta, heq⟩ := ih htail htailLe
    refine ⟨t, ht, hta, ?_⟩
    change toLex (ofLex ν) = toLex ((0 : ℝ), owningExponent d t)
    exact congrArg toLex (Prod.ext hhead heq)

/-- Every letter of a positive word summing to an owning zero prefix is
itself an owning positive exponent bounded by the same scalar sum. -/
theorem positive_word_owning_letters {d : ℕ}
    (word : List (Retest.FlagExponent (d + 1)))
    (hword : ∀ ν ∈ word, 0 < ν) {a : ℝ}
    (hsum : word.sum = owningExponent d a) :
    ∀ ν ∈ word, ∃ t : ℝ, 0 < t ∧ t ≤ a ∧ ν = owningExponent d t := by
  intro ν hν
  have hle := List.single_le_sum (fun μ hμ => (hword μ hμ).le) ν hν
  rw [hsum] at hle
  obtain ⟨t, _, hta, heq⟩ := nonneg_le_owningExponent (hword ν hν).le hle
  refine ⟨t, ?_, hta, heq⟩
  exact (owningExponent_pos_iff d t).mp (heq ▸ hword ν hν)

end Hilbert16.AnalyticOperations
