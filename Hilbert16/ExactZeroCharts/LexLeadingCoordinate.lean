import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
/-!
# Leading coordinate of a lexicographic exponent

A nonnegative flag exponent is either zero in every coordinate or has one
first strictly positive coordinate. Later coordinates stay unrestricted.
Source: `04-calculus.tex:607–613`.
-/

noncomputable section

namespace Hilbert16.ExactZeroCharts

open Hilbert16.Blueprint

/-- A lexicographically nonnegative exponent is zero or has a first strictly
positive coordinate. Later coordinates stay unrestricted. -/
theorem lexNonnegative_leading {m : ℕ} {ν : Retest.FlagExponent m} (hν : 0 ≤ ν) :
    (∀ i, exponentCoordinates m ν i = 0) ∨
      ∃ t : Fin m, (∀ i, i < t → exponentCoordinates m ν i = 0) ∧
        0 < exponentCoordinates m ν t := by
  induction m with
  | zero =>
      left
      intro i
      exact Fin.elim0 i
  | succ m ih =>
      rcases le_iff_lt_or_eq.mp hν with hlt | heq
      · have hsplit := Prod.Lex.lt_iff.mp hlt
        have hzero : ofLex (0 : Retest.FlagExponent (m + 1)) =
            ((0 : ℝ), (0 : Retest.FlagExponent m)) := rfl
        simp only [hzero] at hsplit
        rcases hsplit with hhead | htail
        · right
          refine ⟨0, ?_, ?_⟩
          · intro i hi
            exact (Nat.not_lt_zero i.val (Fin.lt_def.mp hi)).elim
          · simpa [exponentCoordinates] using hhead
        · have hhead0 : (ofLex ν).1 = 0 := htail.1.symm
          rcases ih htail.2.le with hall | ⟨t, hbefore, hpos⟩
          · left
            intro i
            cases i using Fin.cases with
            | zero => simpa [exponentCoordinates] using hhead0
            | succ i => simpa [exponentCoordinates] using hall i
          · right
            refine ⟨t.succ, ?_, ?_⟩
            · intro i hi
              cases i using Fin.cases with
              | zero => simpa [exponentCoordinates] using hhead0
              | succ i =>
                  have hi' : i < t := Fin.succ_lt_succ_iff.mp hi
                  simpa [exponentCoordinates] using hbefore i hi'
            · simpa [exponentCoordinates] using hpos
      · left
        intro i
        rw [← heq]
        have hfun := exponentCoordinates_ofCoordinates (m + 1) (0 : Space (m + 1))
        rw [exponentOfCoordinates_zero] at hfun
        simpa using congrFun hfun i

#print axioms lexNonnegative_leading

end Hilbert16.ExactZeroCharts
