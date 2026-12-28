import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ComputedArray
import Hilbert16.Retest.PrefixSupport
/-! # The finite successor sets of the analytic coefficient support -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m : ℕ}

def formalChildren (S : Set (Retest.FlagExponent m)) (j : Fin m) (α : Space j.val) : Set ℝ :=
  {a | ∃ ν : Space m, exponentOfCoordinates m ν ∈ S ∧ PacketLabel.takePrefix ν j = α ∧ ν j = a}

/-- Fix the preceding coordinates before testing finiteness
below the next budget. Source: `04-calculus.tex:245–285`. -/
theorem finite_children {S : Set (Retest.FlagExponent m)} (finite : Retest.PrefixLeftFinite S)
    (j : Fin m) (α : Space j.val) (M : ℝ) :
    (formalChildren S j α ∩ Iic M).Finite := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    induction j using Fin.cases with
    | zero =>
      apply (finite.1 M).subset
      rintro a ⟨⟨ν,hν,_,rfl⟩,ha⟩
      exact ⟨⟨_,hν,rfl⟩,ha⟩
    | succ j =>
      change Space (j.val+1) at α
      apply (ih (finite.2 (α 0)) j (Fin.tail α)).subset
      rintro a ⟨⟨ν,hν,before,rfl⟩,ha⟩
      refine ⟨⟨Fin.tail ν,?_,?_,rfl⟩,ha⟩
      · have first : α 0 = ν 0 := (congrFun before (0 : Fin (j.val+1))).symm
        rw [first]
        exact hν
      · rw [← before]
        rfl

theorem formal_path {S : Set (Retest.FlagExponent m)} (ν : Space m)
    (hν : exponentOfCoordinates m ν ∈ S) (j : Fin m) :
    ν j ∈ formalChildren S j (PacketLabel.takePrefix ν j) :=
  ⟨ν,hν,rfl,rfl⟩

#print axioms finite_children
#print axioms formal_path

end Hilbert16.CleanRoom.Calculation
