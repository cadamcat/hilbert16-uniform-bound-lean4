import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.Retest.PrefixSupport
/-! # The factors retained at a monomial occurrence

An inverted term of a width unit can also give an inverted
term of the full product with the outer monomial. Track both
occurrences through the finite arithmetic, including inside
independent jets and analytic arguments.
Source: `05-elimination.tex:264–281,283–317,451–462`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem exponent_sum {m : ℕ} (a b : Space m) :
    exponentOfCoordinates m (a + b) = exponentOfCoordinates m a + exponentOfCoordinates m b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change toLex (a 0 + b 0, exponentOfCoordinates m (Fin.tail a + Fin.tail b)) =
      toLex (a 0 + b 0, exponentOfCoordinates m (Fin.tail a) + exponentOfCoordinates m (Fin.tail b))
    rw [ih]

#print axioms exponent_sum

namespace LiftRequest

variable {m : ℕ}

def factorSets (mark : Space m → Set (Space m)) (S : Set (Space m)) : Set (Space m) :=
  {γ | ∃ δ ∈ S, γ ∈ mark δ}

variable (mark : Space m → Set (Space m)) (S T : Set (Space m))

theorem factorSets.empty : factorSets mark ∅ = ∅ := by
  ext
  simp [factorSets]

theorem factorSets.single (γ : Space m) : factorSets mark {γ} = mark γ := by
  ext
  simp [factorSets]

theorem factorSets.union : factorSets mark (S ∪ T) = factorSets mark S ∪ factorSets mark T := by
  ext γ
  constructor
  · rintro ⟨δ, a | b, h⟩
    · exact Or.inl ⟨δ, a, h⟩
    · exact Or.inr ⟨δ, b, h⟩
  · rintro (⟨δ, a, h⟩ | ⟨δ, b, h⟩)
    · exact ⟨δ, Or.inl a, h⟩
    · exact ⟨δ, Or.inr b, h⟩

theorem factorSets.iUnion {s : ℕ} (sets : Fin s → Set (Space m)) :
    factorSets mark (⋃ i, sets i) = ⋃ i, factorSets mark (sets i) := by
  ext γ
  constructor
  · rintro ⟨δ, h, found⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨i, δ, hi, found⟩
  · intro h
    obtain ⟨i, δ, hi, found⟩ := Set.mem_iUnion.mp h
    exact ⟨δ, Set.mem_iUnion.mpr ⟨i, hi⟩, found⟩

theorem factorSets.unmarked : factorSets (fun γ => {γ}) S = S := by
  ext
  simp [factorSets]

#print axioms factorSets.empty
#print axioms factorSets.single
#print axioms factorSets.union
#print axioms factorSets.iUnion
#print axioms factorSets.unmarked

end LiftRequest
end Hilbert16.CleanRoom
