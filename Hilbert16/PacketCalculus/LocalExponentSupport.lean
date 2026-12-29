import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Retest.DerivativeSupport
/-!
# Owning-coordinate support of rate translations

Strictly positive order at one transition means zero earlier coordinates
and a positive owning coordinate. Later coordinates may be negative.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.Retest

variable {m : ℕ}

/-- The displayed exponent coordinates are the actual additive Euler
weights, with the same ordering of independent scales. -/
theorem coordinateHom_eq_coordinates (i : Fin m) (ν : FlagExponent m) :
    FlagExponent.coordinateHom i ν = exponentCoordinates m ν i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact ih i (ofLex ν).2

@[simp] theorem coordinates_zero (i : Fin m) : exponentCoordinates m 0 i = 0 := by
  rw [← coordinateHom_eq_coordinates, map_zero]

@[simp] theorem coordinates_add (ν μ : FlagExponent m) (i : Fin m) :
    exponentCoordinates m (ν + μ) i =
      exponentCoordinates m ν i + exponentCoordinates m μ i := by
  simp only [← coordinateHom_eq_coordinates, map_add]

/-- The strict positive local order used in a single owning transition.
Source: 04-calculus.tex:315–350. -/
def PositiveAt (j : Fin m) (ν : FlagExponent m) : Prop :=
  (∀ i, i < j → exponentCoordinates m ν i = 0) ∧
    0 < exponentCoordinates m ν j

/-- Positive local order is strict positivity in the full lexicographic
flag, even when all later coordinates are unrestricted. -/
theorem PositiveAt.pos {j : Fin m} {ν : FlagExponent m} (h : PositiveAt j ν) : 0 < ν := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
      cases j using Fin.cases with
      | zero =>
          exact Prod.Lex.lt_iff.mpr (Or.inl h.2)
      | succ j =>
          apply Prod.Lex.lt_iff.mpr
          refine Or.inr ⟨?_, ih (j := j) ?_⟩
          · exact (h.1 0 (by simp)).symm
          · refine ⟨?_, h.2⟩
            intro i hi
            exact h.1 i.succ (by simpa using hi)

/-- The coordinate form of the actual owning-symbol support is exactly
the rate support predicate of the formal derivative algebra. -/
theorem logRateExponent_iff {j : Fin m} {ν : FlagExponent m} :
    FlagExponent.LogRateExponent j ν ↔
      (∀ i, i < j → exponentCoordinates m ν i = 0) ∧
        0 ≤ exponentCoordinates m ν j := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
      cases j using Fin.cases with
      | zero =>
          simp [FlagExponent.LogRateExponent, exponentCoordinates]
      | succ j =>
          rw [FlagExponent.logRateExponent_succ, ih]
          constructor
          · rintro ⟨hhead, hbefore, hown⟩
            refine ⟨?_, hown⟩
            intro i hi
            cases i using Fin.cases with
            | zero => exact hhead
            | succ i => exact hbefore i (by simpa using hi)
          · rintro ⟨hbefore, hown⟩
            refine ⟨hbefore 0 (by simp), ?_, hown⟩
            intro i hi
            exact hbefore i.succ (by simpa using hi)

end Hilbert16.PacketCalculus
