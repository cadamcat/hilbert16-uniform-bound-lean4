import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.ArrayDerivation
import Hilbert16.Retest.DerivativeSupport
import Hilbert16.Retest.PrefixSupport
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

/-- An outer factor does not change this or any earlier coordinate. -/
def ZeroThrough (j : Fin m) (ν : FlagExponent m) : Prop :=
  ∀ i, i ≤ j → exponentCoordinates m ν i = 0

theorem PositiveAt.ne_zero {j : Fin m} {ν : FlagExponent m} (h : PositiveAt j ν) : ν ≠ 0 := by
  intro hz
  simpa only [hz, coordinates_zero, lt_self_iff_false] using h.2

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

theorem PositiveAt.add {j : Fin m} {ν μ : FlagExponent m}
    (hν : PositiveAt j ν) (hμ : PositiveAt j μ) : PositiveAt j (ν + μ) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · simp only [coordinates_add, hν.1 i hi, hμ.1 i hi, add_zero]
  · simpa only [coordinates_add] using add_pos hν.2 hμ.2

theorem ZeroThrough.zero (j : Fin m) : ZeroThrough j 0 := by
  intro i _
  exact coordinates_zero i

theorem ZeroThrough.add {j : Fin m} {ν μ : FlagExponent m}
    (hν : ZeroThrough j ν) (hμ : ZeroThrough j μ) : ZeroThrough j (ν + μ) := by
  intro i hi
  simp only [coordinates_add, hν i hi, hμ i hi, add_zero]

/-- Multiplication by an outer shift preserves strictly positive local
order, regardless of its later negative exponents. -/
theorem ZeroThrough.add_positiveAt {j : Fin m} {ν μ : FlagExponent m}
    (hν : ZeroThrough j ν) (hμ : PositiveAt j μ) : PositiveAt j (ν + μ) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · simp only [coordinates_add, hν i hi.le, hμ.1 i hi, add_zero]
  · simpa only [coordinates_add, hν j le_rfl, zero_add] using hμ.2

/-- Finite Taylor words produce zero or positive owning order. This is
stronger than full lexicographic nonnegativity. -/
theorem closure_positiveAt {j : Fin m} {B : Set (FlagExponent m)}
    (hB : ∀ ν ∈ B, PositiveAt j ν) {ν : FlagExponent m}
    (hν : ν ∈ AddSubmonoid.closure B) : ν = 0 ∨ PositiveAt j ν := by
  induction hν using AddSubmonoid.closure_induction with
  | mem ν hν => exact Or.inr (hB ν hν)
  | zero => exact Or.inl rfl
  | add ν μ _ _ hν hμ =>
      rcases hν with rfl | hν
      · simpa only [zero_add] using hμ
      rcases hμ with rfl | hμ
      · exact Or.inr (by simpa only [add_zero] using hν)
      exact Or.inr (hν.add hμ)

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

#print axioms Hilbert16.PacketCalculus.coordinateHom_eq_coordinates
#print axioms Hilbert16.PacketCalculus.PositiveAt.pos
#print axioms Hilbert16.PacketCalculus.ZeroThrough.add_positiveAt
#print axioms Hilbert16.PacketCalculus.closure_positiveAt
#print axioms Hilbert16.PacketCalculus.logRateExponent_iff
