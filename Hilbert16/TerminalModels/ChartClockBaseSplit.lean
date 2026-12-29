import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.TerminalModels.ChartClockFloorBoxes
/-! # Parameter bases as one subdivision of the original piece

A realized point has its parameters in the good chart-clock base or in the
unbounded base. The same point, read through the negated clock, has its
parameters in the positive floor or in the zero floor. Each pair is a legal
subdivision of the original piece: the new regions sit inside the old one,
and every parameter fiber of the old piece meets the closure of a new piece.
Source: 09-subdivision.tex:113–146.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic)
open Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Every realized parameter meets the base of the negated chart clock. -/
theorem chartParameters_mem_negClockGoodBase (P : ScalarIdentityPiece A)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    chartParameters x ∈ negClockGoodBase P := by
  have hqne : Fin.init x ∈ nonemptyFiberBase P.region :=
    ⟨x (Fin.last (a + 1)), by simpa [Fin.snoc_init_self] using hx⟩
  have hq : Fin.init x ∈ negClockStateGood P := by
    rw [negClockStateGood_eq]
    exact hqne
  have hpne : chartParameters x ∈ nonemptyFiberBase (negClockStateGood P) := by
    refine ⟨(Fin.init x) (Fin.last a), ?_⟩
    have hsnoc :
        Fin.snoc (chartParameters x) ((Fin.init x) (Fin.last a)) = Fin.init x := by
      rw [chartParameters_eq_init]
      exact Fin.snoc_init_self (Fin.init x)
    simpa [hsnoc] using hq
  rw [negClockGoodBase_eq]
  exact hpne

/-- A realized parameter has a positive floor or a zero floor. -/
theorem chartClock_positive_floor_or_zero (P : ScalarIdentityPiece A)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    chartParameters x ∈ chartClockPositiveFloorBase P ∨
      chartParameters x ∈ chartClockZeroFloorBase P := by
  have hp := chartParameters_mem_negClockGoodBase P hx
  by_cases hfloor : 0 < chartClockFloor P (chartParameters x)
  · exact Or.inl ⟨hp, hfloor⟩
  · exact Or.inr ⟨hp, fun hmem => hfloor hmem.2⟩

end Hilbert16.TerminalModels
