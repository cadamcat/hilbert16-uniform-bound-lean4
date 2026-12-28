import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.TerminalModels.ChartClockBounds
import Hilbert16.TerminalModels.ChartClockFloorBoxes
import Hilbert16.TerminalModels.ChartClockFloors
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

/-- Two definable parameter sets that cover every realized parameter split
the piece. Overlap is allowed. -/
theorem exists_parameter_base_subdivision (P : ScalarIdentityPiece A)
    {B C : Set (Space a)} (hB : GloballySubanalytic B) (hC : GloballySubanalytic C)
    (hcover : ∀ x ∈ P.region, chartParameters x ∈ B ∨ chartParameters x ∈ C) :
    ∃ D : ScalarPieceSubdivision P, ∃ hcount : D.count = 2,
      D.piece (Fin.cast hcount.symm ⟨0, Nat.succ_pos 1⟩) = chartParameterPiece P hB ∧
        ∀ i : Fin 1, D.piece (Fin.cast hcount.symm i.succ) = chartParameterPiece P hC := by
  let QB := chartParameterPiece P hB
  let QC := chartParameterPiece P hC
  let piece : Fin 2 → ScalarIdentityPiece A :=
    Fin.cases (motive := fun _ => ScalarIdentityPiece A) QB (fun _ => QC)
  refine ⟨{
    count := 2
    piece := piece
    subset := fun j => by
      refine Fin.cases ?_ (fun _ => ?_) j
      · intro x hx
        simp only [piece, Fin.cases_zero] at hx
        exact hx.1
      · intro x hx
        simp only [piece, Fin.cases_succ] at hx
        exact hx.1
    dense := fun p z hz => by
      let x := Fin.append p (planeCoordinates z)
      have hfun : (fun i : Fin a => x (Fin.castAdd 2 i)) = p := by
        funext i
        simp [x, Fin.append_left]
      rcases hcover x hz with hp | hp
      · refine mem_iUnion.mpr ⟨0, subset_closure ?_⟩
        simp only [piece, Fin.cases_zero]
        change x ∈ chartParameterRegion P B
        refine ⟨hz, ?_⟩
        unfold chartParameters at hp ⊢
        simpa [hfun] using hp
      · refine mem_iUnion.mpr ⟨Fin.succ 0, subset_closure ?_⟩
        simp only [piece, Fin.cases_succ]
        change x ∈ chartParameterRegion P C
        refine ⟨hz, ?_⟩
        unfold chartParameters at hp ⊢
        simpa [hfun] using hp }, ⟨rfl, ?_, ?_⟩⟩
  · simp [piece, QB, Fin.cases_zero]
  · intro i
    simp [piece, QC, Fin.cases_succ]

/-- The good chart-clock base and the unbounded base cover the original piece. -/
theorem exists_chart_clock_base_subdivision (P : ScalarIdentityPiece A) :
    ∃ D : ScalarPieceSubdivision P, ∃ hcount : D.count = 2,
      D.piece (Fin.cast hcount.symm ⟨0, Nat.succ_pos 1⟩) =
        chartParameterPiece P (chartClockGoodBase_definable P) ∧
        ∀ i : Fin 1, D.piece (Fin.cast hcount.symm i.succ) =
          chartParameterPiece P (chartClockUnboundedBase_definable P) :=
  exists_parameter_base_subdivision P (chartClockGoodBase_definable P)
    (chartClockUnboundedBase_definable P)
    (fun _ hx => chartClock_good_or_unbounded P hx)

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

/-- The positive floor and the zero floor cover the original piece. -/
theorem exists_chart_clock_floor_base_subdivision (P : ScalarIdentityPiece A) :
    ∃ D : ScalarPieceSubdivision P, ∃ hcount : D.count = 2,
      D.piece (Fin.cast hcount.symm ⟨0, Nat.succ_pos 1⟩) =
        chartParameterPiece P (chartClockPositiveFloorBase_definable P) ∧
        ∀ i : Fin 1, D.piece (Fin.cast hcount.symm i.succ) =
          chartParameterPiece P (chartClockZeroFloorBase_definable P) :=
  exists_parameter_base_subdivision P (chartClockPositiveFloorBase_definable P)
    (chartClockZeroFloorBase_definable P)
    (fun _ hx => chartClock_positive_floor_or_zero P hx)

#print axioms exists_parameter_base_subdivision
#print axioms exists_chart_clock_base_subdivision
#print axioms chartParameters_mem_negClockGoodBase
#print axioms chartClock_positive_floor_or_zero
#print axioms exists_chart_clock_floor_base_subdivision

end Hilbert16.TerminalModels
