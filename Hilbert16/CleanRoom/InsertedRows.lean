import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ExistsFloor
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.InsertedFloor
import Hilbert16.CleanRoom.PromotedFloor
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.FlagSequences.FlagOperations
/-! # Added backgrounds in the promotion of the numerical floor

The background of a newly dependent scale is its centered
ordinary copy plus its limiting constant. The same description
works when the floor is the absolute value of a specified
nonzero derivative coordinate.
Source: `02-flags.tex:120–130,159–188`, `05-elimination.tex:593–605,836–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPromotion

open Filter Set Hilbert16.CleanRoom.FloorPlan
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences

variable {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
  (δ : NumericalWidth)
  (R : OrdinaryPromotion (withFloor A δ) (Fin.last n) true)

def rowSlot (i : Fin R.scaleCount) :
    Fin ((insertion A δ R).ordinaryCount - n) :=
  ⟨i.val, by change i.val < R.scaleCount + 1 + n - n; omega⟩

def row (i : Fin R.scaleCount) (x : Space ((insertion A δ R).ordinaryCount - n)) : ℝ :=
  x (rowSlot A δ R i) + R.flag.sequence.backgroundLimit i

theorem inserted_rows :
    Rows (insertion A δ R) (fun i f => f = row A δ R i) := by
  intro i fresh _
  refine ⟨row A δ R i, ?_, Eventually.of_forall ?_, rfl⟩
  · exact ((ContinuousLinearMap.proj _ : Space _ →L[ℝ] ℝ).analyticAt _).add analyticAt_const
  intro u z _
  change i ∉ range R.oldNode at fresh
  simp only [insertion, expandedFlag]
  split
  · rename_i h
    exact (fresh h).elim
  · exact congrArg (· + R.flag.sequence.backgroundLimit i)
      (Fin.append_left u z (backgroundSlot A δ R i))

#print axioms inserted_rows

end Hilbert16.CleanRoom.FloorPromotion
