import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.CleanRoom.PromotedFloor
/-! # The prescribed saturated extension realizing a numerical floor -/

noncomputable section

namespace Hilbert16.CleanRoom.FloorPromotion

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences

variable {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
  (δ : NumericalWidth)
  (R : OrdinaryPromotion (withFloor A δ) (Fin.last n) true)

theorem preserved :
    ∃ free : Fin k ↪o Fin R.freeCount,
      ∀ j, R.oldNode (F.freeNode j) = R.signature.freeNode (free j) := by
  have keep (j : Fin k) := R.old_free (F.freeNode j) ⟨j,rfl⟩
  let f := fun j => (keep j).choose
  have mono : StrictMono f := by
    intro i j h
    apply R.signature.freeNode.lt_iff_lt.mp
    rw [show R.signature.freeNode (f i) = _ from (keep i).choose_spec,
      show R.signature.freeNode (f j) = _ from (keep j).choose_spec]
    exact R.oldNode.strictMono (F.freeNode.strictMono h)
  exact ⟨OrderEmbedding.ofStrictMono f mono, fun j => (keep j).choose_spec.symm⟩

theorem first_positive : 0 < exponentOfCoordinates R.scaleCount R.exponent := by
  rw [← exponentOfCoordinates_zero R.scaleCount]
  exact exponentOfCoordinates_lt_of_first_difference 0 R.exponent R.first
    (fun i hi => (R.before_first i hi).symm) R.first_positive

end Hilbert16.CleanRoom.FloorPromotion
