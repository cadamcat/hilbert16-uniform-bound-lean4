import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PromotedFloor
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.Retest.PrefixSupport
/-! # The prescribed saturated extension realizing a numerical floor -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPromotion

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences

variable {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
  (δ : NumericalWidth)
  (R : OrdinaryPromotion (withFloor A δ) (Fin.last n) true)

def insertion : FlagSaturation A where
  scaleCount := R.scaleCount
  freeCount := R.freeCount
  ordinaryCount := (R.scaleCount + 1) + n
  signature := R.signature
  flag := expandedFlag A δ R
  subsequence := R.subsequence
  strictMono := R.strictMono
  oldNode := R.oldNode
  old_scale := R.old_scale
  old_dependent := R.old_dependent
  old_background := R.old_background
  old_coefficient := R.old_coefficient
  no_new_old_terms := R.no_new_old_terms
  saturated := R.saturated
  retainedOrdinary := retained A δ R
  retained_values := fun _ _ => Fin.append_right _ _ _

theorem inserted_backgrounds : (insertion A δ R).OrdinaryAddedBackgrounds := by
  refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
  intro i unused _
  refine ⟨recoverBackground A δ R i, ?_, ?_⟩
  · intro x _
    exact ((ContinuousLinearMap.proj _ : Space _ →L[ℝ] ℝ).analyticAt x).add analyticAt_const
  · intro x _ _
    change i ∉ range R.oldNode at unused
    simp only [insertion, expandedFlag]
    split
    · rename_i h; exact (unused h).elim
    · rfl

theorem inserted_centered (j : Fin ((R.scaleCount + 1) + n)) :
    j ∉ range (retained A δ R) → limit A δ R j = 0 := by
  refine Fin.addCases (fun i _ => ?_) (fun i h => ?_) j
  · exact Fin.append_left _ _ _
  · exact (h ⟨i,rfl⟩).elim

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

theorem log_expansion (a : ℕ) :
    constant A δ R + (∑ j, (Pi.single (remainderSlot A δ R) 1 : Space ((R.scaleCount + 1) + n)) j * ord A δ R a j) +
      (∑ j, R.exponent j * R.flag.sequence.scale a j) =
      -Real.log (δ.value (R.subsequence a)) := by
  have hx : δ.value (R.subsequence a) = Real.exp
      (-(∑ j, R.exponent j * R.flag.sequence.scale a j) - residualValue A δ R a) := by
    simpa [withFloor, addOrdinary, lateralSign, residualValue] using R.recovery a
  rw [hx, Real.log_exp]
  have sum : (∑ j, (Pi.single (remainderSlot A δ R) 1 : Space ((R.scaleCount + 1) + n)) j * ord A δ R a j) =
      residualValue A δ R a - constant A δ R := by
    rw [Finset.sum_eq_single (remainderSlot A δ R)]
    · simp [ord, remainderSlot, bounded]
    · intro i _ ne
      rw [Pi.single_eq_of_ne ne, zero_mul]
    · simp
  rw [sum]
  ring

#print axioms inserted_backgrounds
#print axioms log_expansion

end Hilbert16.CleanRoom.FloorPromotion
