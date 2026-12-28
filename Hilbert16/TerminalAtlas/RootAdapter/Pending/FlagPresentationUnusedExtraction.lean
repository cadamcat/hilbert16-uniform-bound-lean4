import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.LaterArgumentBounds
/-! # Exact extraction across an unused flag coordinate

If every argument exponent vanishes at a coordinate, that coordinate
starts no small argument. Its zero extension therefore leaves the
Taylor point, matching multi-indices and shift factors unchanged.
Source: `04-calculus.tex:245–268,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint
open scoped BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- The selected presentation has the same extraction room and raw
function across a coordinate unused by all of its arguments. -/
theorem FlagPresentation.extract_snoc_zero_of_unused (P : FlagPresentation E)
    (j : Fin m) (unused : ∀ t, P.exponent t j = 0) (a : Space j.val) :
    P.extractDomain (j.val + 1) = P.extractDomain j.val ∧
    P.extract (j.val + 1) j.isLt (Fin.snoc a 0) = P.extract j.val j.isLt.le a := by
  classical
  have sameEarly (t : Fin P.count) : P.Early (j.val + 1) t ↔ P.Early j.val t := by
    have noFirst : flagFirstIndex (P.exponent t) ≠ j.val := by
      intro eq
      have index : (⟨flagFirstIndex (P.exponent t), flagFirstIndex_lt_of_pos (P.exponent_positive t)⟩ : Fin m) = j :=
        Fin.ext eq
      have positive := exponent_pos_at_flagFirstIndex (P.exponent_positive t)
      rw [index, unused t] at positive
      exact (lt_irrefl (0 : ℝ)) positive
    simp only [FlagPresentation.Early]
    omega
  have samePoint (x : ComplexSpace (n + k)) : P.pointAt (j.val + 1) x = P.pointAt j.val x := by
    simp only [FlagPresentation.pointAt, sameEarly]
  have sameMatches (β : Fin P.count → ℕ) :
      P.Matches (j.val + 1) j.isLt (Fin.snoc a 0) β ↔ P.Matches j.val j.isLt.le a β := by
    constructor
    · intro h
      refine ⟨fun t notEarly => h.1 t ((sameEarly t).not.mpr notEarly), ?_⟩
      intro l
      simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using h.2 l.castSucc
    · intro h
      refine ⟨fun t notEarly => h.1 t ((sameEarly t).not.mp notEarly), ?_⟩
      intro l
      refine Fin.lastCases ?_ (fun u => ?_) l
      · simp only [Fin.snoc_last, Fin.val_last]
        exact Finset.sum_eq_zero fun t _ => by simp [unused t]
      · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using h.2 u
  have sameShifted (x : ComplexSpace (n + k)) (t : Fin P.count) :
      P.shifted (j.val + 1) t x = P.shifted j.val t x := by
    unfold FlagPresentation.shifted flagShiftFrom
    congr 3
    apply Finset.sum_congr rfl
    intro i _
    by_cases atNode : i = j
    · subst i
      simp [unused t]
    · have value : i.val ≠ j.val := fun eq => atNode (Fin.ext eq)
      have later : j.val + 1 ≤ i.val ↔ j.val ≤ i.val := by omega
      simp only [later]
  constructor
  · ext x
    simp only [FlagPresentation.extractDomain, Set.mem_ofPred_eq, samePoint]
  · funext x
    simp only [FlagPresentation.extract, sameMatches, samePoint, sameShifted]

#print axioms FlagPresentation.extract_snoc_zero_of_unused

end Hilbert16.OneRateLayers
