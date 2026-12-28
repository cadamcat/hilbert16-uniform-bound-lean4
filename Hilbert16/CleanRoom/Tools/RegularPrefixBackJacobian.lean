import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PromotionBackwardJacobian
/-! # The bound for the physical back reading with exogenous inputs

The back reading of a regular physical chart is evaluated with
its old free coordinates fixed and its exogenous coordinates
appended unchanged. Its derivative has a fixed bound from the
physical derivative alone. Source: `05-elimination.tex:184–201,943–968`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap

variable {n k e : ℕ}

/-- The selected physical back reading, retaining all independent
exogenous inputs. -/
def retainedBack (back : Space (n+k) → Space n) (free : Space k) (x : Space (n+e)) : Space (n+e) :=
  Fin.append (back (Fin.append (sourceBlock x) free)) (unknownBlock x)

/-- Its norm bound includes the original physical derivative and
the identity on the retained exogenous block. -/
theorem retainedBack_derivative (back : Space (n+k) → Space n) (free : Space k) (z : Space (n+e))
    (smooth : DifferentiableAt ℝ back (Fin.append (sourceBlock z) free)) :
    DifferentiableAt ℝ (retainedBack back free) z ∧
      ‖fderiv ℝ (retainedBack back free) z‖ ≤ ‖fderiv ℝ back (Fin.append (sourceBlock z) free)‖ + 1 := by
  let pack := (appendCoordinates n e).toContinuousLinearEquiv
  let out := (appendCoordinates n k).toContinuousLinearEquiv
  let first := fst ℝ (Space n) (Space e) ∘L pack.symm.toContinuousLinearMap
  let second := snd ℝ (Space n) (Space e) ∘L pack.symm.toContinuousLinearMap
  let P := out.toContinuousLinearMap ∘L inl ℝ (Space n) (Space k) ∘L first
  let D := fderiv ℝ back (Fin.append (sourceBlock z) free)
  let J := pack.toContinuousLinearMap ∘L (D ∘L P).prod second
  have part (x : Space (n+e)) : ‖first x‖ ≤ ‖x‖ ∧ ‖second x‖ ≤ ‖x‖ := by
    have eq := (appendCoordinates n e).symm.norm_map x
    rw [Prod.norm_def] at eq
    exact ⟨(le_max_left _ _).trans_eq eq,(le_max_right _ _).trans_eq eq⟩
  have pNorm (x : Space (n+e)) : ‖P x‖ ≤ ‖x‖ := by
    change ‖appendCoordinates n k (first x, (0 : Space k))‖ ≤ ‖x‖
    rw [LinearIsometryEquiv.norm_map,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact (part x).1
  have pre : HasFDerivAt (fun x : Space (n+e) => Fin.append (sourceBlock x) free) P z := by
    have read : (fun x : Space (n+e) => Fin.append (sourceBlock x) free) =
        fun x => P x + Fin.append (0 : Space n) free := by
      funext x j
      induction j using Fin.addCases <;>
        simp [P,out,first,pack,appendCoordinates,Fin.appendEquiv,sourceBlock] <;> rfl
    rw [read]
    exact P.hasFDerivAt.add_const _
  have hder : HasFDerivAt (retainedBack back free) J z :=
    pack.toContinuousLinearMap.hasFDerivAt.comp z ((smooth.hasFDerivAt.comp z pre).prodMk second.hasFDerivAt)
  refine ⟨hder.differentiableAt,?_⟩
  rw [hder.fderiv]
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  change ‖appendCoordinates n e (D (P x), second x)‖ ≤ (‖D‖+1) * ‖x‖
  rw [LinearIsometryEquiv.norm_map,Prod.norm_def]
  apply max_le
  · calc
      ‖D (P x)‖ ≤ ‖D‖ * ‖P x‖ := D.le_opNorm _
      _ ≤ ‖D‖ * ‖x‖ := mul_le_mul_of_nonneg_left (pNorm x) (norm_nonneg _)
      _ ≤ (‖D‖+1) * ‖x‖ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  · exact (part x).2.trans (by nlinarith [norm_nonneg D,norm_nonneg x])

#print axioms retainedBack_derivative

end Hilbert16.CleanRoom
