import Mathlib.Topology.Order.Basic
import Hilbert16.Preparation.Statements
/-!
# Scalar analytic cells

An analytic cylindrical cell in one real coordinate is an open set or
a singleton. Its zero-dimensional base has only one point, so all scalar
boundary functions are constant.
-/

namespace Hilbert16.Preparation

open Set

/-- A scalar analytic cell is open or consists of one point. -/
theorem IsAnalyticCell.isOpen_or_singleton {C : Set (Space 1)}
    (hC : IsAnalyticCell C) : IsOpen C ∨ ∃ a : Space 1, C = {a} := by
  have hinit (z : Space 1) : Fin.init z = (0 : Space 0) := Subsingleton.elim _ _
  have heval : Continuous (fun z : Space 1 => z (Fin.last 0)) := continuous_apply _
  cases hC with
  | graph hB f _hf _ha =>
      cases hB
      right
      refine ⟨(fun _ : Fin 1 => f 0), ?_⟩
      ext z
      change (Fin.init z ∈ univ ∧ z (Fin.last 0) = f (Fin.init z)) ↔
        z = (fun _ : Fin 1 => f 0)
      simp only [mem_univ, true_and, hinit]
      constructor
      · intro hz
        ext i
        rw [Fin.eq_zero i]
        exact hz
      · intro hz
        rw [hz]
  | band hB f g _hf _hg _haf _hag _hlt =>
      cases hB
      left
      convert (isOpen_Ioo : IsOpen (Ioo (f 0) (g 0))).preimage heval using 1
      ext z
      simp only [mem_ofPred_eq, mem_univ, true_and, hinit, mem_preimage, mem_Ioo]
  | upperRegion hB f _hf _ha =>
      cases hB
      left
      convert (isOpen_Ioi : IsOpen (Ioi (f 0))).preimage heval using 1
      ext z
      simp only [mem_ofPred_eq, mem_univ, true_and, hinit, mem_preimage, mem_Ioi]
  | lowerRegion hB f _hf _ha =>
      cases hB
      left
      convert (isOpen_Iio : IsOpen (Iio (f 0))).preimage heval using 1
      ext z
      simp only [mem_ofPred_eq, mem_univ, true_and, hinit, mem_preimage, mem_Iio]
  | cylinder hB =>
      cases hB
      left
      convert (isOpen_univ : IsOpen (univ : Set (Space 1))) using 1
      ext z
      simp only [mem_ofPred_eq, mem_univ]

end Hilbert16.Preparation
