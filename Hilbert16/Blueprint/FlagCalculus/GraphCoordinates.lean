import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.TestedSheets
/-!
# Independent coordinates before an ordinary graph restriction

The old source inputs and independent unknown state are a linear
reordering of the ambient ordinary and retained free inputs.
-/

noncomputable section

namespace Hilbert16.Blueprint

/-- Recover both independent arguments of `ordinaryGraphInput`. -/
def ordinaryGraphPair {n k q : ℕ} (v : ComplexSpace ((n + q) + k)) :
    ComplexSpace (n + k) × ComplexSpace q :=
  (Fin.append (fun j => v (Fin.castAdd k (Fin.castAdd q j)))
    (fun j => v (Fin.natAdd (n + q) j)),
    fun j => v (Fin.castAdd k (Fin.natAdd n j)))

theorem ordinaryGraphPair_input {n k q : ℕ} (y : ComplexSpace (n + k))
    (x : ComplexSpace q) : ordinaryGraphPair (ordinaryGraphInput y x) = (y, x) := by
  apply Prod.ext
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [ordinaryGraphPair, ordinaryGraphInput]
  · funext j
    simp [ordinaryGraphPair, ordinaryGraphInput]

theorem ordinaryGraphInput_pair {n k q : ℕ} (v : ComplexSpace ((n + q) + k)) :
    ordinaryGraphInput (ordinaryGraphPair v).1 (ordinaryGraphPair v).2 = v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp [ordinaryGraphPair, ordinaryGraphInput]
  · simp [ordinaryGraphPair, ordinaryGraphInput]

/-- The original ordering of ordinary and free variables is retained
exactly, with continuous complex-linear inverse. -/
def ordinaryGraphEquiv (n k q : ℕ) :
    (ComplexSpace (n + k) × ComplexSpace q) ≃L[ℂ] ComplexSpace ((n + q) + k) :=
  { toLinearEquiv := {
    toFun := fun z => ordinaryGraphInput z.1 z.2
    invFun := ordinaryGraphPair
    left_inv := fun z => ordinaryGraphPair_input z.1 z.2
    right_inv := ordinaryGraphInput_pair
    map_add' := by
      intro z w
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
          simp [ordinaryGraphInput]
      · simp [ordinaryGraphInput]
    map_smul' := by
      intro c z
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
          simp [ordinaryGraphInput]
      · simp [ordinaryGraphInput]
    }
    continuous_toFun := by
      change Continuous (fun z : ComplexSpace (n + k) × ComplexSpace q =>
        ordinaryGraphInput z.1 z.2)
      unfold ordinaryGraphInput
      fun_prop
    continuous_invFun := by
      change Continuous (ordinaryGraphPair (n := n) (k := k) (q := q))
      unfold ordinaryGraphPair
      fun_prop }

@[simp] theorem ordinaryGraphEquiv_apply {n k q : ℕ}
    (z : ComplexSpace (n + k) × ComplexSpace q) :
    ordinaryGraphEquiv n k q z = ordinaryGraphInput z.1 z.2 := rfl

@[simp] theorem ordinaryGraphEquiv_symm_apply {n k q : ℕ}
    (v : ComplexSpace ((n + q) + k)) :
    (ordinaryGraphEquiv n k q).symm v = ordinaryGraphPair v := rfl

#print axioms ordinaryGraphPair
#print axioms ordinaryGraphPair_input
#print axioms ordinaryGraphInput_pair
#print axioms ordinaryGraphEquiv

end Hilbert16.Blueprint
