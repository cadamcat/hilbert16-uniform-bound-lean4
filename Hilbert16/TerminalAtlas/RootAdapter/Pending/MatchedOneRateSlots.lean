import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
/-! # The retained slots in a one-rate presentation

The clock, leading product and inverse-clock slots keep their numbers.
The ratio slot of an old node is sent to the ratio slot of its image.
Source: `04-calculus.tex:1107–1124`, `07-regular.tex:433–459`. -/

set_option autoImplicit false

namespace Hilbert16.OneRateLayers

variable {m M : ℕ}

/-- The selected one-rate argument slots under an insertion of nodes. -/
def oneRateRetainedSlots (node : Fin m ↪o Fin M) : Fin (m + 3) ↪ Fin (M + 3) where
  toFun t := if h : t.val < 3 then ⟨t.val, by omega⟩
    else ⟨(node (layerRatioNode t (Nat.le_of_not_gt h))).val + 3, by omega⟩
  inj' := by
    intro t u same
    apply Fin.ext
    by_cases ht : t.val < 3 <;> by_cases hu : u.val < 3
    · have eq := congrArg Fin.val same
      simpa only [dite_eq_left ht, dite_eq_left hu] using eq
    · have eq := congrArg Fin.val same
      simp only [dite_eq_left ht, dite_eq_right hu] at eq
      omega
    · have eq := congrArg Fin.val same
      simp only [dite_eq_right ht, dite_eq_left hu] at eq
      omega
    · have eq := congrArg Fin.val same
      simp only [dite_eq_right ht, dite_eq_right hu] at eq
      have nodeEq : node (layerRatioNode t (Nat.le_of_not_gt ht)) =
          node (layerRatioNode u (Nat.le_of_not_gt hu)) := Fin.ext (by omega)
      have raw := congrArg Fin.val (node.injective nodeEq)
      change t.val - 3 = u.val - 3 at raw
      omega

private theorem oneRateRetainedSlots_of_lt (node : Fin m ↪o Fin M) (t : Fin (m + 3))
    (small : t.val < 3) : oneRateRetainedSlots node t = ⟨t.val, by omega⟩ := by
  change (oneRateRetainedSlots node).toFun t = _
  simp only [oneRateRetainedSlots, dite_eq_left small]

@[simp] theorem oneRateRetainedSlots_zero (node : Fin m ↪o Fin M) :
    oneRateRetainedSlots node 0 = 0 := by
  rw [oneRateRetainedSlots_of_lt node _ (by simp)]
  rfl

@[simp] theorem oneRateRetainedSlots_one (node : Fin m ↪o Fin M) :
    oneRateRetainedSlots node 1 = 1 := by
  rw [oneRateRetainedSlots_of_lt node _ (by simp)]
  rfl

@[simp] theorem oneRateRetainedSlots_two (node : Fin m ↪o Fin M) :
    oneRateRetainedSlots node 2 = 2 := by
  have old : (2 : Fin (m + 3)).val = 2 := by
    change 2 % (m + 3) = 2
    exact Nat.mod_eq_of_lt (by omega : 2 < m + 3)
  have new : (2 : Fin (M + 3)).val = 2 := by
    change 2 % (M + 3) = 2
    exact Nat.mod_eq_of_lt (by omega : 2 < M + 3)
  rw [oneRateRetainedSlots_of_lt node _ (by rw [old]; decide)]
  exact Fin.ext (old.trans new.symm)

@[simp] theorem oneRateRetainedSlots_layerRatioIndex (node : Fin m ↪o Fin M) (i : Fin m) :
    oneRateRetainedSlots node (layerRatioIndex i) = layerRatioIndex (node i) := by
  have large : ¬ (layerRatioIndex i).val < 3 := by
    change ¬ i.val + 3 < 3
    omega
  have same : layerRatioNode (layerRatioIndex i) (Nat.le_of_not_gt large) = i := by
    apply Fin.ext
    change i.val + 3 - 3 = i.val
    omega
  change (oneRateRetainedSlots node).toFun (layerRatioIndex i) = _
  simp only [oneRateRetainedSlots]
  rw [dite_eq_right large]
  apply Fin.ext
  exact congrArg (fun l : Fin m => (node l).val + 3) same

@[simp] theorem oneRateRetainedSlots_stableRatioIndex (node : Fin m ↪o Fin M) (i : Fin m) :
    oneRateRetainedSlots node (stableRatioIndex i) = stableRatioIndex (node i) :=
  oneRateRetainedSlots_layerRatioIndex node i

/-- Each slot is one of the three distinguished slots or a node's ratio slot. -/
theorem oneRateSlot_cases (t : Fin (m + 3)) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ ∃ i : Fin m, t = layerRatioIndex i := by
  by_cases first : t.val < 3
  · have cases : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
    rcases cases with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · refine Or.inr (Or.inr (Or.inr ⟨layerRatioNode t (Nat.le_of_not_gt first), Fin.ext ?_⟩))
    change t.val = t.val - 3 + 3
    omega

/-- Each stable slot is distinguished or is the ratio slot of a node. -/
theorem oneRateSlot_cases_stable (t : Fin (m + 3)) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ ∃ i : Fin m, t = stableRatioIndex i :=
  oneRateSlot_cases t

#print axioms oneRateRetainedSlots
#print axioms oneRateRetainedSlots_of_lt
#print axioms oneRateRetainedSlots_zero
#print axioms oneRateRetainedSlots_one
#print axioms oneRateRetainedSlots_two
#print axioms oneRateRetainedSlots_layerRatioIndex
#print axioms oneRateRetainedSlots_stableRatioIndex
#print axioms oneRateSlot_cases
#print axioms oneRateSlot_cases_stable

end Hilbert16.OneRateLayers
