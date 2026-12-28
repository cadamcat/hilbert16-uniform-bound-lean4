import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
/-! # The old label at a cut of the refined nodes

A cut of the refined nodes can be a band or the end of the flag. The old
label at the cut contains the retained entries before it.
Source: `03-separation.tex:113–118`, `04-calculus.tex:245–268,1107–1124`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

variable {m M : ℕ}

/-- The old label at a cut: its depth counts the retained nodes before the
cut and its entries are the retained entries. -/
def CutContinuation (node : Fin m ↪o Fin M) (J : ℕ) (β : Space J) (α : PacketLabel m) : Prop :=
  (∀ i : Fin m, i.val < α.1.val ↔ (node i).val < J) ∧
  ∀ i : Fin α.1.val, ∀ h : (node ⟨i.val, i.isLt.trans_le (Nat.le_of_lt_succ α.1.isLt)⟩).val < J,
    α.2 i = β ⟨_, h⟩

/-- Every prefix at a band has its old label: the retained nodes before the
band are an initial segment. Source: `04-calculus.tex:1107–1124`. -/
theorem exists_cutContinuation (node : Fin m ↪o Fin M) (j : Fin M) (β : Space j.val) :
    ∃ α : PacketLabel m, CutContinuation node j.val β α := by
  classical
  let stops (d : ℕ) := d = m ∨ ∃ i : Fin m, i.val = d ∧ ¬ node i < j
  have hasStop : ∃ d, stops d := ⟨m,Or.inl rfl⟩
  let d := Nat.find hasStop
  have bound : d ≤ m := Nat.find_min' hasStop (Or.inl rfl)
  have before (i : Fin m) : i.val < d ↔ node i < j := by
    constructor
    · intro hi
      by_contra outside
      exact (Nat.not_le_of_lt hi) (Nat.find_min' hasStop (Or.inr ⟨i,rfl,outside⟩))
    · intro hi
      by_contra! deeper
      rcases Nat.find_spec hasStop with last | ⟨first,atDepth,outside⟩
      · change d = m at last
        rw [last] at deeper
        exact (Nat.not_le_of_lt i.isLt) deeper
      · have order : first ≤ i := by
          change first.val ≤ i.val
          rw [atDepth]
          exact deeper
        exact outside ((node.monotone order).trans_lt hi)
  let c : Space d := fun i => β ⟨_,(before ⟨i.val,i.isLt.trans_le bound⟩).mp i.isLt⟩
  exact ⟨⟨⟨d,Nat.lt_succ_iff.mpr bound⟩,c⟩,before,fun _ _ => rfl⟩

#print axioms exists_cutContinuation

end Hilbert16.OneRateLayers
