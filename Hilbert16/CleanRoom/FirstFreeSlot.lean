import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.History
/-! # The first free scale differentiated by an independent word -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint

/-- The order on the scale nodes selects the first free
direction, regardless of the positions of its occurrences.
Source: `04-calculus.tex:588–605`. -/
theorem first_free_slot {m n k : ℕ} (F : FlagSignature m k)
    (w : List (ComplexDerivativeSlot (n+k))) :
    OrdinaryDerivativeWord w ∨ ∃ l, EarliestFreeDerivative (F := F) w l := by
  classical
  by_cases ordinary : OrdinaryDerivativeWord w
  · exact .inl ordinary
  right
  let S := Finset.univ.filter fun l : Fin k => ∃ b, (Fin.natAdd n l,b) ∈ w
  have member : S.Nonempty := by
    unfold OrdinaryDerivativeWord at ordinary
    push Not at ordinary
    obtain ⟨⟨j,b⟩,atSlot,large⟩ := ordinary
    induction j using Fin.addCases with
    | left i => exact False.elim (i.isLt.not_ge large)
    | right i => exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,atSlot⟩⟩
  obtain ⟨l,hl,minimal⟩ := Finset.exists_min_image S F.freeNode member
  exact ⟨l,(Finset.mem_filter.mp hl).2,fun j b mem =>
    minimal j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,mem⟩)⟩

#print axioms first_free_slot

end Hilbert16.CleanRoom.Calculation
