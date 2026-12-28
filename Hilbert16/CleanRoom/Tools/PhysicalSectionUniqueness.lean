import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
/-! # The unique zero section before the terminal selections

The projected history ends with a literal zero section followed by
selections. Therefore both its ambient regular chart and its zero
section are determined by the actual chronological positions.
Source: `05-elimination.tex:710–748,836–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {W J W' J' Z : Endpoint source}

private theorem section_not_after_selected (h : J.Earlier Z) (h' : J'.Earlier Z)
    (sect' : SectionOf W' J') (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (all : ∀ i ∈ tail, i = .select) :
    J'.path.length ≤ J.path.length := by
  by_contra! less
  have wl : J'.path.length = W'.path.length+1 := by
    simpa only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton] using
      congrArg List.length sect'.2.2.2.2
  have later : J.path.length ≤ W'.path.length := by omega
  have last : J'.instructions[W'.path.length]? = some (.restrict J'.n) := by
    rw [sect'.2.2.2.2,show W'.path.length = W'.instructions.length from (List.length_map _).symm,
      List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have lastZ : Z.instructions[W'.path.length]? = some (.restrict J'.n) := by
    rw [← h'.instructions_eq,List.getElem?_take_of_lt (by omega)] at last
    exact last
  rw [steps,List.getElem?_append_right (by simpa only [Endpoint.instructions,List.length_map] using later)] at lastZ
  have mem := List.mem_of_getElem? lastZ
  cases all _ mem

/-- The selected projected center determines its last actual
section step uniquely, and also the ambient chart before it. -/
theorem Earlier.unique_section_before_selects (h : J.Earlier Z) (h' : J'.Earlier Z)
    (sect : SectionOf W J) (sect' : SectionOf W' J')
    (tail : List Instruction) (steps : Z.instructions = J.instructions ++ tail) (all : ∀ i ∈ tail, i = .select)
    (tail' : List Instruction) (steps' : Z.instructions = J'.instructions ++ tail') (all' : ∀ i ∈ tail', i = .select) :
    J = J' ∧ W = W' := by
  have len : J.path.length = J'.path.length :=
    le_antisymm (section_not_after_selected h' h sect tail' steps' all') (section_not_after_selected h h' sect' tail steps all)
  have jEq : J = J' := h.atStep_length.symm.trans ((congrArg Z.atStep len).trans h'.atStep_length)
  have wlen : J.path.length = W.path.length+1 := by
    simpa only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton] using
      congrArg List.length sect.2.2.2.2
  have wlen' : J'.path.length = W'.path.length+1 := by
    simpa only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton] using
      congrArg List.length sect'.2.2.2.2
  have equal : W.path.length = W'.path.length := by omega
  have g : W.Earlier Z := sect.2.2.2.1.trans h
  have g' : W'.Earlier Z := sect'.2.2.2.1.trans h'
  exact ⟨jEq,g.atStep_length.symm.trans ((congrArg Z.atStep equal).trans g'.atStep_length)⟩

#print axioms Earlier.unique_section_before_selects

end Hilbert16.CleanRoom.Endpoint
