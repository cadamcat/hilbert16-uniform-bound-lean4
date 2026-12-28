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
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StableStep
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PromotionSectionPrefix
/-! # The unique parent of the selected zero section

A chronology ending in one restriction followed only by cofinal
selections identifies its immediate parent uniquely. Two readings
of this restriction through different retained prefixes therefore
refer to the same actual endpoint. Source: `05-elimination.tex:233–269,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionOf
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {W J W' J' Z : Endpoint source}

private theorem last_restrict_le {x y : List Instruction} {a b : ℕ} {u v : List Instruction}
    (eq : x ++ [.restrict a] ++ u = y ++ [.restrict b] ++ v)
    (selected : ∀ i ∈ u, i = .select) : y.length ≤ x.length := by
  by_contra! h
  have atRight : (y ++ [.restrict b] ++ v)[y.length]? = some (.restrict b) := by
    rw [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  rw [← eq,List.getElem?_append_right (by simp; omega)] at atRight
  obtain ⟨index,read⟩ := List.getElem?_eq_some_iff.mp atRight
  have eq := selected _ (List.getElem_mem index)
  rw [read] at eq
  cases eq

/-- The immediate parent and the immediate section recovered from
any occurrence of this selected restriction are the actual same
two earlier endpoints. -/
theorem selected_parent_unique (h : SectionOf W J) (h' : SectionOf W' J')
    (pick : J.Earlier Z) (pick' : J'.Earlier Z) (u v : List Instruction)
    (steps : Z.instructions = J.instructions ++ u) (steps' : Z.instructions = J'.instructions ++ v)
    (only : ∀ i ∈ u, i = .select) (only' : ∀ i ∈ v, i = .select) : W = W' ∧ J = J' := by
  have eq : W.instructions ++ [.restrict J.n] ++ u = W'.instructions ++ [.restrict J'.n] ++ v := by
    rw [← h.2.2.2.2,← h'.2.2.2.2,← steps,← steps']
  have len : W.instructions.length = W'.instructions.length := le_antisymm (last_restrict_le eq.symm only') (last_restrict_le eq only)
  have path : W.path.length = W'.path.length := by simpa only [Endpoint.instructions,List.length_map] using len
  have pathJ : J.path.length = J'.path.length := by
    rw [Endpoint.one_step_length h.2.2.2.2,Endpoint.one_step_length h'.2.2.2.2,path]
  exact ⟨((h.2.2.2.1.trans pick).atStep_length).symm.trans (by rw [path]; exact (h'.2.2.2.1.trans pick').atStep_length),
    pick.atStep_length.symm.trans (by rw [pathJ]; exact pick'.atStep_length)⟩

#print axioms selected_parent_unique

end Hilbert16.CleanRoom.SectionOf
