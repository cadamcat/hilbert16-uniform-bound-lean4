import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.ComparedHistoryNarrow
import Hilbert16.CleanRoom.Tools.CompletedCommonFields
import Hilbert16.CleanRoom.Tools.CompletedMatchedMotion
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.CleanRoom.Tools.StageCommonAlongSolve
import Hilbert16.CleanRoom.Tools.StageCommonAlongSteps
import Hilbert16.CleanRoom.Transport
/-! # Common fields through corresponding actual operations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Instruction

/-- Two corresponding instructions may choose different admitted
product rooms for their cuts. Every other recorded operation is
the same. -/
def commonCalculation (i j : Instruction) : Prop :=
  i = j ∨ (∃ (n k : ℕ) (U U' : Set (Space n)) (W W' : Set (Space k)),
    i = .narrow U W ∧ j = .narrow U' W')

end Instruction

private def motion : Instruction → Prop
  | .affine .. => True
  | .passive .. => True
  | .restrict .. => True
  | _ => False

private theorem move_motion {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c) :
    motion M.instruction := by cases M <;> trivial

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual corresponding calculations preserve the common real
field comparison. Their selections, adjustments and cut domains
may differ. The same implicit equations select corresponding
regular branches along each common admitted regime. -/
theorem ActualStep.commonFields {U V U' V' : Endpoint source} {i j : Instruction}
    (left : ActualStep U U' i) (right : ActualStep V V' j)
    (fields : U.CommonFields V) (same : i.commonCalculation j) : U'.CommonFields V' := by
  have move : motion i ↔ motion j := by
    rcases same with rfl | ⟨_,_,_,_,_,_,rfl,rfl⟩ <;> rfl
  have moveEq : motion i → i = j := by
    intro hm
    rcases same with h | ⟨_,_,_,_,_,_,hi,hj⟩
    · exact h
    · rw [hi] at hm
      exact False.elim hm
  cases left <;> cases right
  all_goals try (simp only [move_motion] at move)
  all_goals try (simp [motion] at move)
  all_goals try (simp [Instruction.commonCalculation] at same)
  case absorb.absorb =>
    rename_i f adm ok pos can f' adm' ok' pos' can'
    obtain ⟨Tag,Z,B,H,rfl,common⟩ := fields
    obtain rfl := eq_of_heq same.2.2.2.2
    exact ⟨Tag,Stage.store Z B f ok' can',_,H.absorb f adm' ok' pos' can',rfl,
      U.history.store_common_along H common f adm ok pos can adm' ok' pos' can'⟩
  case move.move =>
    rename_i l c M ok points l' c' M' ok' points'
    obtain ⟨Tag,Z,B,H,rfl,common⟩ := fields
    have same' : M.instruction = M'.instruction := moveEq (move_motion M)
    obtain ⟨dim,base,map⟩ := M.equal_instruction_input (k := U.k) M' same'
    subst l'
    obtain rfl := eq_of_heq base
    exact ⟨Tag,M'.slots Z ok',_,H.move M' ok' points',rfl,
      U.history.move_common_along H common M M' ok ok' points points' (eq_of_heq map)⟩
  case solve.solve =>
    rename_i TE ME KE lE qE dE GE cE uE YE BE HE idxE regE okE sE strictE alongE
      TD MD KD lD qD dD GD cD uD YD BD HD idxD regD okD sD strictD alongD
    obtain ⟨dim,rootDim,count,base,root,idx⟩ := same
    subst lD
    subst qD
    subst dD
    obtain rfl := eq_of_heq base
    obtain rfl := eq_of_heq root
    obtain rfl := eq_of_heq idx
    obtain ⟨Tag,Z,B,H,eq,common⟩ := fields
    cases HD
    cases H
    cases eq
    rename_i oldFree chain
    let H' : StageHistory source Z B := ⟨oldFree,chain⟩
    let J' := (Stage.solveWithRaws Z B idxE H'.ready regD).get okD
    let final := H'.implicit idxE regD okD sD strictD alongD
    refine ⟨final.endpoint.Tag,final.endpoint.slots,final.endpoint.anchors,final,?_,?_⟩
    · rfl
    · exact (HE.solve_common_along H' common idxE regE regD okE okD).1
  case adjust.adjust =>
    rename_i off small fixed ok off' small' fixed' ok'
    obtain ⟨Tag,Z,B,H,rfl,common⟩ := fields
    exact ⟨Tag,Z,_,H.adjust off' small' fixed' ok',rfl,common⟩
  case narrow.narrow =>
    rename_i O W cut points O' W' cut' points'
    obtain ⟨Tag,Z,B,H,rfl,common⟩ := fields
    exact ⟨Tag,Stage.cut Z O' W' cut',_,H.narrow O' W' cut' points',rfl,
      U.history.narrow_common_along H common O W cut points O' W' cut' points'⟩
  case select.select =>
    rename_i s hs t ht
    exact (fields.select_left s hs).select_right t ht

#print axioms ActualStep.commonFields

end Hilbert16.CleanRoom
