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
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SingleChange
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StableStep
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.CompletedCommonFields
import Hilbert16.CleanRoom.Tools.CompletedCommonSteps
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.CleanRoom.Transport
/-! # The corresponding actual zero sections of related parents -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U V J K : Endpoint source}

/-- A single recorded instruction of an actual history has its
actual step witness at the specified endpoints. -/
theorem Endpoint.Earlier.actual_single {i : Instruction} (h : U.Earlier V)
    (read : V.instructions = U.instructions ++ [i]) : ActualStep U V i := by
  obtain ⟨step,prior⟩ := Segment.last_instruction h read
  have act := V.each_actual _ _ step
  rw [prior,show V.path.length-1+1 = V.path.length by
    have := Endpoint.one_step_length read; omega,V.atStep_length] at act
  exact act

/-- A direct zero section has the identity reference clock. -/
theorem ActualStep.section_clock {i : Instruction} {a : ℕ} (step : ActualStep U V i)
    (read : i = .restrict a) (h : U.Earlier V) : U.indexAt V h = id := by
  cases step
  case move l c M ok points =>
    exact U.history.move_indexAt M ok points h
  all_goals cases read

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two actual direct sections of corresponding parents have the
same calculated real fields along their common admitted regimes.
Their references are the corresponding selected parent references
with the same coordinate removed. -/
theorem Endpoint.compared_direct_sections {a : ℕ}
    (old : U.Earlier J) (oldList : J.instructions = U.instructions ++ [.restrict a])
    (new : V.Earlier K) (newList : K.instructions = V.instructions ++ [.restrict a])
    {t : ℕ → ℕ} (parent : U.ComparedFieldsAt V (U.anchors.point ∘ t) t) :
    J.ComparedFieldsAt K (J.anchors.point ∘ t) t := by
  have fields := (old.actual_single oldList).commonFields (new.actual_single newList)
    (Endpoint.CommonFields.of_compared parent) (Or.inl rfl)
  have oldTime := (old.actual_single oldList).section_clock rfl old
  have newTime := (new.actual_single newList).section_clock rfl new
  obtain ⟨Tag,Z,B,H,rfl,parentFree,points,clock,common⟩ := parent
  obtain ⟨Tag',Z',B',H',rfl,common'⟩ := fields
  obtain ⟨dim,dimJ,free,_,_⟩ := Endpoint.restrict_inputAt old oldList
  have pt : B'.point = J.anchors.point ∘ t := by
    funext q j
    by_cases small : j.val < a
    · let i : Fin (U.n+U.k) := ⟨j.val,by omega⟩
      have readOld := Endpoint.restrict_anchors old oldList (t q) i j (Or.inl ⟨small,rfl⟩)
      have readNew := Endpoint.restrict_anchors new newList q i j (Or.inl ⟨small,rfl⟩)
      rw [oldTime] at readOld
      rw [newTime] at readNew
      change B.point q i = B'.point q j at readNew
      rw [points] at readNew
      exact readNew.symm.trans readOld
    · have large : a ≤ j.val := by omega
      let i : Fin (U.n+U.k) := ⟨j.val+1,by have lt := j.isLt; omega⟩
      have pos : (a < i.val ∧ j.val+1 = i.val) := ⟨by dsimp [i]; omega,rfl⟩
      have readOld := Endpoint.restrict_anchors old oldList (t q) i j (Or.inr pos)
      have readNew := Endpoint.restrict_anchors new newList q i j (Or.inr pos)
      rw [oldTime] at readOld
      rw [newTime] at readNew
      change B.point q i = B'.point q j at readNew
      rw [points] at readNew
      exact readNew.symm.trans readOld
  have clock' : H'.endpoint.index = J.index ∘ t := by
    rw [new.index_eq,newTime,Function.comp_id,clock,old.index_eq,oldTime,Function.comp_id]
  have free' : H'.oldFree = J.oldFree := by
    obtain ⟨hk,oldFree⟩ := old.oldFree
    obtain ⟨hk',newFree⟩ := new.oldFree
    ext j
    have val := congrArg Fin.val (oldFree j)
    have val' := congrArg Fin.val (newFree j)
    change (Fin.cast hk' (H.oldFree j)).val = (H'.oldFree j).val at val'
    rw [parentFree] at val'
    simp only [Fin.val_cast] at val val'
    exact val'.symm.trans val
  exact ⟨Tag',Z',B',H',rfl,free',pt,clock',common'⟩

#print axioms Endpoint.Earlier.actual_single
#print axioms ActualStep.section_clock
#print axioms Endpoint.compared_direct_sections

end Hilbert16.CleanRoom
