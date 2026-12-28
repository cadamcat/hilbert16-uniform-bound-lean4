import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Calibration
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OpeningWidthSites
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseWidth
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ShiftStore
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.QuietAnchorReading
import Hilbert16.CleanRoom.Tools.QuietWidthReading
import Hilbert16.CleanRoom.Tools.ThicknessReferenceCalibration
import Hilbert16.CleanRoom.UnchangedSteps
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.CleanRoom.WidthTuples
/-! # The actual initial pending thickness in the lifted history

The preliminary reverse stores and the selected opening retain the
prescribed width and the actual transverse coordinate. Its ratio to
the fixed power tends to zero on that opening's own clock. The
first structural operation is consequently the prescribed pending
thickness. Source: `05-elimination.tex:233–245,636–659,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The initial pending thickness is at its actual chronological
boundary, with the original width read on the exact opening. -/
theorem orderedThrough.pending_opening (calculus : Packages.FormulaPacketClosure source)
    (history : R.orderedThrough V C.changes.length)
    {d l : ℕ} {c : Space l} {floor : ThicknessFloor d l I.m I.k}
    (mode : R.mode = .thickness c 0 floor)
    (small : ∀ N : ℕ, ∀ᶠ i in atTop, |R.physicalWidth i| ≤ (R.width.current I (I.anchors.point i))^N) :
    PendingFloor V R.width 0 := by
  obtain ⟨_,_,depth,extra,perm,rest,_,_,stores,changes,_⟩ := history
  let xs := reverseBlock J.n (I.d+1) I.m I.k depth ++ extra
  have allStores (q) (hq : q ∈ xs) : ∃ (d l : ℕ) (f : PacketFormula d l I.m I.k), q=.store f := by
    rcases List.mem_append.mp hq with first | second
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp first
      exact ⟨_,_,_,rfl⟩
    · exact (stores q second).isStore
  let floor' : ThicknessFloor (d+xs.length) l I.m I.k := ⟨floor.width.shift xs.length,floor.power,floor.positive⟩
  have split : V.changes = xs ++ .select :: .thickness c 0 floor' :: (perm ++ [.select,.adjust] ++ rest) := by
    have size : xs.length = I.d+1+extra.length := by simp only [xs,reverseBlock,List.length_append,List.length_ofFn] <;> omega
    have stored : R.mode.withStored (I.d+1+extra.length) = .thickness c 0 floor' := by
      rw [← size,mode]
      rfl
    rw [changes,stored]
    simp only [xs,List.append_assoc,List.cons_append,List.nil_append]
  let j := xs.length+1
  let U := V.stage j
  have len : (xs++[Change.select]).length=j := by simp [j]
  have pre : V.changes.take j = xs++[Change.select] := by
    rw [← len,show V.changes=(xs++[.select]) ++ .thickness c 0 floor' :: (perm ++ [.select,.adjust] ++ rest) from by simpa [List.append_assoc] using split,List.take_left]
  have inactive : xs.filterMap Change.shape=[] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun s hs => ?_
    obtain ⟨q,hq,eq⟩ := List.mem_filterMap.mp hs
    obtain ⟨_,_,_,rfl⟩ := allStores q hq
    cases eq
  have zero : V.structuralIndex j=0 := by
    rw [Segment.structuralIndex,pre,List.filterMap_append,inactive]
    rfl
  have get : V.changes[j]?=some (.thickness c 0 floor') := by
    rw [split,List.getElem?_append_right (by dsimp [j]; omega),show j-xs.length=1 by dsimp [j]; omega]
    rfl
  have bound : j ≤ V.changes.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp get).choose
  have same := V.sameInputs_initial bound zero
  obtain ⟨count,ord,flag,free,v,shift,reg,_⟩ := V.width_at_opening calculus R.regular split allStores
  have link := R.prescribed
  rw [mode] at link
  obtain ⟨hd,hn,_,unit⟩ := link
  have eq : HEq v floor'.width := shift.trans (Width.shift_heq hd.symm hn.symm rfl rfl R.width floor.width unit xs.length)
  have read := (V.earlier_stage j).shifted_width_read same count ord flag free shift
  have dim : U.n=l+1 := ord.trans hn.symm
  have memo : U.instructions.drop I.instructions.length = (xs++[Change.select]).flatMap Change.instructions := by
    rw [← V.stage_instructions j,pre,List.drop_left]
  have plain (i : Instruction) (hi : i ∈ U.instructions.drop I.instructions.length) : i.keepsInputs ∧ i ≠ .adjust := by
    rw [memo,List.flatMap_append,List.mem_append] at hi
    rcases hi with left | right
    · obtain ⟨q,hq,read⟩ := List.mem_flatMap.mp left
      obtain ⟨_,_,_,rfl⟩ := allStores q hq
      obtain rfl := List.mem_singleton.mp read
      exact ⟨trivial,by intro eq; cases eq⟩
    · have eq : i = .select := by simpa [Change.instructions] using right
      subst i
      exact ⟨trivial,by intro eq; cases eq⟩
  let h := V.earlier_stage j
  have anchors := h.anchors_of_quiet (fun i hi => (plain i hi).1) (fun ha => (plain .adjust ha).2 rfl)
  have widthAt (a : ℕ) : v.current U (U.anchors.point a) = R.width.current I (I.anchors.point (I.indexAt U h a)) := by
    have read' := read (U.anchors.admissible a)
    change v.current U (U.anchors.point a) = R.width.current I (I.inputAt U h (U.anchors.point a)) at read'
    rwa [anchors a] at read'
  have transverse (a : ℕ) : U.anchors.point a (Fin.castAdd U.k (Fin.cast dim.symm (Fin.last l))) = R.physicalWidth (I.indexAt U h a) := by
    let i := Fin.castAdd I.k (Fin.cast R.augmented.1.symm (Fin.last J.n))
    have value := congrFun (anchors a) i
    obtain ⟨_,sz,map⟩ := same
    rw [map] at value
    have pos : Fin.cast sz i = Fin.castAdd U.k (Fin.cast dim.symm (Fin.last l)) := by
      apply Fin.ext
      simp only [i,Fin.val_cast,Fin.val_castAdd,Fin.val_last]
      have arity := R.augmented.1
      omega
    rw [pos] at value
    exact value
  have small' : ∀ᶠ a in atTop, |U.anchors.point a (Fin.castAdd U.k (Fin.cast dim.symm (Fin.last l)))| ≤
      v.current U (U.anchors.point a)^(floor.power+1) := by
    filter_upwards [(Endpoint.indexAt_strictMono h).tendsto_atTop.eventually (small (floor.power+1))] with a ha
    rw [widthAt,transverse]
    exact ha
  have ratio := tendsto_thickness floor.power reg.vanishes.1 reg.vanishes.2 small'
  right
  refine ⟨j,d+xs.length,l,c,0,floor',Nat.zero_le _,?_,get,h,v,eq,read,rfl,dim,ratio⟩
  rw [zero]
  rfl

#print axioms orderedThrough.pending_opening

end Hilbert16.CleanRoom.LiftRequest
