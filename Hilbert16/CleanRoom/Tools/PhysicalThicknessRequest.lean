import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ReorderNear
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.CompletedComparedSection
import Hilbert16.CleanRoom.Tools.MatchedSectionGeometry
/-! # A thickness request on the actual matched physical sections -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} (L : Layout C e r)

/-- On a matched ambient pair, compared by a passive start with equal
counts, and its matched direct sections, the entire geometric part of
a thickness request is determined. The inherited section input embeddings and actual
reference clock are exactly those of the lower calculation. -/
theorem matched_thickness_request (secX : SectionOf X Y) (secI : SectionOf I J)
    (q : Retention X I) (starts : q.Starts id) (pass : q.Passive) (dcount : X.d = I.d)
    (insert : q.sameInsertion C.retention) (clock : C.clock = id)
    (w : StageWidth I) (regular : w.Regular I) (moderate : w.moderateUnit I)
    (u : Space 1) :
    ∃ (R : LiftRequest X I L) (floor : ThicknessFloor (I.d+1) J.n I.m I.k),
      R.center = secX ∧ R.augmented = secI ∧ R.retention = q ∧ R.clock = id ∧
      R.width = w ∧ R.mode = .thickness (0 : Space J.n) u floor ∧ floor.power = 1 := by
  let f : Width (I.d+1) (J.n+1) I.m I.k :=
    cast (congrArg (fun n => Width (I.d+1) n I.m I.k) secI.1) w
  let floor : ThicknessFloor (I.d+1) J.n I.m I.k := ⟨f,1,by decide⟩
  have sameWidth : HEq w f := HEq.symm (cast_heq _ _)
  have oldTime : X.indexAt Y secX.2.2.2.1 = id :=
    (secX.2.2.2.1.actual_single secX.2.2.2.2).section_clock rfl _
  have newTime : I.indexAt J secI.2.2.2.1 = id :=
    (secI.2.2.2.1.actual_single secI.2.2.2.2).section_clock rfl _
  obtain ⟨ordinary,last,free⟩ := q.matched_section_geometry C.retention secX secI pass insert
  have base : HEq I.b (Fin.append (0 : Space J.n) (0 : Space 1)) := by
    have read := (I.restrict_base secI.2.2.2.1 secI.2.2.2.2).1
    have eq : Fin.append (0 : Space J.n) (0 : Space 1) = (0 : Space (J.n+1)) := by
      funext i
      induction i using Fin.addCases <;> simp
    rw [eq]
    exact read
  let R : LiftRequest X I L :=
    { center := secX
      augmented := secI
      retention := q
      clock := id
      starts := starts
      aligned := fun a => by
        rw [oldTime,newTime]
        change J.indexAt D C.earlier a = C.clock (J.indexAt D C.earlier a)
        rw [clock]
        rfl
      lower_inputs := ordinary
      transverse_input := last
      free_inputs := free
      lower_slots := fun i => by
        have count : Y.d = J.d := secX.2.2.1.symm.trans (dcount.trans secI.2.2.1)
        rw [q.slot_eq_cast dcount,C.retention.slot_eq_cast count]
        rfl
      mode := .thickness (0 : Space J.n) u floor
      width := w
      prescribed := ⟨rfl,secI.1.symm,base,sameWidth⟩
      regular := regular
      unit_moderate := moderate
      promotion_slot := by intro l d b p ξ bad; cases bad
      sensitivity := by intro l d b p ξ bad; cases bad }
  exact ⟨R,floor,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms matched_thickness_request

end Hilbert16.CleanRoom.LiftRequest
