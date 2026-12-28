import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.MatchedThicknessClock
import Hilbert16.CleanRoom.Tools.PromotionPhysicalPoints
/-! # The prescribed thickness on the selected common clock

A final selection pays the exact clock equation at the lower hits.
The ambient width and the retained names on both sections are
already fixed before that selection.
Source: `05-elimination.tex:636–673,870–909,943–949`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionOf

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I J D : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- Once the two lower sections are matched, the prescribed thickness
uses their retained name map on every selected accuracy member. -/
theorem matched_thickness_request (center : SectionOf X Y) (cut : SectionOf I J)
    (p : Retention X I) (s : ℕ → ℕ) (start : p.Starts s) (C : Segment Y J D)
    (ordinary : ∀ i : Fin Y.n, (p.ordinary (Fin.cast center.1.symm i.castSucc)).val =
      (C.retention.ordinary i).val)
    (transverse : (p.ordinary (Fin.cast center.1.symm (Fin.last Y.n))).val = J.n)
    (free : ∀ i, (p.free (Fin.cast center.2.1.symm i)).val = (C.retention.free i).val)
    (slots : ∀ i : Fin (Y.d+1), (p.slot (Fin.cast (congrArg Nat.succ center.2.2.1.symm) i)).val =
      (C.retention.slot i).val)
    (w : StageWidth I) (regular : w.Regular I) (moderate : w.moderateUnit I)
    (power : ℕ) (positive : 0 < power) :
    let sampledWidth := cast (congrArg (fun l => Width (I.d+1) l I.m I.k) cut.1) w
    ∃ (t : ℕ → ℕ) (ht : StrictMono t),
      let S := Segment.selectPrefix D t ht
      let Q := C.extend S
      ∀ L : Layout Q e r, ∃ R : LiftRequest X I L,
        R.center = center ∧ R.augmented = cut ∧ R.retention = p ∧ R.clock = s ∧
        R.width = w ∧ R.mode =
          .thickness (0 : Space J.n) 0 (⟨sampledWidth,power,positive⟩ : ThicknessFloor (I.d+1) J.n I.m I.k) ∧
        R.referenceIndex = I.indexAt J cut.2.2.2.1 ∘ J.indexAt D C.earlier ∘ t := by
  intro sampledWidth
  obtain ⟨t,ht,align⟩ := center.matched_lift_clock_on_tail cut p s start C
  let S := Segment.selectPrefix D t ht
  let Q := C.extend S
  have tick : D.indexAt _ S.earlier = t := D.history.subsequence_indexAt t ht S.earlier
  have time : Q.index = C.index ∘ t := by rw [Segment.extend_index,tick]
  have base : HEq I.b (Fin.append (0 : Space J.n) (0 : Space 1)) := by
    rw [cut.zero_parent_base]
    have zero : Fin.append (0 : Space J.n) (0 : Space 1) = 0 := by
      funext i
      induction i using Fin.addCases <;> simp
    rw [zero]
    exact (by rw [cut.1] : HEq (0 : Space I.n) (0 : Space (J.n+1)))
  refine ⟨t,ht,fun L => ?_⟩
  let R : LiftRequest X I L :=
    { center := center
      augmented := cut
      retention := p
      clock := s
      starts := start
      aligned := fun a => by
        change s (I.indexAt J cut.2.2.2.1 (J.indexAt _ (C.earlier.trans S.earlier) a)) =
          X.indexAt Y center.2.2.2.1 (Q.index a)
        rw [Endpoint.indexAt_trans C.earlier S.earlier,tick,time,Function.comp_apply]
        exact align a
      lower_inputs := ordinary
      transverse_input := transverse
      free_inputs := free
      lower_slots := slots
      mode := .thickness (0 : Space J.n) 0 (⟨sampledWidth,power,positive⟩ : ThicknessFloor (I.d+1) J.n I.m I.k)
      width := w
      prescribed := ⟨rfl,cut.1.symm,base,(cast_heq _ _).symm⟩
      regular := regular
      unit_moderate := moderate
      promotion_slot := by intro l d b p i eq; cases eq
      sensitivity := by intro l d b p i eq; cases eq }
  refine ⟨R,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  funext a
  change I.indexAt J cut.2.2.2.1 (J.indexAt _ (C.earlier.trans S.earlier) a) = _
  rw [Endpoint.indexAt_trans C.earlier S.earlier,tick]
  rfl

#print axioms matched_thickness_request

end Hilbert16.CleanRoom.SectionOf
