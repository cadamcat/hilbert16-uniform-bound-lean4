import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.MatchedThicknessRequest
import Hilbert16.CleanRoom.Tools.PromotionPhysicalPoints
/-! # A thickness request from two sections and an aligned comparison

On an ambient chart and its zero section, a comparison of the physical
chart with the ambient chart whose clock reads the lower clock exactly,
and which inserts the inputs of the lower section in their order with the
transverse input last, determines the geometric part of a thickness
request at any regular width with a moderate unit.
Source: `05-elimination.tex:233–252,254–262,383–400,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} (L : Layout C e r)

set_option backward.isDefEq.respectTransparency false in
/-- Two sections, a comparison with an exactly aligned clock and the
ordered insertion of the lower inputs give a thickness request at any
regular width with a moderate unit. -/
theorem of_sections (center : SectionOf X Y) (cut : SectionOf I J)
    (p : Retention X I) (s : ℕ → ℕ) (start : p.Starts s)
    (aligned : ∀ a, s (I.indexAt J cut.2.2.2.1 (J.indexAt D C.earlier a)) =
      X.indexAt Y center.2.2.2.1 (C.index a))
    (ordinary : ∀ i : Fin Y.n, (p.ordinary (Fin.cast center.1.symm i.castSucc)).val =
      (C.retention.ordinary i).val)
    (transverse : (p.ordinary (Fin.cast center.1.symm (Fin.last Y.n))).val = J.n)
    (free : ∀ i, (p.free (Fin.cast center.2.1.symm i)).val = (C.retention.free i).val)
    (slots : ∀ i : Fin (Y.d+1), (p.slot (Fin.cast (congrArg Nat.succ center.2.2.1.symm) i)).val =
      (C.retention.slot i).val)
    (w : StageWidth I) (regular : w.Regular I) (moderate : w.moderateUnit I)
    (power : ℕ) (positive : 0 < power) :
    ∃ R : LiftRequest X I L,
      R.center = center ∧ R.augmented = cut ∧ R.retention = p ∧ R.clock = s ∧ R.width = w ∧
      R.mode = .thickness (0 : Space J.n) 0
        (⟨cast (congrArg (fun l => Width (I.d+1) l I.m I.k) cut.1) w,power,positive⟩ :
          ThicknessFloor (I.d+1) J.n I.m I.k) := by
  have base : HEq I.b (Fin.append (0 : Space J.n) (0 : Space 1)) := by
    rw [cut.zero_parent_base]
    have zero : Fin.append (0 : Space J.n) (0 : Space 1) = 0 := by
      funext i
      induction i using Fin.addCases <;> simp
    rw [zero]
    exact (by rw [cut.1] : HEq (0 : Space I.n) (0 : Space (J.n+1)))
  let R : LiftRequest X I L :=
    { center := center
      augmented := cut
      retention := p
      clock := s
      starts := start
      aligned := aligned
      lower_inputs := ordinary
      transverse_input := transverse
      free_inputs := free
      lower_slots := slots
      mode := .thickness (0 : Space J.n) 0
        (⟨cast (congrArg (fun l => Width (I.d+1) l I.m I.k) cut.1) w,power,positive⟩ :
          ThicknessFloor (I.d+1) J.n I.m I.k)
      width := w
      prescribed := ⟨rfl,cut.1.symm,base,(cast_heq _ _).symm⟩
      regular := regular
      unit_moderate := moderate
      promotion_slot := by intro l d b p i eq; cases eq
      sensitivity := by intro l d b p i eq; cases eq }
  exact ⟨R,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms of_sections

end Hilbert16.CleanRoom.LiftRequest
