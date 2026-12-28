import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
/-! # Scalar names on a chart with the same finite recipe

At equal scalar counts the ordered scalar map keeps every numerical position,
so a name of the starting chart is read at the same position of the completed
chart, also after a preceding plain block.
Source: `05-elimination.tex:233–239,254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X W I J E : Endpoint source}

theorem Retention.slot_val (p : Retention X I) (count : X.d = I.d) (i : Fin (X.d+1)) :
    (p.slot i).val = i.val := by
  rw [p.slot_eq_cast count,Fin.val_cast]

namespace Segment

theorem outputSlot_val (C : Segment X I E) (count : X.d = I.d) (i : Fin (X.d+1)) (h : X.d ≤ E.d) :
    (C.outputSlot i h).val = i.val :=
  C.retention.slot_val count i

/-- A segment starting on the given chart has its literal start. -/
theorem Plain.literal {C : Segment X X E} (plain : C.Plain) : C.retention.LiteralStart C.clock :=
  Or.inl ⟨rfl,heq_of_eq plain.1,plain.2⟩

theorem Plain.outputSlot_val {C : Segment X X E} (plain : C.Plain) (i : Fin (X.d+1)) (h : X.d ≤ E.d) :
    (C.outputSlot i h).val = i.val := by
  change (C.retention.slot i).val = i.val
  rw [plain.1]
  rfl

/-- After a plain block the scalar names of a literal retest agree with
those of the retested continuation of that block. -/
theorem replay_slots (B : Segment X X W) (V : Segment X I J) (S : Segment W J E) (plain : B.Plain)
    (upper : X.d = I.d) (lower : W.d = J.d) (h : X.d ≤ W.d) (i : Fin (X.d+1)) :
    (V.retention.slot i).val = (S.retention.slot (B.outputSlot i h)).val :=
  (V.retention.slot_val upper i).trans
    ((plain.outputSlot_val i h).symm.trans (S.retention.slot_val lower _).symm)

/-- A plain continuation reads the name already selected by its prefix. -/
theorem extend_outputSlot_of_plain (C : Segment X I W) (D : Segment W W E) (plain : D.Plain)
    (i : Fin (X.d+1)) (h : X.d ≤ W.d) (h' : W.d ≤ E.d) (h'' : X.d ≤ E.d) :
    (C.extend D).outputSlot i h'' = D.outputSlot (C.outputSlot i h) h' :=
  Fin.ext (plain.outputSlot_val (C.outputSlot i h) h').symm

#print axioms outputSlot_val
#print axioms Plain.literal
#print axioms Plain.outputSlot_val
#print axioms replay_slots
#print axioms extend_outputSlot_of_plain

end Segment
end Hilbert16.CleanRoom
