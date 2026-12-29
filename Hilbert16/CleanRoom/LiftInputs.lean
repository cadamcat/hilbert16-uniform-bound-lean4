import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.Admissibility
/-!
# The independent inputs of the Taylor lift

Pass to an ambient and a center history on the same augmented flag.
Projection to the center is a literal ordinary restriction in each
history. Calibration uses the desired physical point with the records
of the corrected center hit, before any inverse correction.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}

/-- Adjoin the physical zero to the old lower inputs. -/
def SectionOf (X Y : Endpoint source) : Prop :=
  X.n = Y.n + 1 ∧ X.k = Y.k ∧ X.d = Y.d ∧ X.Earlier Y ∧
  Y.instructions = X.instructions ++ [.restrict Y.n]

/-- A specified thickness or promotion with its actual first
coordinate replacement. The unit of a thickness is calculated before
the fresh variable is inserted. Source: `05-elimination.tex:233–241,345–352`. -/
inductive Transverse (m k e : ℕ) where
  | thickness {d n : ℕ} (b : Space n) (u : Space 1) (floor : ThicknessFloor d n m k)
  | promotion {n : ℕ} (d : ℕ) (b : Space n) (p : Promotion n m k) (ξ : Fin e)

namespace Transverse

def matchesWidth (I : Endpoint source) (w : StageWidth I) :
    Transverse I.m I.k e → Prop
  | .thickness (d := d) (n := n) b _ floor => d = I.d + 1 ∧ n + 1 = I.n ∧
      HEq I.b (Fin.append b (0 : Space 1)) ∧ HEq w floor.width
  | .promotion (n := n) d b p _ => d = I.d + 1 ∧ n + 1 = I.n ∧
      HEq I.b (Fin.append b (0 : Space 1)) ∧ HEq w (p.width (d := d))

end Transverse

/-- One prescribed ambient width over the actual zero section of
the augmented chart. The clock aligns the projected center and the
ambient points at which the hit is to be corrected.
Source: `05-elimination.tex:233–252,254–262,383–400`. -/
structure LiftRequest (X I : Endpoint source) {Y J D : Endpoint source}
    {C : Segment Y J D} (L : Layout C e r) where
  center : SectionOf X Y
  augmented : SectionOf I J
  retention : Retention X I
  clock : ℕ → ℕ
  starts : retention.Starts clock
  aligned : ∀ a, clock (I.indexAt J augmented.2.2.2.1 (J.indexAt D C.earlier a)) =
    X.indexAt Y center.2.2.2.1 (C.index a)
  lower_inputs : ∀ i : Fin Y.n,
    (retention.ordinary (Fin.cast center.1.symm i.castSucc)).val =
      (C.retention.ordinary i).val
  transverse_input : (retention.ordinary (Fin.cast center.1.symm (Fin.last Y.n))).val = J.n
  free_inputs : ∀ j, (retention.free (Fin.cast center.2.1.symm j)).val =
    (C.retention.free j).val
  /-- The literal sections identify the old scalar names on both charts. -/
  lower_slots : ∀ i : Fin (Y.d+1),
    (retention.slot (Fin.cast (congrArg Nat.succ center.2.2.1.symm) i)).val = (C.retention.slot i).val
  mode : Transverse I.m I.k e
  width : StageWidth I
  prescribed : mode.matchesWidth I width
  regular : width.Regular I
  unit_moderate : width.moderateUnit I
  promotion_slot : ∀ (l d : ℕ) (b : Space l) (p : Promotion l I.m I.k) (ξ : Fin e),
    mode = .promotion d b p ξ →
    HEq (L.exogenous ξ) p.residual.index
  sensitivity : ∀ (l d : ℕ) (b : Space l) (p : Promotion l I.m I.k) (ξ : Fin e),
    mode = .promotion d b p ξ →
    ∃ a z, HEq a p.directSlot ∧ HEq z (Fin.castAdd I.k (Fin.last l)) ∧
      ResidualChain p retention I width a True ∧ LogSensitivity I width a z 1

namespace LiftRequest

variable {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

end LiftRequest

end Hilbert16.CleanRoom
