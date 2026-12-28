import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.AngularDatumLaw
import Hilbert16.CleanRoom.Calculus.AngularOrderBound
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.RawStorage
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.StackGraphCases
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The extra angular estimates from the angular rooms of the raw slots

A positive result on a raw stack is stored on the stack. If the enlarged list indexes a
positive history, the angular estimates of that history are read at its last slot, as for a
list which indexes one. Otherwise the last slot is a positive slot of a raw stack which
indexes no positive history; when such slots have the angular law with one room over a served
chart of the frame, as the positive members of the served lists of a history have, that law
is an angular law of the result.
Source: `04-calculus.tex:34–77,197–205,494–605,1068–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StackCases

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination

/-- One served chart of the frame over which every positive slot has the angular law with one
room. Source: `04-calculus.tex:34–77,197–205,223–231,494–605`. -/
def AngularRoomSlots {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
    (Y : Fin (d + 1) → RealPacketField Tag F n b) : Prop :=
  ∃ V : ServedChart (Y 0).core, ∀ e, (Y e).core.tree.array.IsPositive → AngularRoomLaw V (Y e).core

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} (source : RootCertificate P A)

/-- The positive slots of a raw stack which indexes no positive history have the angular law
with one room over a served chart of the frame, as the positive members of the served lists of
a history have. Source: `04-calculus.tex:34–77,197–205,494–605,1068–1105`. -/
def RawAngularRooms : Prop :=
  ∀ {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
    {Y : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core},
    RawStack source Y B → ¬ Nonempty (StageHistory source Y B) → AngularRoomSlots Y

variable {source}

/-- The extra angular estimates from the angular estimates of the histories and the angular
rooms of the raw stacks which index no positive history.
Source: `04-calculus.tex:197–205,494–605,1068–1105`. -/
theorem extraAngular_of_rooms (stage : Angular source) (rooms : RawAngularRooms source) :
    ExtraAngular source := by
  intro Tag M N K d G c Y B H _ f wf ok pos
  obtain ⟨cut, s, hs, along⟩ := H.storage f ok
  let Q := (H.packet f).get ok
  have last : (Stage.store Y B f ok cut (Fin.last (d + 1))).core = Q.core := by
    have stored : Stage.stored Y B f ok (Fin.last (d + 1)) = Q :=
      Fin.snoc_last (α := fun _ => RealPacketField Tag G N c) _ _
    have self (D : RealPacketField Tag G N c) (same : D = Q)
        (inside : Inside D.core Q.core.ordinaryDomain Q.core.freeDomain) :
        recut D.core Q.core.ordinaryDomain Q.core.freeDomain inside = Q.core := by
      subst D
      exact recut_self _ _
    exact self _ stored (cut.choose _)
  by_cases old : Nonempty (StageHistory source (Stage.store Y B f ok cut) along.choose)
  · obtain ⟨J⟩ := old
    have result := stage J (Fin.last (d + 1))
    rw [last] at result
    exact result
  · obtain ⟨V, laws⟩ := rooms (H.store f wf ok cut s hs along) old
    have room := laws (Fin.last (d + 1)) (by rw [last]; exact pos)
    rw [last] at room
    obtain ⟨D, continuation, _, law, _⟩ := room
    exact ⟨D, continuation, V.mark, law⟩

#print axioms extraAngular_of_rooms

end Hilbert16.CleanRoom.StackCases
