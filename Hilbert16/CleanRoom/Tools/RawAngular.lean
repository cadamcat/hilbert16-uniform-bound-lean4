import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.AngularDatumLaw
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
import Hilbert16.CleanRoom.Tools.OrphanAngular
import Hilbert16.CleanRoom.Tools.StackGraphCases
/-! # Angular estimates of the positive slots of the raw stacks

The angular estimates of the stored slots of a positive history and the angular estimates of a positive formula on a
list which indexes no positive history are one statement read at two kinds of stack: every positive slot of every raw
stack has an angular datum law. A history starts a raw stack whose slots are its positive selected scalars, so the
statement gives the estimates of the histories (`angular_of_rawAngular`); and a positive formula of a raw stack is the
last slot of the stack which stores it, so the statement gives the extra estimates (`extraAngular_of_rawAngular`),
with no served chart and no history read. Conversely the estimates of the histories and the angular rooms of the raw
stacks which index no positive history give the statement (`rawAngular_of_rooms`), so as one premise it asks no more
than the two it replaces.
Source: `04-calculus.tex:197–205,494–605,1068–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StackCases

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} (source : RootCertificate P A)

/-- Every positive slot of every raw stack has an angular datum law.
Source: `04-calculus.tex:197–205,494–605,1068–1105`. -/
def RawAngular : Prop :=
  ∀ {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
    {Y : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core},
    RawStack source Y B → ∀ e, (Y e).core.tree.array.IsPositive → AngularDatumLaw (Y e).core

variable {source}

/-- The angular estimates of the stored slots of every positive history: a history starts a raw stack, and its
selected scalars are positive.
Source: `04-calculus.tex:197–205,494–605`. -/
theorem angular_of_rawAngular (raw : RawAngular source) : Angular source :=
  fun H i => raw (RawStack.start H) i (H.ready.2.1 i)

/-- The extra angular estimates: a positive formula on a raw stack is the last slot of the raw stack which stores it.
Source: `04-calculus.tex:197–205,494–605,1068–1105`. -/
theorem extraAngular_of_rawAngular (raw : RawAngular source) : ExtraAngular source := by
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
  have law := raw (H.store f wf ok cut s hs along) (Fin.last (d + 1)) (by rw [last]; exact pos)
  rw [last] at law
  exact law

/-- The angular estimates of the histories and the angular rooms of the raw stacks which index no positive history give
the angular estimates of every positive slot of every raw stack: a stack which indexes a history has the estimates of
that history at every slot, and at a positive slot of any other stack the law with one room is an angular datum law.
Source: `04-calculus.tex:197–205,494–605,1068–1105`. -/
theorem rawAngular_of_rooms (stage : Angular source) (rooms : RawAngularRooms source) : RawAngular source := by
  intro Tag M N K d G c Y B H e pos
  by_cases old : Nonempty (StageHistory source Y B)
  · obtain ⟨J⟩ := old
    exact stage J e
  · obtain ⟨V, laws⟩ := rooms H old
    exact (laws e pos).law.law

#print axioms angular_of_rawAngular
#print axioms extraAngular_of_rawAngular
#print axioms rawAngular_of_rooms

end Hilbert16.CleanRoom.StackCases
