import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryStore
import Hilbert16.CleanRoom.OrdinaryStoreList
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The initial coordinates as actual outputs of later charts

Once the ordinary inputs have been stored, the same slot numbers read
them through every subsequent pullback. This includes implicit solves
and adjustments. The free inputs follow the original index order.
Source: `05-elimination.tex:48–58,84–98,254–269,334–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E U W : Endpoint source}

namespace Endpoint.Earlier

def StoresOrdinary (h : I.Earlier E) : Prop :=
  ∀ j : Fin I.n, h.Stores (.ordinary j)

theorem StoresOrdinary.extend {h : I.Earlier U} (stored : h.StoresOrdinary)
    (tail : U.Earlier E) : (h.trans tail).StoresOrdinary :=
  fun j => (stored j).extend tail

theorem StoresOrdinary.before {h : U.Earlier W} (stored : h.StoresOrdinary)
    (old : I.Earlier U) (same : I.SameInputs U) : (old.trans h).StoresOrdinary := by
  obtain ⟨_, dim, read⟩ := same
  obtain ⟨hk, _⟩ := Endpoint.inputAt_free old
  have hn : I.n = U.n := by omega
  intro j
  obtain ⟨a, value⟩ := stored (Fin.cast hn j)
  refine ⟨a, fun x hx => (value x hx).trans ?_⟩
  have eq : Fin.cast dim (Fin.castAdd I.k j) = Fin.castAdd U.k (Fin.cast hn j) := Fin.ext rfl
  change U.inputAt W h x (Fin.castAdd U.k (Fin.cast hn j)) =
    I.inputAt W (old.trans h) x (Fin.castAdd I.k j)
  rw [Endpoint.inputAt_trans old h, Function.comp_apply, read, eq]

end Endpoint.Earlier

namespace Segment

variable (C : Segment X I E)

theorem read_added_free (x : Space (E.n + E.k)) (j : Fin I.k) :
    C.atStart x (Fin.natAdd I.n j) = E.field.freeInput x (Fin.cast C.sameFree j) := by
  obtain ⟨hk, flow⟩ := Endpoint.inputAt_free C.earlier
  have eq := flow x (Fin.cast hk j)
  rw [Fin.cast_cast, Fin.cast_eq_self] at eq
  exact eq

theorem ordinary_at_boundary {U : Endpoint source} {h : I.Earlier U}
    (stored : h.StoresOrdinary) (j : ℕ) (prior : U.Earlier (C.stage j)) (i : Fin I.n) :
    (C.atBoundary j).boundedOutput (Fin.castAdd I.k i) :=
  (C.atBoundary j).boundedOutput_of_store i (stored.extend prior i)

end Segment

#print axioms Endpoint.Earlier.StoresOrdinary.extend
#print axioms Endpoint.Earlier.StoresOrdinary.before
#print axioms Segment.read_added_free
#print axioms Segment.ordinary_at_boundary

end Hilbert16.CleanRoom
