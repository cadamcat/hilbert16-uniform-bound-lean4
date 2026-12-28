import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreExtend
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.UnchangedSteps
/-! # Retaining ordinary inputs as positive scalar entries

An ordinary variable is a bounded expression on an ordinary ball.
Store it before replacing coordinates. The stored slot then reads the
original variable on the true input map of every later chart.
Source: `05-elimination.tex:48–58,84–98,254–269,334–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E U : Endpoint source}

theorem Segment.boundedOutput_of_store (C : Segment X I E) (j : Fin I.n)
    (stored : C.earlier.Stores (.ordinary j)) :
    C.boundedOutput (Fin.castAdd I.k j) := by
  obtain ⟨i, value⟩ := stored
  exact C.boundedOutput_slot _ i fun x hx => (value x hx).symm

theorem Endpoint.store_ordinary (U : Endpoint source)
    (closure : ∀ f, Stage.wellFormed U.slots U.anchors f → U.history.Formed f) (j : Fin U.n) :
    ∃ (ok : (U.history.packet (.ordinary j)).isSome)
      (pos : ((U.history.packet (.ordinary j)).get ok).Positive)
      (stored : Stage.canStore U.slots U.anchors (.ordinary j) ok),
      let S := U.history.storeSegment (.ordinary j) trivial ok pos stored
      S.earlier.Stores (.ordinary j) := by
  have adm : Stage.wellFormed U.slots U.anchors (.ordinary j) := trivial
  obtain ⟨ok, result, use⟩ := closure _ adm
  have pos := result.2.2.2 (PacketFormula.bounded_ordinary
    (v := fun t => t j) (continuous_apply j).continuousAt U.anchors.point)
  obtain ⟨stored, _⟩ := use pos
  refine ⟨ok, pos, stored, ?_⟩
  let S := U.history.storeSegment (.ordinary j) adm ok pos stored
  let W := (U.history.absorb (.ordinary j) adm ok pos stored).endpoint
  have ins : W.instructions[U.instructions.length]? = some (.absorb
      (.ordinary j : PacketFormula (U.d + 1) U.n U.m U.k)) := by
    unfold W
    rw [U.history.absorb_instructions]
    change (U.instructions ++ _)[U.instructions.length]? = _
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  exact ⟨Fin.last (U.d + 1), fun x hx => S.earlier.stored _ ins _ rfl x hx⟩

#print axioms Segment.boundedOutput_of_store
#print axioms Endpoint.store_ordinary

end Hilbert16.CleanRoom
