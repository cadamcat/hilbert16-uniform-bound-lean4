import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedSectionParents
import Hilbert16.CleanRoom.Tools.ClosedStartCore
/-! # A store on the new chart alone during a front run of the old chart

While the old chart is a front run, the front clause of a comparison makes the
new chart a front run as well. A chart which holds a store is not a front run,
so no comparison of a front run with it has the front clause. In particular a
store of the new chart alone, made while the old chart is a front run, is not a
closed start of either kind, nor a closed stage in pairing form, and it cannot
stand as the stage of a closed pair (`ClosedPairs.pair` and
`ClosedPairsFront.pair` carry the front clause of their stage).
Source: `05-elimination.tex:598–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A comparison of a front run with a chart which holds a store has no front
clause. -/
theorem not_frontRoom_of_absorb {E D : Endpoint source} (g : Retention E D)
    (all : ∀ i ∈ E.instructions, i.Front ∨ i = .adjust) {count n' m' k' : ℕ}
    (f : PacketFormula count n' m' k') (mem : Instruction.absorb f ∈ D.instructions) : ¬ g.FrontRoom := by
  intro room
  rcases (room all).1 _ mem with h | h
  · exact h
  · cases h

section Store

variable {E D : Endpoint source} (p : Retention E D)
  (f : PacketFormula (D.d+1) D.n D.m D.k) (adm : Stage.wellFormed D.slots D.anchors f)
  (ok : (D.history.packet f).isSome) (pos : ((D.history.packet f).get ok).Positive)
  (can : Stage.canStore D.slots D.anchors f ok)

/-- The stored chart holds its store. -/
theorem absorb_mem_rightStored : Instruction.absorb f ∈ (rightStored f adm ok pos can).instructions := by
  have path : (rightStored f adm ok pos can).path =
      Position.append D D.path (.absorb f) id (storeClock f ok can) := by cases D; rfl
  rw [instructions_of_append path]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- A store of the new chart alone during a front run of the old chart has no
front clause. -/
theorem not_frontRoom_storeRight (all : ∀ i ∈ E.instructions, i.Front ∨ i = .adjust) :
    ¬ (p.storeRight f adm ok pos can).FrontRoom :=
  not_frontRoom_of_absorb _ all f (absorb_mem_rightStored f adm ok pos can)

/-- Nor is it a closed start. -/
theorem not_closed_storeRight (all : ∀ i ∈ E.instructions, i.Front ∨ i = .adjust) {s : ℕ → ℕ}
    {strict : Bool} : ¬ (p.storeRight f adm ok pos can).Closed s strict :=
  fun h => not_frontRoom_storeRight p f adm ok pos can all h.frontRoom

/-- Nor a closed start with quiet cuts in front. -/
theorem not_closedFront_storeRight (all : ∀ i ∈ E.instructions, i.Front ∨ i = .adjust) {s : ℕ → ℕ}
    {strict : Bool} : ¬ (p.storeRight f adm ok pos can).ClosedFront s strict :=
  fun h => not_closed_storeRight p f adm ok pos can all h.toClosed

/-- Nor a closed stage in pairing form, with or without quiet cuts in front. -/
theorem not_closedThroughFront_storeRight (all : ∀ i ∈ E.instructions, i.Front ∨ i = .adjust)
    {s : ℕ → ℕ} {strict : Bool} : ¬ (p.storeRight f adm ok pos can).ClosedThroughFront s strict :=
  fun h => not_frontRoom_storeRight p f adm ok pos can all h.frontRoom

theorem not_closedThrough_storeRight (all : ∀ i ∈ E.instructions, i.Front ∨ i = .adjust)
    {s : ℕ → ℕ} {strict : Bool} : ¬ (p.storeRight f adm ok pos can).ClosedThrough s strict :=
  fun h => not_frontRoom_storeRight p f adm ok pos can all h.frontRoom

end Store

#print axioms not_frontRoom_of_absorb
#print axioms absorb_mem_rightStored
#print axioms not_frontRoom_storeRight
#print axioms not_closed_storeRight
#print axioms not_closedFront_storeRight
#print axioms not_closedThroughFront_storeRight
#print axioms not_closedThrough_storeRight

end Hilbert16.CleanRoom.Retention
