import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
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
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.QuietStoreFreeComparison
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StoreFrontObstruction
/-! # The front clause with stores on the new chart alone does not compose

Let the front clause allow the new chart to hold stores while the old chart is a
front run of selections, product cuts and point corrections. A comparison out of
a chart which holds a store then has the clause for free, since its old chart is
no front run. A store of the new chart alone made during a front run, composed
with a comparison out of the stored chart, has the clause only when the last new
chart is again a front run with stores. So the clause does not compose.
Source: `05-elimination.tex:598–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A comparison out of a chart which holds a store has the clause. -/
theorem frontRoomStored_of_absorb {E V : Endpoint source} (q : Retention E V) {count n' m' k' : ℕ}
    (f : PacketFormula count n' m' k') (mem : Instruction.absorb f ∈ E.instructions) :
    q.FrontRoomStored := by
  intro all
  rcases all _ mem with h | h
  · exact False.elim h
  · cases h

/-- A comparison of a front run composed with a comparison whose last new chart
holds an operation outside the front runs with stores has no clause. -/
theorem not_frontRoomStored_compose {X I J : Endpoint source} (p : Retention X I) (q : Retention I J)
    (all : ∀ i ∈ X.instructions, i.Front ∨ i = .adjust) {i : Instruction} (mem : i ∈ J.instructions)
    (late : ¬ i.FrontStored) : ¬ (p.compose q).FrontRoomStored :=
  fun room => late ((room all).1 i mem)

/-- Every comparison out of the chart stored during a front run has the clause,
and its composite with the store lacks it as soon as the last new chart leaves
the front runs with stores. -/
theorem frontRoomStored_storeRight_compose {E D : Endpoint source} (p : Retention E D)
    (f : PacketFormula (D.d+1) D.n D.m D.k) (adm : Stage.wellFormed D.slots D.anchors f)
    (ok : (D.history.packet f).isSome) (pos : ((D.history.packet f).get ok).Positive)
    (can : Stage.canStore D.slots D.anchors f ok)
    (all : ∀ i ∈ E.instructions, i.Front ∨ i = .adjust) {K : Endpoint source}
    (q : Retention (rightStored f adm ok pos can) K) {i : Instruction} (mem : i ∈ K.instructions)
    (late : ¬ i.FrontStored) :
    q.FrontRoomStored ∧ ¬ ((p.storeRight f adm ok pos can).compose q).FrontRoomStored :=
  ⟨frontRoomStored_of_absorb q f (absorb_mem_rightStored f adm ok pos can),
    not_frontRoomStored_compose _ q all mem late⟩

/-- So no composition law holds for the clause once a store on the new chart
alone during a front run has it and some comparison leads out of the stored
chart to a chart outside the front runs with stores. -/
theorem frontRoomStored_compose_false {E D : Endpoint source} (p : Retention E D)
    (f : PacketFormula (D.d+1) D.n D.m D.k) (adm : Stage.wellFormed D.slots D.anchors f)
    (ok : (D.history.packet f).isSome) (pos : ((D.history.packet f).get ok).Positive)
    (can : Stage.canStore D.slots D.anchors f ok)
    (all : ∀ i ∈ E.instructions, i.Front ∨ i = .adjust) {K : Endpoint source}
    (q : Retention (rightStored f adm ok pos can) K) {i : Instruction} (mem : i ∈ K.instructions)
    (late : ¬ i.FrontStored) (stored : (p.storeRight f adm ok pos can).FrontRoomStored)
    (compose : ∀ {X I J : Endpoint source} (g : Retention X I) (h : Retention I J),
      g.FrontRoomStored → h.FrontRoomStored → (g.compose h).FrontRoomStored) : False :=
  let both := frontRoomStored_storeRight_compose p f adm ok pos can all q mem late
  both.2 (compose _ q stored both.1)

section Store

variable {E D : Endpoint source} (p : Retention E D)
  (f : PacketFormula (D.d+1) D.n D.m D.k) (adm : Stage.wellFormed D.slots D.anchors f)
  (ok : (D.history.packet f).isSome) (pos : ((D.history.packet f).get ok).Positive)
  (can : Stage.canStore D.slots D.anchors f ok)

/-- The operations of the stored chart are those of the chart and the store. -/
theorem rightStored_instructions :
    (rightStored f adm ok pos can).instructions = D.instructions ++ [.absorb f] := by
  have path : (rightStored f adm ok pos can).path =
      Position.append D D.path (.absorb f) id (storeClock f ok can) := by cases D; rfl
  exact instructions_of_append path

variable {p} in
set_option backward.isDefEq.respectTransparency false in
/-- A store of the new chart alone keeps the clause with stores: the stored chart
is a front run with stores, the stored real lift is the old one on the stored
room, and the stored room lies in the old room. -/
theorem FrontRoom.storeRight_stored (h : p.FrontRoom) :
    (p.storeRight f adm ok pos can).FrontRoomStored := by
  intro all
  obtain ⟨front, ⟨along, erase, real⟩, maps⟩ := h all
  have restriction := Stage.store_restriction D.slots D.anchors f ok D.history.ready can
  refine ⟨?_, ⟨along.storeRight f adm ok pos can, erase, fun x hx hp => ?_⟩,
    fun x hx => maps (restriction.real_subset hx)⟩
  · rw [rightStored_instructions f adm ok pos can]
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · rcases front i hi with hf | hf
      · exact Or.inl hf
      · exact Or.inr (Or.inl hf)
    · rw [List.mem_singleton.mp hi]
      exact Or.inr (Or.inr ⟨_, _, _, _, f, rfl⟩)
  · have e := congrFun restriction.lift x
    change (rightStored f adm ok pos can).field.core.realLift x = D.field.core.realLift x at e
    rw [e]
    exact real x (restriction.real_subset hx) hp

end Store

#print axioms frontRoomStored_of_absorb
#print axioms not_frontRoomStored_compose
#print axioms frontRoomStored_storeRight_compose
#print axioms frontRoomStored_compose_false
#print axioms rightStored_instructions
#print axioms FrontRoom.storeRight_stored

end Hilbert16.CleanRoom.Retention
