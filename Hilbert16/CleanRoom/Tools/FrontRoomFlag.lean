import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.IncludedComposition
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StoreFrontCompose
import Hilbert16.CleanRoom.Tools.StoreFrontObstruction
/-! # The front clause with a flag

The flag says whether the new chart may hold stores while the old chart is a
front run. Down, the clause is the present one; up, it is the clause with
stores. A composition asks its first factor to have the flag down, i.e. to keep
all-front runs free of stores; the second factor may have it up, and the
composite carries the flag of the second factor. The front chart of a start
carries the same flag: down, it is a front run; up, a front run with stores,
along which the number of ordinary inputs and the rows are kept as well.

The two places of the bounded case: the realization with its unit stored has the
flag up, keeps its front chart, and cannot be a first factor; the block composed
with a member out of the stored realization carries the flag of the member.
Source: `05-elimination.tex:598–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

section Chain

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Every front chart is one with stores. -/
theorem Endpoint.FrontOfAt.toStored {w : Bool} {Q I : Endpoint source} (h : Q.FrontOfAt w I) :
    Q.FrontOfStored I := by
  cases w
  · exact ⟨h.1, fun i hi => Instruction.frontStored_of_front (h.2 i hi)⟩
  · exact h

end Chain

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Retention

/-- The flag down: while the old chart is a front run, so is the new one. -/
def FrontKeep {X D : Endpoint source} (p : Retention X D) : Prop :=
  (∀ i ∈ X.instructions, i.Front ∨ i = .adjust) → ∀ i ∈ D.instructions, i.Front ∨ i = .adjust

/-- The present clause is the clause with stores together with the flag down. -/
theorem FrontRoom.toStored {X D : Endpoint source} {p : Retention X D} (h : p.FrontRoom) :
    p.FrontRoomStored := fun all =>
  ⟨fun i hi => Instruction.frontStored_of_front ((h all).1 i hi), (h all).2⟩

theorem FrontRoom.keep {X D : Endpoint source} {p : Retention X D} (h : p.FrontRoom) : p.FrontKeep :=
  fun all => (h all).1

theorem frontRoom_of_stored {X D : Endpoint source} {p : Retention X D} (h : p.FrontRoomStored)
    (keep : p.FrontKeep) : p.FrontRoom :=
  fun all => ⟨keep all, (h all).2⟩

theorem FrontRoomAt.toStored {w : Bool} {X D : Endpoint source} {p : Retention X D}
    (h : p.FrontRoomAt w) : p.FrontRoomStored := by
  cases w
  · exact FrontRoom.toStored h
  · exact h

/-- With the flag down on the first factor, the clause with stores composes. -/
theorem FrontRoomStored.compose {X I J : Endpoint source} {p : Retention X I} {q : Retention I J}
    (hp : p.FrontRoomStored) (keep : p.FrontKeep) (hq : q.FrontRoomStored) :
    (p.compose q).FrontRoomStored := by
  intro front
  obtain ⟨_, match₁, room₁⟩ := hp front
  obtain ⟨frontJ, match₂, room₂⟩ := hq (keep front)
  refine ⟨frontJ, FrontMatch.compose_included match₁ match₂ room₂, ?_⟩
  rw [compose_project]
  exact room₁.comp room₂

/-- A composition asks its first factor to have the flag down; the composite
carries the flag of the second factor. -/
theorem FrontRoomAt.compose {w : Bool} {X I J : Endpoint source} {p : Retention X I}
    {q : Retention I J} (hp : p.FrontRoom) (hq : q.FrontRoomAt w) : (p.compose q).FrontRoomAt w := by
  cases w
  · exact FrontRoom.compose hp hq
  · exact FrontRoomStored.compose hp.toStored hp.keep hq

/-- The flag down composes. -/
theorem FrontKeep.compose {X I J : Endpoint source} {p : Retention X I} {q : Retention I J}
    (hp : p.FrontKeep) (hq : q.FrontKeep) : (p.compose q).FrontKeep :=
  fun all => hq (hp all)

/-- The front chart of a composite: the stage of the second factor matched to
the front chart of the first, which is a front run since the first factor has
the flag down, carries the flag of that stage. -/
theorem FrontRoomAt.front_chart {w : Bool} {Q J' J : Endpoint source} {h : Retention Q J'}
    (room : h.FrontRoomAt w) (front : ∀ i ∈ Q.instructions, i.Front ∨ i = .adjust) (b : J'.Earlier J) :
    J'.FrontOfAt w J ∧ h.FrontMatch ∧
      MapsTo h.project J'.field.core.realDomain Q.field.core.realDomain := by
  cases w
  · obtain ⟨f, m, i⟩ := room front
    exact ⟨⟨b, f⟩, m, i⟩
  · obtain ⟨f, m, i⟩ := room front
    exact ⟨⟨b, f⟩, m, i⟩

section Store

variable {E D : Endpoint source} (p : Retention E D)
  (f : PacketFormula (D.d+1) D.n D.m D.k) (adm : Stage.wellFormed D.slots D.anchors f)
  (ok : (D.history.packet f).isSome) (pos : ((D.history.packet f).get ok).Positive)
  (can : Stage.canStore D.slots D.anchors f ok)

/-- The chart is a stage of the stored chart. -/
theorem rightStored_earlier : D.Earlier (rightStored f adm ok pos can) := by
  have path : (rightStored f adm ok pos can).path =
      Position.append D D.path (.absorb f) id (storeClock f ok can) := by cases D; rfl
  exact (Endpoint.at_last_step path).choose

variable {p}

/-- First place of the bounded case: the realization with its unit stored has
the flag up. -/
theorem storeRight_flag (h : p.FrontRoom) : (p.storeRight f adm ok pos can).FrontRoomAt true :=
  FrontRoom.storeRight_stored f adm ok pos can h

/-- It keeps the front chart of the realization, as a front run. -/
theorem _root_.Hilbert16.CleanRoom.Endpoint.FrontOf.rightStored {Q : Endpoint source} (h : Q.FrontOf D) :
    Q.FrontOf (rightStored f adm ok pos can) :=
  ⟨h.1.trans (rightStored_earlier f adm ok pos can), h.2⟩

/-- And it cannot be a first factor: while the old chart is a front run, its
flag is up. -/
theorem not_frontKeep_storeRight (all : ∀ i ∈ E.instructions, i.Front ∨ i = .adjust) :
    ¬ (p.storeRight f adm ok pos can).FrontKeep := fun keep => by
  rcases keep all _ (absorb_mem_rightStored f adm ok pos can) with h | h
  · exact h
  · cases h

/-- Second place of the bounded case: a start with the flag down composed with
the stored realization carries the flag up, as the block composed with a member
out of the stored realization does. -/
theorem compose_storeRight_flag {X : Endpoint source} {g : Retention X E} (hg : g.FrontRoom)
    (h : p.FrontRoom) : (g.compose (p.storeRight f adm ok pos can)).FrontRoomAt true :=
  FrontRoomAt.compose hg (storeRight_flag f adm ok pos can h)

end Store

/-- The block composed with a member: the member's flag passes to the composite. -/
theorem compose_member_flag {w : Bool} {X I K : Endpoint source} {B : Retention X I} {out : Retention I K}
    (hB : B.FrontRoom) (hout : out.FrontRoomAt w) : (B.compose out).FrontRoomAt w :=
  FrontRoomAt.compose hB hout

end Retention

#print axioms Instruction.frontStored_of_front
#print axioms keepsFirst_of_frontStored
#print axioms EndRow.forward_stored
#print axioms StageChain.n_eq_of_frontStored
#print axioms Endpoint.n_eq_of_frontStored
#print axioms Endpoint.FrontOfAt.toStored
#print axioms Retention.FrontRoom.toStored
#print axioms Retention.frontRoom_of_stored
#print axioms Retention.FrontRoomAt.toStored
#print axioms Retention.FrontRoom.flag
#print axioms Retention.FrontRoomStored.compose
#print axioms Retention.FrontRoomAt.compose
#print axioms Retention.FrontKeep.compose
#print axioms Retention.FrontRoomAt.front_chart
#print axioms Retention.rightStored_earlier
#print axioms Retention.storeRight_flag
#print axioms Endpoint.FrontOf.rightStored
#print axioms Retention.not_frontKeep_storeRight
#print axioms Retention.compose_storeRight_flag
#print axioms Retention.compose_member_flag

end Hilbert16.CleanRoom
