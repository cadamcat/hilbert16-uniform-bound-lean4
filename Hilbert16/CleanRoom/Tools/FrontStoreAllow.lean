import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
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
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontCore
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedSteps
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.FrontRoomFlag
import Hilbert16.CleanRoom.Tools.QuietStoreFreeComparison
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.StoreFrontCompose
/-! # A store on the new chart alone, with the flag up

With the flag up the new chart of a closed start may hold stores while its old
chart is a front run. A store on the new chart alone then keeps a weak closed
start in pairing form with quiet cuts in front, whether or not the old chart is a
front run: the stored chart is a front run with stores, the stored real lift is
the old one on the stored room, and the stored room lies in the old room. A
closed start with the flag down is one with the flag up.

A closed start with either flag is a start of a segment as soon as its first
charts are compared after a front run without stores. A composite whose second
factor is a start at one stage with the flag down has such a comparison, and a
store on the new chart alone keeps it, with the same front chart: so the
composite with a stored realization starts a segment although its own front
chart may hold the store.
Source: `05-elimination.tex:598–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The flag up: the new charts may hold stores while the old charts are front runs. -/
def StoreFlag.allow : StoreFlag := ⟨true⟩

section Store

variable {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}
  (f : PacketFormula (D.d+1) D.n D.m D.k) (adm : Stage.wellFormed D.slots D.anchors f)
  (ok : (D.history.packet f).isSome) (pos : ((D.history.packet f).get ok).Positive)
  (can : Stage.canStore D.slots D.anchors f ok)

set_option backward.isDefEq.respectTransparency false in
/-- A store of the new chart alone keeps the clause with stores. -/
theorem FrontRoomStored.storeRight (h : p.FrontRoomStored) :
    (p.storeRight f adm ok pos can).FrontRoomStored := by
  intro all
  obtain ⟨front, ⟨along, erase, real⟩, maps⟩ := h all
  have restriction := Stage.store_restriction D.slots D.anchors f ok D.history.ready can
  refine ⟨?_, ⟨along.storeRight f adm ok pos can, erase, fun x hx hp => ?_⟩,
    fun x hx => maps (restriction.real_subset hx)⟩
  · rw [rightStored_instructions f adm ok pos can]
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact front i hi
    · rw [List.mem_singleton.mp hi]
      exact Or.inr (Or.inr ⟨_, _, _, _, f, rfl⟩)
  · have e := congrFun restriction.lift x
    change (rightStored f adm ok pos can).field.core.realLift x = D.field.core.realLift x at e
    rw [e]
    exact real x (restriction.real_subset hx) hp

set_option backward.isDefEq.respectTransparency false in
/-- A store on the new chart alone keeps a weak closed start in pairing form with
quiet cuts in front, with the flag up, whether or not the old chart is a front run. -/
theorem ClosedThroughFront.storeRight_allow (h : p.ClosedThroughFront (flag := .allow) sub false) :
    (p.storeRight f adm ok pos can).ClosedThroughFront (flag := .allow) (sub ∘ storeClock f ok can) false := by
  have path : (rightStored f adm ok pos can).path =
      Position.append D D.path (.absorb f) id (storeClock f ok can) := by cases D; rfl
  obtain ⟨tail,_,_⟩ := Endpoint.at_last_step path
  have passive : (p.storeRight f adm ok pos can).Passive := h.1.passive
  have room : (p.storeRight f adm ok pos can).FrontRoomStored :=
    FrontRoomStored.storeRight f adm ok pos can h.frontRoom
  exact ⟨h.1.advance (Or.inl rfl) tail ⟨HEq.rfl,HEq.rfl,passive,rfl⟩
      (p.storeRight_sameStage f adm ok pos can h.1.sameStage) passive
      (h.1.matchesAlongFree.storeRight f adm ok pos can) room,
    h.2.1.storeRight f adm ok pos can,fun hs => absurd hs Bool.false_ne_true⟩

end Store

/-- A closed start in pairing form with quiet cuts in front with the flag down is
one with either flag. -/
theorem ClosedThroughFront.raise [flag : StoreFlag] {X D : Endpoint source} {p : Retention X D}
    {s : ℕ → ℕ} {strict : Bool} (h : p.ClosedThroughFront (flag := .keep) s strict) :
    p.ClosedThroughFront s strict :=
  ⟨FrontStage.flag h.1, ClosedPairsFront.raise h.2.1, h.2.2⟩

/-- A closed start with either flag, whose first charts are compared after a
front run without stores, is a start of a segment. -/
theorem Closed.starts_of_firstCompared {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D}
    {s : ℕ → ℕ} {strict : Bool} (h : p.Closed s strict) (first : p.FirstCompared) : p.Starts s := by
  cases h with
  | unchanged X => exact .inl ⟨rfl, HEq.rfl, rfl⟩
  | stage here pairs =>
    obtain ⟨stage, pass, _⟩ := here.unfold
    exact .inr ⟨⟨stage, pass, .inr (EmbeddedFreeSteps.at_anchors_adjust (p := p) pairs.forget stage)⟩,
      stage.formulas, stage.leading, first⟩

/-- A closed start with the flag down composed with a start at one stage with
the flag down compares its first charts after a front run without stores: the
front chart of the second when the first is unchanged, the chart matched to the
front chart of the first otherwise. -/
theorem Closed.firstCompared_compose (solved : SolvedRoomCofinal source) {X J J₁ : Endpoint source}
    {r : Retention X J} {p : Retention J J₁} {s t : ℕ → ℕ} {strict strict' : Bool}
    (first : r.Closed (flag := .keep) s strict) (second : p.ClosedThrough (flag := .keep) t strict') :
    (r.compose p).FirstCompared := by
  have admit : r.AdmitsThrough p := (Closed.admitsAll solved _ le_rfl second.closed).admitsThrough r
  cases first with
  | unchanged _ =>
    obtain ⟨_, _, _, _, ⟨Q, g, front, compared, insertion, _⟩, _⟩ := second.1.unfold
    exact ⟨Q, g, front, compared, insertion⟩
  | stage here _ =>
    obtain ⟨_, _, _, _, ⟨Q, g, front, compared, insertion, _⟩, _⟩ :=
      FrontStage.compose here second.1 second.2.1.allow_last admit
    exact ⟨Q, g, front, compared, insertion⟩

set_option backward.isDefEq.respectTransparency false in
/-- A store on the new chart alone keeps the comparison of the first charts of a
composite, with the same front chart. -/
theorem FirstCompared.compose_storeRight {X J J₁ : Endpoint source} {r : Retention X J}
    {p : Retention J J₁} (f : PacketFormula (J₁.d+1) J₁.n J₁.m J₁.k)
    (adm : Stage.wellFormed J₁.slots J₁.anchors f) (ok : (J₁.history.packet f).isSome)
    (pos : ((J₁.history.packet f).get ok).Positive) (can : Stage.canStore J₁.slots J₁.anchors f ok)
    (h : (r.compose p).FirstCompared) : (r.compose (p.storeRight f adm ok pos can)).FirstCompared := by
  obtain ⟨Q, g, front, compared, insertion⟩ := h
  exact ⟨Q, g, front.rightStored f adm ok pos can, compared, insertion⟩

#print axioms FrontRoomStored.storeRight
#print axioms ClosedThroughFront.storeRight_allow
#print axioms ClosedThroughFront.raise
#print axioms Closed.starts_of_firstCompared
#print axioms Closed.firstCompared_compose
#print axioms FirstCompared.compose_storeRight

end Hilbert16.CleanRoom.Retention
