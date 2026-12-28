import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedSteps
import Hilbert16.CleanRoom.Tools.EmbeddedQuietStore
import Hilbert16.CleanRoom.Tools.QuietStoreFreeComparison
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Transport
/-! # A one-sided store and a replayed correction keep a weak closed pairing

A store on the new chart alone is a quiet operation with a new name. It keeps
every earlier pair of a closed pairing, read on the stored chart, and is
placed after the last pair; a weak pairing does not ask for its placement or
for equal numbers of names. A correction replayed on both charts is paired
with the old correction through the comparison before it.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,383–401,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- A weak closed pairing read on the chart stored on the new side alone, the
store being a quiet operation after the last pair. -/
theorem ClosedPairs.storeRight {flag : StoreFlag} {front : Bool} (pairs : ClosedPairs p sub front false E.path D.path false)
    (f : PacketFormula (D.d+1) D.n D.m D.k) (adm : Stage.wellFormed D.slots D.anchors f)
    (ok : (D.history.packet f).isSome) (pos : ((D.history.packet f).get ok).Positive)
    (can : Stage.canStore D.slots D.anchors f ok) :
    ClosedPairs (p.storeRight f adm ok pos can) (sub ∘ storeClock f ok can) front false E.path
      (rightStored f adm ok pos can).path false := by
  let Y := rightStored f adm ok pos can
  let out := p.storeRight f adm ok pos can
  let s := storeClock f ok can
  have strict : StrictMono s := storeClock_strict f ok can
  have path : Y.path = Position.append D D.path (.absorb f) id s := by cases D; rfl
  obtain ⟨tail,input,time⟩ := Endpoint.at_last_step path
  have read := ClosedPairs.reread (p := p) (out := out) (s := sub ∘ s) id id id s
    (fun x y g t h => by
      obtain ⟨same,keep,step,slots,store,clock,maps,cut⟩ := h
      refine ⟨same,keep,step,slots,?_,strict.tendsto_atTop.eventually clock,?_,cut⟩
      · revert store
        generalize x.instruction = ins
        cases ins <;> exact id
      · intro B
        have pull := maps.on_earlier tail B
        rwa [input] at pull)
    (fun i h => (h : out.quietWithNames i)) (Or.inl rfl) tail pairs
  have oldSame : E.path.map (readThrough (source := source) id id) = E.path :=
    (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)
  rw [oldSame] at read
  have last : ClosedPairs out (sub ∘ s) false false [] [⟨D,.absorb f,id,s⟩] false := by
    refine .quiet (cutRecord := QuietCut.of_absorb rfl) (cutPlaced := fun hF _ _ => (hF : False).elim)
      ⟨trivial,?_⟩ (fun h => absurd h Bool.false_ne_true) .nil
    rintro ⟨i,eq⟩
    change (p.slot i).val = D.d+1 at eq
    have := (p.slot i).isLt
    omega
  have whole := read.append last (fun h => absurd h Bool.false_ne_true)
  rw [List.append_nil] at whole
  rw [path]
  exact whole

set_option backward.isDefEq.respectTransparency false in
/-- A store on the new chart alone keeps a weak closed start in pairing form,
once the old chart is past its front run. -/
theorem ClosedThrough.storeRight {flag : StoreFlag} (h : p.ClosedThrough sub false)
    (late : ¬ ∀ i ∈ E.instructions, i.Front ∨ i = .adjust)
    (f : PacketFormula (D.d+1) D.n D.m D.k) (adm : Stage.wellFormed D.slots D.anchors f)
    (ok : (D.history.packet f).isSome) (pos : ((D.history.packet f).get ok).Positive)
    (can : Stage.canStore D.slots D.anchors f ok) :
    (p.storeRight f adm ok pos can).ClosedThrough (sub ∘ storeClock f ok can) false := by
  have path : (rightStored f adm ok pos can).path =
      Position.append D D.path (.absorb f) id (storeClock f ok can) := by cases D; rfl
  obtain ⟨tail,_,_⟩ := Endpoint.at_last_step path
  have passive : (p.storeRight f adm ok pos can).Passive := h.1.passive
  refine ⟨h.1.advance (Or.inl rfl) tail ⟨HEq.rfl,HEq.rfl,passive,rfl⟩
      (p.storeRight_sameStage f adm ok pos can h.1.sameStage) passive
      (h.1.matchesAlongFree.storeRight f adm ok pos can) (FrontRoomAt.intro fun all => absurd all late),
    h.2.1.storeRight f adm ok pos can,fun hs => absurd hs Bool.false_ne_true⟩

private theorem move_not_adjust {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c) :
    M.instruction ≠ .adjust := by
  cases M <;> intro h <;> cases h

/-- The new chart of a correction continues its chart by the correction. -/
theorem adjust_step_path {D V : Endpoint source} {i : Instruction} (act : ActualStep D V i)
    (hi : i = .adjust) :
    ∃ f : Space (V.n+V.k) → Space (D.n+D.k), V.path = Position.append D D.path .adjust f id := by
  cases act
  case adjust offset small fixed ok =>
    exact ⟨id,by cases D; rfl⟩
  case move l c M ok points => exact (move_not_adjust M hi).elim
  all_goals cases hi

set_option backward.isDefEq.respectTransparency false in
/-- A correction on both charts keeps the front clause: the corrections keep the
fields, and a comparison with the same insertion has the same projection. -/
theorem FrontRoom.adjusted {offset : ℕ → Space (E.n+E.k)} {small : Tendsto offset atTop (𝓝 0)}
    {fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0}
    {old : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a)} {V : Endpoint source}
    {out : Retention (E.adjustCoordinates offset small fixed old) V} {i : Instruction}
    (act : ActualStep D V i) (hi : i = .adjust) (ins : out.sameInsertion p) (passiveP : p.Passive)
    (passiveO : out.Passive) (room : out.MatchesAlongFree) (h : p.FrontRoom) : out.FrontRoom := by
  have oldPath : (E.adjustCoordinates offset small fixed old).path =
      Position.append E E.path .adjust id id := by
    cases E
    rfl
  cases act
  case adjust offD smallD fixedD okD =>
    have newPath : (D.adjustCoordinates offD smallD fixedD okD).path =
        Position.append D D.path .adjust id id := by
      cases D
      rfl
    have ord : ∀ l, (out.ordinary l).val = (p.ordinary l).val := by
      intro l
      rw [passiveO.1 l, passiveP.1 l, ins.2.2.2]
    have fr : out.free = p.free := eq_of_heq ins.2.1.symm
    have proj : ∀ x : Space (D.n + D.k), out.project x = p.project x := by
      intro x
      show Fin.append (m := E.n) (n := E.k) (fun i => x (Fin.castAdd D.k (out.ordinary i)))
          (fun j => x (Fin.natAdd D.n (out.free j))) =
        Fin.append (fun i => x (Fin.castAdd D.k (p.ordinary i))) (fun j => x (Fin.natAdd D.n (p.free j)))
      congr 1
      · funext i
        exact congrArg x (Fin.ext (ord i))
      · funext j
        exact congrArg (fun f => x (Fin.natAdd D.n (f j))) fr
    intro all
    obtain ⟨front, ⟨_, erase, real⟩, maps⟩ := h (front_before_append oldPath all).1
    refine ⟨front_of_append newPath front (Or.inr rfl), ⟨room, erase, fun x hx hp => ?_⟩, fun x hx => ?_⟩
    · rw [proj x] at hp ⊢
      exact real x hx hp
    · rw [proj x]
      exact maps hx
  case move l c M ok points => exact (move_not_adjust M hi).elim
  all_goals cases hi

set_option backward.isDefEq.respectTransparency false in
/-- `FrontRoom.adjusted` with the flag. -/
theorem FrontRoomAt.adjusted {w : Bool} {offset : ℕ → Space (E.n+E.k)} {small : Tendsto offset atTop (𝓝 0)}
    {fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0}
    {old : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a)} {V : Endpoint source}
    {out : Retention (E.adjustCoordinates offset small fixed old) V} {i : Instruction}
    (act : ActualStep D V i) (hi : i = .adjust) (ins : out.sameInsertion p) (passiveP : p.Passive)
    (passiveO : out.Passive) (room : out.MatchesAlongFree) (h : p.FrontRoomAt w) : out.FrontRoomAt w := by
  have oldPath : (E.adjustCoordinates offset small fixed old).path =
      Position.append E E.path .adjust id id := by
    cases E
    rfl
  cases act
  case adjust offD smallD fixedD okD =>
    have newPath : (D.adjustCoordinates offD smallD fixedD okD).path =
        Position.append D D.path .adjust id id := by
      cases D
      rfl
    have ord : ∀ l, (out.ordinary l).val = (p.ordinary l).val := by
      intro l
      rw [passiveO.1 l, passiveP.1 l, ins.2.2.2]
    have fr : out.free = p.free := eq_of_heq ins.2.1.symm
    have proj : ∀ x : Space (D.n + D.k), out.project x = p.project x := by
      intro x
      show Fin.append (m := E.n) (n := E.k) (fun i => x (Fin.castAdd D.k (out.ordinary i)))
          (fun j => x (Fin.natAdd D.n (out.free j))) =
        Fin.append (fun i => x (Fin.castAdd D.k (p.ordinary i))) (fun j => x (Fin.natAdd D.n (p.free j)))
      congr 1
      · funext i
        exact congrArg x (Fin.ext (ord i))
      · funext j
        exact congrArg (fun f => x (Fin.natAdd D.n (f j))) fr
    refine FrontRoomAt.intro fun all => ?_
    obtain ⟨front, ⟨_, erase, real⟩, maps⟩ := h.apply (front_before_append oldPath all).1
    refine ⟨front_of_append_at newPath front (Instruction.frontAt_of_front (Or.inr rfl)),
      ⟨room, erase, fun x hx hp => ?_⟩, fun x hx => ?_⟩
    · rw [proj x] at hp ⊢
      exact real x hx hp
    · rw [proj x]
      exact maps hx
  case move l c M ok points => exact (move_not_adjust M hi).elim
  all_goals cases hi

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A correction replayed on both charts keeps a closed start in pairing form:
the two corrections are paired through the comparison before them. -/
theorem ClosedThrough.adjust {flag : StoreFlag} {V : Endpoint source} {strict : Bool} (h : p.ClosedThrough sub strict)
    {offset : ℕ → Space (E.n+E.k)} {small : Tendsto offset atTop (𝓝 0)}
    {fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0}
    {old : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a)}
    {out : Retention (E.adjustCoordinates offset small fixed old) V}
    (ins : out.sameInsertion p) (slots : ∀ x, (out.slot x).val = (p.slot x).val)
    (act : ActualStep D V .adjust) (maps : p.AdjacentMaps out) (passive : out.Passive)
    (same : out.SameStage sub) (room : out.MatchesAlongFree) :
    out.ClosedThrough sub strict := by
  have oldPath : (E.adjustCoordinates offset small fixed old).path = Position.append E E.path .adjust id id := by
    cases E
    rfl
  obtain ⟨past,pastMap,pastTime⟩ := Endpoint.at_last_step oldPath
  have left : (E.adjustCoordinates offset small fixed old).path = Position.append E E.path .adjust
      (E.inputAt _ past) (E.indexAt _ past) := by
    rw [pastMap,pastTime]
    exact oldPath
  obtain ⟨fV,newPath⟩ := adjust_step_path act rfl
  obtain ⟨later,laterMap,laterTime⟩ := Endpoint.at_last_step newPath
  have right : V.path = Position.append D D.path .adjust (D.inputAt V later) (D.indexAt V later) := by
    rw [laterMap,laterTime]
    exact newPath
  refine h.advance past later ins same passive room
    (fun pr => FrontRoomAt.adjusted act rfl ins h.1.passive passive room pr) ?_
  intro pairs closed frontRoom stores
  exact ClosedPairs.append_nonstore pairs closed frontRoom stores h.1.sameStage ins rfl (fun i => slots _) past later
    left right (by simp [Retention.step]) rfl (by intro j; rw [laterTime,pastTime]; rfl) maps
    (fun hl => absurd hl Bool.false_ne_true) (.of_not_narrow fun _ _ h => by cases h)

#print axioms FrontRoom.adjusted
#print axioms FrontRoomAt.adjusted
#print axioms ClosedPairs.storeRight
#print axioms ClosedThrough.storeRight
#print axioms adjust_step_path
#print axioms ClosedThrough.adjust

end Hilbert16.CleanRoom.Retention
