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
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontCore
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedSteps
import Hilbert16.CleanRoom.Tools.ClosedStoreAdjust
import Hilbert16.CleanRoom.Tools.QuietStoreFreeComparison
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionMovePair
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestRightSelection
import Hilbert16.CleanRoom.Tools.RetestSolvedNamedMaps
import Hilbert16.CleanRoom.Tools.SolvedStageReadings
import Hilbert16.CleanRoom.Transport
/-! # Closed pairings with quiet cuts in front through the steps of a replay

Every step of a replay keeps a closed pairing whose quiet cuts stand in the
front run: the earlier pairs are read through the new maps with their quiet
operations in place, the new pair is compared through the previous comparison,
and the quiet operations added after the last pair, a selection or a store on
the new chart alone, are not cuts. Two such closed starts compose.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:43–48,233–269,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
open private Hilbert16.CleanRoom.Endpoint.selectAnchors_path from Hilbert16.CleanRoom.Calculus.RetestPairedSelection

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Two closed starts with quiet cuts in front, of one strength, compose. -/
theorem ClosedFront.compose_closed [flag : StoreFlag] (solved : SolvedRoomCofinal source)
    {X D J : Endpoint source} {p : Retention X D} {q : Retention D J} {s t : ℕ → ℕ} {strict : Bool}
    (first : p.ClosedFront (flag := .keep) s strict) (second : q.ClosedFront t strict) :
    (p.compose q).ClosedFront (s ∘ t) strict :=
  ClosedFront.compose (by
    intro _ _ _ p q _ here pairs
    exact (Closed.admitsAll solved _ le_rfl (.stage here pairs)).admitsThrough p) first second

/-- A pairing with quiet cuts in front, outside its front run, is one in any position. -/
theorem ClosedPairsFront.relax {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front last strict : Bool} :
    ∀ {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairsFront p s false last xs ys strict → ClosedPairsFront p s front last xs ys strict
  | _, _, .nil => .nil
  | _, _, .pair g t c r o n st nm rest => .pair g t c r o n st nm rest
  | _, _, .quiet (cutRecord := qr) e placed inF rest =>
    .quiet (cutRecord := qr) e (fun hs => match placed hs with
      | .inl h => Bool.noConfusion h
      | .inr h => .inr h) (fun cut => Bool.noConfusion (inF cut)) rest.relax

/-- A pairing with quiet cuts in front and none after its last pair may have
quiet operations there. -/
theorem ClosedPairsFront.allow_last {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front strict : Bool} :
    ∀ {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairsFront p s front false xs ys strict → ClosedPairsFront p s front true xs ys strict
  | _, _, .nil => .nil
  | _, _, .pair g t c r o n st nm rest => .pair g t c r o n st nm rest.allow_last
  | _, _, .quiet (cutRecord := qr) e placed inF rest =>
    .quiet (cutRecord := qr) e (fun hs => match placed hs with
      | .inl h => .inl h
      | .inr (.inl ⟨h, _⟩) => Bool.noConfusion h
      | .inr (.inr h) => .inr (.inr h)) inF rest.allow_last
  | _, _, .frontAdjust c rest => .frontAdjust c rest.allow_last

/-- Two pairings with quiet cuts in front in succession. -/
theorem ClosedPairsFront.append {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front l last strict : Bool} :
    ∀ {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairsFront p s front l xs ys strict →
    ∀ {xs' : List (Position source (X.n+X.k))} {ys' : List (Position source (D.n+D.k))},
    ClosedPairsFront p s false last xs' ys' strict →
    (l = true → ∃ x xs'', xs' = x :: xs'' ∧ x.instruction.Opens) →
    ClosedPairsFront p s front last (xs ++ xs') (ys ++ ys') strict
  | _, _, .nil, _, _, second, _ => second.relax
  | _, _, .pair g t c r o n st nm rest, _, _, second, h => .pair g t c r o n st nm (rest.append second h)
  | _, _, .quiet (cutRecord := qr) e placed inF rest, xs', _, second, h =>
    .quiet (cutRecord := qr) e (fun hs => match placed hs with
      | .inl f => .inl f
      | .inr (.inl ⟨hl, eq⟩) => .inr (.inr (match h hl with
          | ⟨x, xs'', e', op⟩ => ⟨x, xs'', by rw [eq, e']; rfl, op⟩))
      | .inr (.inr ⟨x, xs'', eq, op⟩) => .inr (.inr ⟨x, xs'' ++ xs', by rw [eq]; rfl, op⟩))
      inF (rest.append second h)
  | _, _, .frontAdjust c rest, _, _, second, h => .frontAdjust c (rest.append second h)

/-- A closed pairing with quiet cuts in front read through later maps. -/
theorem ClosedPairsFront.reread {flag : StoreFlag} {X D U V : Endpoint source} {p : Retention X D} {out : Retention U V}
    {sub s : ℕ → ℕ} {front last strict : Bool}
    (fo : Space (U.n+U.k) → Space (X.n+X.k)) (so : ℕ → ℕ)
    (fn : Space (V.n+V.k) → Space (D.n+D.k)) (sn : ℕ → ℕ)
    (step : ∀ (x : Position source (X.n+X.k)) (y : Position source (D.n+D.k))
      (g : Retention x.before y.before) (t : ℕ → ℕ),
      p.StepVia sub x y g t → out.StepVia s (readThrough fo so x) (readThrough fn sn y) g t)
    (quiet : ∀ i, p.quietWithNames i → out.quietWithNames i)
    (old : X.Earlier U) (new : D.Earlier V) :
    ∀ {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairsFront p sub front last xs ys strict →
      ClosedPairsFront out s front last (xs.map (readThrough fo so)) (ys.map (readThrough fn sn)) strict
  | _, _, .nil => .nil
  | _, _, .pair g t c r o n st nm rest =>
    .pair g t c r (o.trans old) (n.trans new) (step _ _ g t st) nm
      (ClosedPairsFront.reread fo so fn sn step quiet old new rest)
  | _, _, .quiet (cutRecord := qr) e placed inF rest =>
    .quiet (cutRecord := qr) (quiet _ e)
      (fun hs => match placed hs with
       | .inl h => .inl h
       | .inr (.inl ⟨h, eq⟩) => .inr (.inl ⟨h, by rw [eq]; rfl⟩)
       | .inr (.inr ⟨x, xs', eq, op⟩) => .inr (.inr ⟨readThrough fo so x, xs'.map (readThrough fo so),
          by rw [eq]; rfl, op⟩))
      inF
      (ClosedPairsFront.reread fo so fn sn step quiet old new rest)
  | _, _, .frontAdjust c rest =>
    .frontAdjust c (ClosedPairsFront.reread fo so fn sn step quiet old new rest)

/-- Quiet operations alone form a closed pairing with quiet cuts in front. -/
theorem ClosedPairsFront.of_quiet {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {last strict : Bool} :
    ∀ {ys : List (Position source (D.n+D.k))}, (∀ y ∈ ys, p.quietWithNames y.instruction) →
      (∀ y ∈ ys, QuietCut y) → ClosedPairsFront p s true last [] ys strict
  | [], _, _ => .nil
  | _ :: _, h, r => .quiet (cutRecord := r _ (List.mem_cons_self ..)) (h _ (List.mem_cons_self ..))
      (fun _ => .inl rfl) (fun _ => rfl)
      (ClosedPairsFront.of_quiet (fun y hy => h y (List.mem_cons_of_mem _ hy))
        (fun y hy => r y (List.mem_cons_of_mem _ hy)))

section Steps

variable {E D : Endpoint source}

/-- A closed pairing with quiet cuts in front extended by a matched operation
which stores no name, the new pair compared through the previous comparison. -/
theorem ClosedPairsFront.append_nonstore {flag : StoreFlag} {p : Retention E D} {sub : ℕ → ℕ} {front l strict : Bool}
    (prefixPairs : ClosedPairsFront p sub front l E.path D.path strict) (closed : p.ClosedFront sub strict)
    (room : p.FrontRoomAt flag.stored) (stores : strict = true → E.d = D.d) (stage : p.SameStage sub)
    {U V : Endpoint source} {out : Retention U V} {s : ℕ → ℕ}
    (insertion : out.sameInsertion p) (count : E.d = U.d)
    (names : ∀ i : Fin (E.d+1), (out.slot (Fin.cast (congrArg (·+1) count) i)).val = (p.slot i).val)
    (old : E.Earlier U) (new : D.Earlier V) {a b : Instruction}
    (left : U.path = Position.append E E.path a (E.inputAt U old) (E.indexAt U old))
    (right : V.path = Position.append D D.path b (D.inputAt V new) (D.indexAt V new))
    (operation : p.step a b) (noName : a.scalarStores = 0)
    (clock : ∀ j, sub (D.indexAt V new j) = E.indexAt U old (s j))
    (maps : p.AdjacentMaps out) (opensIfLast : l = true → a.Opens) (cut : p.CutTube a b) :
    ClosedPairsFront out s front false U.path V.path strict ∧ (strict = true → U.d = V.d) := by
  refine ⟨?_, fun hs => d_step left right operation (stores hs)⟩
  rw [left, right, append_eq_reread, append_eq_reread]
  exact (prefixPairs.reread _ _ _ _
      (fun _ _ _ _ h => h.append_nonstore insertion count names old new clock maps)
      (fun _ h => quietWithNames.append_nonstore count names h) old new).append
    (.pair p sub closed room old new
      (StepVia.append_last stage insertion count names old new operation noName clock maps cut) stores .nil)
    (fun h => ⟨_, _, rfl, opensIfLast h⟩)

/-- Selecting anchors of the new chart keeps a closed pairing with quiet cuts in front. -/
theorem ClosedPairsFront.selectRight_map {flag : StoreFlag} {p : Retention E D} {sub t : ℕ → ℕ} (ht : StrictMono t)
    (later : D.Earlier (D.selectAnchors t ht)) {front strict : Bool} :
    ∀ {xs : List (Position source (E.n+E.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairsFront p sub front false xs ys strict →
      ClosedPairsFront (p.selectRight ht) (sub ∘ t) front false xs (ys.map (readThrough id t)) strict
  | _, _, .nil => .nil
  | _, _, .pair g s c r o n st nm rest =>
    .pair g s c r o (n.trans later) (st.selectRight ht) nm (ClosedPairsFront.selectRight_map ht later rest)
  | _, _, .quiet (cutRecord := qr) e placed inF rest => .quiet (cutRecord := qr) e placed inF (ClosedPairsFront.selectRight_map ht later rest)
  | _, _, .frontAdjust c rest => .frontAdjust c (ClosedPairsFront.selectRight_map ht later rest)

/-- Selecting anchors of the new chart after a closed pairing with quiet cuts in
front: the selection, a quiet operation after the last pair, is not a cut. -/
theorem ClosedPairsFront.selectRight {flag : StoreFlag} {p : Retention E D} {sub t : ℕ → ℕ} (ht : StrictMono t)
    {front strict : Bool} (pairs : ClosedPairsFront p sub front false E.path D.path strict) :
    ClosedPairsFront (p.selectRight ht) (sub ∘ t) front true E.path (D.selectAnchors t ht).path strict := by
  obtain ⟨later,_,_⟩ := Endpoint.at_last_step (D.selectAnchors_path t ht)
  rw [D.selectAnchors_path t ht, append_eq_reread, ← List.append_nil E.path]
  exact (pairs.selectRight_map ht later).append
    (.quiet (cutRecord := QuietCut.of_select rfl) ⟨trivial,trivial⟩ (fun _ => .inr (.inl ⟨rfl, rfl⟩))
      (fun cut => False.elim cut) .nil)
    (fun h => Bool.noConfusion h)

end Steps

/-- A comparison at its stage with a closed pairing of all operations so far
whose quiet cuts stand in front, none after the last pair; when strict, between
charts with the same number of names. -/
def ClosedThroughFront [flag : StoreFlag] {X D : Endpoint source} (p : Retention X D) (s : ℕ → ℕ)
    (strict : Bool := true) : Prop :=
  p.FrontStageAt flag.stored s ∧ ClosedPairsFront p s true false X.path D.path strict ∧ (strict = true → X.d = D.d)

theorem ClosedThroughFront.closed {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
    (h : p.ClosedThroughFront s strict) : p.ClosedFront s strict :=
  .stage h.1 h.2.1.allow_last

theorem ClosedThroughFront.closedThrough {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {strict : Bool} (h : p.ClosedThroughFront s strict) : p.ClosedThrough s strict :=
  ⟨h.1, h.2.1.toPairs, h.2.2⟩

theorem ClosedThroughFront.frontRoom {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {strict : Bool} (h : p.ClosedThroughFront s strict) : p.FrontRoomAt flag.stored :=
  h.1.frontRoom

/-- A step of the replay keeps the closed pairing with quiet cuts in front. -/
theorem ClosedThroughFront.advance {flag : StoreFlag} {E D E' V : Endpoint source} {p : Retention E D} {out : Retention E' V}
    {s s' : ℕ → ℕ} {strict : Bool} (h : p.ClosedThroughFront s strict) (past : E.Earlier E')
    (later : D.Earlier V)
    (ins : out.sameInsertion p) (same : out.SameStage s') (passive : out.Passive)
    (room : out.MatchesAlongFree) (frontRoom : p.FrontRoomAt flag.stored → out.FrontRoomAt flag.stored)
    (pairs : ClosedPairsFront p s true false E.path D.path strict → p.ClosedFront s strict →
      p.FrontRoomAt flag.stored →
      (strict = true → E.d = D.d) →
      ClosedPairsFront out s' true false E'.path V.path strict ∧ (strict = true → E'.d = V.d)) :
    out.ClosedThroughFront s' strict :=
  ⟨h.1.advance past later ins same passive room (frontRoom h.frontRoom),
    pairs h.2.1 h.closed h.frontRoom h.2.2⟩

/-- The closed pairing in pairing form passes from one comparison, on its clock,
to the next, on its clock: as a closed pairing and as one with quiet cuts in front. -/
def ClosesTo [flag : StoreFlag] {E D E' V : Endpoint source} (p : Retention E D) (out : Retention E' V) (s s' : ℕ → ℕ) :
    Prop :=
  (∀ strict : Bool, p.ClosedThrough s strict → out.ClosedThrough s' strict) ∧
    ∀ strict : Bool, p.ClosedThroughFront s strict → out.ClosedThroughFront s' strict

set_option backward.isDefEq.respectTransparency false in
/-- A selection of the new chart alone, closed at its stage with quiet cuts in front. -/
theorem ClosedThroughFront.selectRight {flag : StoreFlag} {E D : Endpoint source} {p : Retention E D} {sub t : ℕ → ℕ}
    {strict : Bool}
    (h : p.ClosedThroughFront sub strict) (ht : StrictMono t)
    (stage : (p.selectRight ht).SameStage (sub ∘ t))
    (passive : p.Passive) (room : p.MatchesAlongFree) :
    (p.selectRight ht).ClosedFront (sub ∘ t) strict ∧ (p.selectRight ht).FrontRoomAt flag.stored ∧
      ClosedPairsFront (p.selectRight ht) (sub ∘ t) true true E.path (D.selectAnchors t ht).path strict ∧
      (strict = true → E.d = (D.selectAnchors t ht).d) := by
  have frontRoom := h.frontRoom.selectRight ht
  have pairs := h.2.1.selectRight ht
  have front : (p.selectRight ht).FrontStageAt flag.stored (sub ∘ t) :=
    h.1.advance (Or.inl rfl) (D.history.subsequence_earlier t ht) ⟨HEq.rfl,HEq.rfl,passive,rfl⟩
      stage passive room frontRoom
  exact ⟨.stage front pairs, frontRoom, pairs,
    fun hs => (h.2.2 hs).trans (d_of_append (D.selectAnchors_path t ht)).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- A closed pairing with quiet cuts in front extended by a synchronized selection. -/
theorem ClosedPairsFront.selectAnchors {flag : StoreFlag} {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}
    {front strict : Bool} (pairs : ClosedPairsFront p sub front false E.path D.path strict)
    (closed : p.ClosedFront sub strict)
    (room : p.FrontRoomAt flag.stored) (stores : strict = true → E.d = D.d) (same : p.SameStage sub)
    (passive : p.Passive)
    {old new anchor : ℕ → ℕ} (hold : StrictMono old) (hnew : StrictMono new)
    (clock : ∀ a, sub (new a) = old (anchor a)) :
    ClosedPairsFront (p.selectAnchors hold hnew) anchor front false
      (E.selectAnchors old hold).path (D.selectAnchors new hnew).path strict ∧
      (strict = true → (E.selectAnchors old hold).d = (D.selectAnchors new hnew).d) := by
  let U := E.selectAnchors old hold
  let V := D.selectAnchors new hnew
  obtain ⟨prior,oldMap,oldTime⟩ := Endpoint.at_last_step (E.selectAnchors_path old hold)
  obtain ⟨later,newMap,newTime⟩ := Endpoint.at_last_step (D.selectAnchors_path new hnew)
  have left : U.path = Position.append E E.path .select (E.inputAt U prior) (E.indexAt U prior) := by
    rw [oldMap,oldTime]
    exact E.selectAnchors_path old hold
  have right : V.path = Position.append D D.path .select (D.inputAt V later) (D.indexAt V later) := by
    rw [newMap,newTime]
    exact D.selectAnchors_path new hnew
  refine pairs.append_nonstore closed room stores same (out := p.selectAnchors hold hnew)
    ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ rfl (fun _ => rfl) prior later left right ?_ rfl ?_ ?_
    (fun h => Bool.noConfusion h) (.of_not_narrow fun _ _ h => by cases h)
  · simp [Retention.step]
  · rwa [oldTime,newTime]
  · intro a b
    have oldInput : E.inputAt U a = id := oldMap
    have newInput : D.inputAt V b = id := newMap
    rw [oldInput,newInput]
    exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl

section Moved

variable {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}
  {l l' : ℕ} {c : Space l} {c' : Space l'}
  {M : Move E.b c} {N : Move D.b c'} {old : (M.calculate E.slots).isSome}
  {new : (N.calculate D.slots).isSome}
  {oldSamples : RegimeAt (M.slots E.slots old 0).core (M.sample E.k E.anchors.point)}
  {newSamples : RegimeAt (N.slots D.slots new 0).core (N.sample D.k D.anchors.point)}
  {ordinary : Fin l ↪ Fin l'} {base : ∀ i, c' (ordinary i) = c i}

private theorem moved_noStores' {a d : ℕ} {u : Space a} {v : Space d}
    (move : Move u v) : move.instruction.scalarStores = 0 := by
  cases move <;> rfl

local notation "movedRetention" => p.moved M N old new oldSamples newSamples ordinary base

set_option backward.isDefEq.respectTransparency false in
/-- A closed pairing with quiet cuts in front extended by a matched ordinary move. -/
theorem ClosedPairsFront.moved {flag : StoreFlag} {front last strict : Bool}
    (pairs : ClosedPairsFront p sub front last E.path D.path strict)
    (closed : p.ClosedFront sub strict) (room : p.FrontRoomAt flag.stored) (stores : strict = true → E.d = D.d)
    (stage : p.SameStage sub) (passive : p.Passive) (insertion : p.sameInsertion movedRetention)
    (operation : p.step M.instruction N.instruction) (opensIfLast : last = true → M.instruction.Opens) :
    ClosedPairsFront movedRetention sub front false (E.afterMove M old oldSamples).path
      (D.afterMove N new newSamples).path strict ∧
      (strict = true → (E.afterMove M old oldSamples).d = (D.afterMove N new newSamples).d) := by
  let E' := E.afterMove M old oldSamples
  let D' := D.afterMove N new newSamples
  let a : E.Earlier E' := E.history.move_earlier M old oldSamples
  let b : D.Earlier D' := D.history.move_earlier N new newSamples
  have left : E'.path = Position.append E E.path M.instruction (M.input E.k) id := by cases E; rfl
  have right : D'.path = Position.append D D.path N.instruction (N.input D.k) id := by cases D; rfl
  have inputE (path : E.Earlier E') : E.inputAt E' path = M.input E.k :=
    E.history.move_inputAt M old oldSamples path
  have inputD (path : D.Earlier D') : D.inputAt D' path = N.input D.k :=
    D.history.move_inputAt N new newSamples path
  have timeE : E.indexAt E' a = id := E.history.move_indexAt M old oldSamples a
  have timeD : D.indexAt D' b = id := D.history.move_indexAt N new newSamples b
  have maps : p.AdjacentMaps movedRetention := by
    intro oldPath newPath
    rw [inputE oldPath,inputD newPath]
    exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun x =>
      p.moved_map M N old new oldSamples newSamples ordinary base passive insertion.2.2.1 operation x
  refine pairs.append_nonstore closed room stores stage (out := movedRetention)
    ⟨insertion.1.symm,insertion.2.1.symm,passive,insertion.2.2.2.symm⟩ rfl (fun _ => rfl)
    a b ?_ ?_ operation (moved_noStores' M) ?_ maps opensIfLast (.of_move M _)
  · rw [inputE a,timeE]
    exact left
  · rw [inputD b,timeD]
    exact right
  · rw [timeE,timeD]
    intro i
    rfl

end Moved

section Solved

variable {TU TW : Type} {MU KU NU MW KW NW dU dW q : ℕ}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU+1) → RealPacketField TU GU (NU+q) (Fin.append bU u)}
  {YW : Fin (dW+1) → RealPacketField TW GW (NW+q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A closed pairing with quiet cuts in front extended by a matched regular solve. -/
theorem ClosedPairsFront.solved {flag : StoreFlag} {HU : StageHistory source YU BU}
    {HW : StageHistory source YW BW} (p : Retention HU.endpoint HW.endpoint)
    {sub t : ℕ → ℕ} {front strict : Bool}
    (pairs : ClosedPairsFront p sub front false HU.endpoint.path HW.endpoint.path strict)
    (closed : p.ClosedFront sub strict) (room : p.FrontRoomAt flag.stored)
    (stores : strict = true → HU.endpoint.d = HW.endpoint.d)
    (stage : p.SameStage sub)
    (before : p.MatchesAlongFree) (pass : p.Passive)
    (idx : Fin q → Fin (dU+1)) (regU : Stage.Regular YU idx) (regW : Stage.Regular YW (p.slot ∘ idx))
    (okU : (Stage.solveWithRaws YU BU idx HU.ready regU).isSome)
    (okW : (Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).isSome)
    (sU sW : ℕ → ℕ) (strictU : StrictMono sU) (strictW : StrictMono sW)
    (alongU : RegimeAt (((Stage.solveWithRaws YU BU idx HU.ready regU).get okU).scalar 0).core
      (fun a => eraseGraphState (BU.point (sU a))))
    (alongW : RegimeAt (((Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).get okW).scalar 0).core
      (fun a => eraseGraphState (BW.point (sW a))))
    (out : Retention (HU.implicit idx regU okU sU strictU alongU).endpoint
      (HW.implicit (p.slot ∘ idx) regW okW sW strictW alongW).endpoint)
    (insertion : p.sameInsertion out) (names : out.slot = p.slot)
    (operation : p.step (.solve bU u idx) (.solve bW u (p.slot ∘ idx)))
    (clock : ∀ a, sub (sW a) = sU (t a)) :
    ClosedPairsFront out t front false (HU.implicit idx regU okU sU strictU alongU).endpoint.path
      (HW.implicit (p.slot ∘ idx) regW okW sW strictW alongW).endpoint.path strict ∧
      (strict = true → (HU.implicit idx regU okU sU strictU alongU).endpoint.d =
        (HW.implicit (p.slot ∘ idx) regW okW sW strictW alongW).endpoint.d) := by
  let E := HU.endpoint
  let D := HW.endpoint
  let E' := (HU.implicit idx regU okU sU strictU alongU).endpoint
  let D' := (HW.implicit (p.slot ∘ idx) regW okW sW strictW alongW).endpoint
  let a : E.Earlier E' := HU.implicit_earlier idx regU okU sU strictU alongU
  let b : D.Earlier D' := HW.implicit_earlier (p.slot ∘ idx) regW okW sW strictW alongW
  have inputE := HU.implicit_inputAt idx regU okU sU strictU alongU a
  have inputD := HW.implicit_inputAt (p.slot ∘ idx) regW okW sW strictW alongW b
  have timeE := HU.implicit_indexAt idx regU okU sU strictU alongU a
  have timeD := HW.implicit_indexAt (p.slot ∘ idx) regW okW sW strictW alongW b
  have maps := p.solved_adjacent_maps before pass idx regU regW okU okW sU sW strictU strictW
    alongU alongW out insertion names
  have sameNames (i : Fin (E.d+1)) : (out.slot i).val = (p.slot i).val :=
    congrArg (fun embed => (embed i).val) names
  refine pairs.append_nonstore closed room stores stage (out := out)
    ⟨insertion.1.symm,insertion.2.1.symm,pass,insertion.2.2.2.symm⟩ rfl sameNames
    a b ?_ ?_ operation rfl ?_ maps (fun h => Bool.noConfusion h) (.of_not_narrow fun _ _ h => by cases h)
  · rw [inputE,timeE]
    exact HU.implicit_endpoint_path idx regU okU sU strictU alongU
  · rw [inputD,timeD]
    exact HW.implicit_endpoint_path (p.slot ∘ idx) regW okW sW strictW alongW
  · rw [timeE,timeD]
    exact clock

end Solved

section Stores

variable {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- A weak closed pairing with quiet cuts in front read on the chart stored on
the new side alone; the store, after the last pair, is not a cut. -/
theorem ClosedPairsFront.storeRight {flag : StoreFlag} {front : Bool}
    (pairs : ClosedPairsFront p sub front false E.path D.path false)
    (f : PacketFormula (D.d+1) D.n D.m D.k) (adm : Stage.wellFormed D.slots D.anchors f)
    (ok : (D.history.packet f).isSome) (pos : ((D.history.packet f).get ok).Positive)
    (can : Stage.canStore D.slots D.anchors f ok) :
    ClosedPairsFront (p.storeRight f adm ok pos can) (sub ∘ storeClock f ok can) front false E.path
      (rightStored f adm ok pos can).path false := by
  let Y := rightStored f adm ok pos can
  let out := p.storeRight f adm ok pos can
  let s := storeClock f ok can
  have strict : StrictMono s := storeClock_strict f ok can
  have path : Y.path = Position.append D D.path (.absorb f) id s := by cases D; rfl
  obtain ⟨tail,input,time⟩ := Endpoint.at_last_step path
  have read := ClosedPairsFront.reread (p := p) (out := out) (s := sub ∘ s) id id id s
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
  have last : ClosedPairsFront out (sub ∘ s) false false [] [⟨D,.absorb f,id,s⟩] false := by
    refine .quiet (cutRecord := QuietCut.of_absorb rfl) ⟨trivial,?_⟩ (fun h => absurd h Bool.false_ne_true)
      (fun cut => False.elim cut) .nil
    rintro ⟨i,eq⟩
    change (p.slot i).val = D.d+1 at eq
    have := (p.slot i).isLt
    omega
  have whole := read.append last (fun h => absurd h Bool.false_ne_true)
  rw [List.append_nil] at whole
  rw [path]
  exact whole

set_option backward.isDefEq.respectTransparency false in
/-- A store on the new chart alone keeps a weak closed start in pairing form
with quiet cuts in front, once the old chart is past its front run. -/
theorem ClosedThroughFront.storeRight {flag : StoreFlag} (h : p.ClosedThroughFront sub false)
    (late : ¬ ∀ i ∈ E.instructions, i.Front ∨ i = .adjust)
    (f : PacketFormula (D.d+1) D.n D.m D.k) (adm : Stage.wellFormed D.slots D.anchors f)
    (ok : (D.history.packet f).isSome) (pos : ((D.history.packet f).get ok).Positive)
    (can : Stage.canStore D.slots D.anchors f ok) :
    (p.storeRight f adm ok pos can).ClosedThroughFront (sub ∘ storeClock f ok can) false := by
  have path : (rightStored f adm ok pos can).path =
      Position.append D D.path (.absorb f) id (storeClock f ok can) := by cases D; rfl
  obtain ⟨tail,_,_⟩ := Endpoint.at_last_step path
  have passive : (p.storeRight f adm ok pos can).Passive := h.1.passive
  refine ⟨h.1.advance (Or.inl rfl) tail ⟨HEq.rfl,HEq.rfl,passive,rfl⟩
      (p.storeRight_sameStage f adm ok pos can h.1.sameStage) passive
      (h.1.matchesAlongFree.storeRight f adm ok pos can) (FrontRoomAt.intro fun all => absurd all late),
    h.2.1.storeRight f adm ok pos can,fun hs => absurd hs Bool.false_ne_true⟩

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A correction replayed on both charts keeps a closed start in pairing form
with quiet cuts in front. -/
theorem ClosedThroughFront.adjust {flag : StoreFlag} {V : Endpoint source} {strict : Bool} (h : p.ClosedThroughFront sub strict)
    {offset : ℕ → Space (E.n+E.k)} {small : Tendsto offset atTop (𝓝 0)}
    {fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0}
    {old : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a)}
    {out : Retention (E.adjustCoordinates offset small fixed old) V}
    (ins : out.sameInsertion p) (slots : ∀ x, (out.slot x).val = (p.slot x).val)
    (act : ActualStep D V .adjust) (maps : p.AdjacentMaps out) (passive : out.Passive)
    (same : out.SameStage sub) (room : out.MatchesAlongFree) :
    out.ClosedThroughFront sub strict := by
  have oldPath : (E.adjustCoordinates offset small fixed old).path =
      Position.append E E.path .adjust id id := by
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
  exact ClosedPairsFront.append_nonstore pairs closed frontRoom stores h.1.sameStage ins rfl (fun i => slots _)
    past later left right (by simp [Retention.step]) rfl (by intro j; rw [laterTime,pastTime]; rfl) maps
    (fun hl => absurd hl Bool.false_ne_true) (.of_not_narrow fun _ _ h => by cases h)

end Stores

#print axioms ClosedFront.compose_closed
#print axioms ClosedPairsFront.relax
#print axioms ClosedPairsFront.allow_last
#print axioms ClosedPairsFront.append
#print axioms ClosedPairsFront.reread
#print axioms ClosedPairsFront.of_quiet
#print axioms ClosedPairsFront.append_nonstore
#print axioms ClosedPairsFront.selectRight_map
#print axioms ClosedPairsFront.selectRight
#print axioms ClosedThroughFront.closed
#print axioms ClosedThroughFront.closedThrough
#print axioms ClosedThroughFront.advance
#print axioms ClosedThroughFront.selectRight
#print axioms ClosedPairsFront.selectAnchors
#print axioms ClosedPairsFront.moved
#print axioms ClosedPairsFront.solved
#print axioms ClosedPairsFront.storeRight
#print axioms ClosedThroughFront.storeRight
#print axioms ClosedThroughFront.adjust

end Hilbert16.CleanRoom.Retention
