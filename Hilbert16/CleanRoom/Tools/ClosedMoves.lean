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
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedSteps
import Hilbert16.CleanRoom.Tools.ClosedStore
import Hilbert16.CleanRoom.Tools.EmbeddedNamedSolve
import Hilbert16.CleanRoom.Tools.EmbeddedOrdinaryMove
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.RestrictionMovePair
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestRightSelection
import Hilbert16.CleanRoom.Tools.RetestSolvedNamedMaps
import Hilbert16.CleanRoom.Tools.SolvedStageReadings
import Hilbert16.CleanRoom.Transport
/-! # Closed pairings through the steps of a replay

Every step of a replay keeps the closed pairing: the earlier pairs are read
through the new maps, and the new pair is compared through the previous
comparison, which is closed at its own stage. While the old chart is a front
run of selections and cuts, the new one is, and the first charts stay compared.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open private Hilbert16.CleanRoom.Endpoint.selectAnchors_path from Hilbert16.CleanRoom.Calculus.RetestPairedSelection
open private Hilbert16.CleanRoom.Retention.narrow from Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing

section General

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A comparison at its stage with a closed pairing of all operations so far,
quiet operations allowed in front and none after the last pair; when strict,
between charts with the same number of names. -/
def ClosedThrough [flag : StoreFlag] {X D : Endpoint source} (p : Retention X D) (s : ℕ → ℕ)
    (strict : Bool := true) : Prop :=
  p.FrontStageAt flag.stored s ∧ ClosedPairs p s true false X.path D.path strict ∧ (strict = true → X.d = D.d)

theorem ClosedThrough.closed {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
    (h : p.ClosedThrough s strict) : p.Closed s strict :=
  .stage h.1 h.2.1.allow_last

theorem ClosedThrough.frontRoom {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
    (h : p.ClosedThrough s strict) : p.FrontRoomAt flag.stored :=
  h.1.frontRoom

theorem instructions_of_append {U E : Endpoint source} {i : Instruction}
    {f : Space (U.n+U.k) → Space (E.n+E.k)} {s : ℕ → ℕ}
    (h : U.path = Position.append E E.path i f s) : U.instructions = E.instructions ++ [i] := by
  unfold Endpoint.instructions
  rw [h, append_eq_reread, List.map_append, List.map_map]
  rfl

theorem front_of_append {U E : Endpoint source} {i : Instruction}
    {f : Space (U.n+U.k) → Space (E.n+E.k)} {s : ℕ → ℕ}
    (h : U.path = Position.append E E.path i f s) (old : ∀ j ∈ E.instructions, j.Front ∨ j = .adjust)
    (new : i.Front ∨ i = .adjust) : ∀ j ∈ U.instructions, j.Front ∨ j = .adjust := by
  rw [instructions_of_append h]
  intro j hj
  rcases List.mem_append.mp hj with hj | hj
  · exact old j hj
  · rw [List.mem_singleton.mp hj]
    exact new

/-- `front_of_append` with the flag. -/
theorem front_of_append_at {w : Bool} {U E : Endpoint source} {i : Instruction}
    {f : Space (U.n+U.k) → Space (E.n+E.k)} {s : ℕ → ℕ}
    (h : U.path = Position.append E E.path i f s) (old : ∀ j ∈ E.instructions, j.FrontAt w)
    (new : i.FrontAt w) : ∀ j ∈ U.instructions, j.FrontAt w := by
  rw [instructions_of_append h]
  intro j hj
  rcases List.mem_append.mp hj with hj | hj
  · exact old j hj
  · rw [List.mem_singleton.mp hj]
    exact new

theorem front_before_append {U E : Endpoint source} {i : Instruction}
    {f : Space (U.n+U.k) → Space (E.n+E.k)} {s : ℕ → ℕ}
    (h : U.path = Position.append E E.path i f s) (all : ∀ j ∈ U.instructions, j.Front ∨ j = .adjust) :
    (∀ j ∈ E.instructions, j.Front ∨ j = .adjust) ∧ (i.Front ∨ i = .adjust) := by
  rw [instructions_of_append h] at all
  exact ⟨fun j hj => all j (List.mem_append_left _ hj), all i (List.mem_append_right _ (List.mem_singleton_self _))⟩

/-- After an operation which is not in front and no correction, the front clause
holds trivially. -/
theorem FrontRoom.of_append {U V E : Endpoint source} {out : Retention U V} {i : Instruction}
    {f : Space (U.n+U.k) → Space (E.n+E.k)} {s : ℕ → ℕ}
    (h : U.path = Position.append E E.path i f s) (nf : ¬ (i.Front ∨ i = .adjust)) : out.FrontRoom :=
  fun all => absurd (front_before_append h all).2 nf

/-- `FrontRoom.of_append` with the flag. -/
theorem FrontRoomAt.of_append {w : Bool} {U V E : Endpoint source} {out : Retention U V} {i : Instruction}
    {f : Space (U.n+U.k) → Space (E.n+E.k)} {s : ℕ → ℕ}
    (h : U.path = Position.append E E.path i f s) (nf : ¬ (i.Front ∨ i = .adjust)) : out.FrontRoomAt w :=
  FrontRoomAt.intro fun all => absurd (front_before_append h all).2 nf

/-- A correction on both charts keeps the front clause when the comparison of
the first charts and the projection of the rooms are kept. -/
theorem FrontRoom.of_append_adjust {U V E D : Endpoint source} {p : Retention E D} {out : Retention U V}
    {f : Space (U.n+U.k) → Space (E.n+E.k)} {s : ℕ → ℕ}
    {g : Space (V.n+V.k) → Space (D.n+D.k)} {r : ℕ → ℕ}
    (left : U.path = Position.append E E.path .adjust f s)
    (right : V.path = Position.append D D.path .adjust g r) (h : p.FrontRoom)
    (fm : p.FrontMatch → out.FrontMatch)
    (maps : MapsTo p.project D.field.core.realDomain E.field.core.realDomain →
      MapsTo out.project V.field.core.realDomain U.field.core.realDomain) : out.FrontRoom := by
  intro all
  obtain ⟨front, m, mp⟩ := h (front_before_append left all).1
  exact ⟨front_of_append right front (Or.inr rfl), fm m, maps mp⟩

/-- `FrontRoom.of_append_adjust` with the flag. -/
theorem FrontRoomAt.of_append_adjust {w : Bool} {U V E D : Endpoint source} {p : Retention E D}
    {out : Retention U V} {f : Space (U.n+U.k) → Space (E.n+E.k)} {s : ℕ → ℕ}
    {g : Space (V.n+V.k) → Space (D.n+D.k)} {r : ℕ → ℕ}
    (left : U.path = Position.append E E.path .adjust f s)
    (right : V.path = Position.append D D.path .adjust g r) (h : p.FrontRoomAt w)
    (fm : p.FrontMatch → out.FrontMatch)
    (maps : MapsTo p.project D.field.core.realDomain E.field.core.realDomain →
      MapsTo out.project V.field.core.realDomain U.field.core.realDomain) : out.FrontRoomAt w :=
  FrontRoomAt.intro fun all => by
    obtain ⟨front, m, mp⟩ := h.apply (front_before_append left all).1
    exact ⟨front_of_append_at right front (Instruction.frontAt_of_front (Or.inr rfl)), fm m, maps mp⟩

/-- The front chart of a stage start stays a front chart of every later stage. -/
theorem FrontStage.advance {E D E' V : Endpoint source} {p : Retention E D} {out : Retention E' V}
    {s s' : ℕ → ℕ} (front : p.FrontStage s) (past : E.Earlier E') (later : D.Earlier V)
    (ins : out.sameInsertion p) (same : out.SameStage s') (passive : out.Passive)
    (room : out.MatchesAlongFree) (frontRoom : out.FrontRoom) : out.FrontStage s' := by
  obtain ⟨_,_,_,_,⟨Q,g,⟨QD,Qfront⟩,fm,insg,maps⟩,rows⟩ := front
  have key : ∀ {X₁ X₂ : Endpoint source} (_ : X₁ = X₂) (g : Retention X₁ Q), g.FrontMatch →
      MapsTo g.project Q.field.core.realDomain X₁.field.core.realDomain → out.sameInsertion g →
      ∃ g' : Retention X₂ Q, g'.FrontMatch ∧ out.sameInsertion g' ∧
        MapsTo g'.project Q.field.core.realDomain X₂.field.core.realDomain := by
    intro X₁ X₂ h g a c d
    subst h
    exact ⟨g,a,d,c⟩
  obtain ⟨g',fm',ins',maps'⟩ := key past.first_eq g fm maps (sameInsertion_trans ins insg)
  exact ⟨same,passive,room,frontRoom,⟨Q,g',⟨QD.trans later,Qfront⟩,fm',ins',maps'⟩,
    rows.advance past later ins⟩

/-- `FrontStage.advance` with the flag. -/
theorem FrontStageAt.advance {w : Bool} {E D E' V : Endpoint source} {p : Retention E D}
    {out : Retention E' V} {s s' : ℕ → ℕ} (front : p.FrontStageAt w s) (past : E.Earlier E')
    (later : D.Earlier V) (ins : out.sameInsertion p) (same : out.SameStage s') (passive : out.Passive)
    (room : out.MatchesAlongFree) (frontRoom : out.FrontRoomAt w) : out.FrontStageAt w s' := by
  obtain ⟨_,_,_,_,⟨Q,g,⟨QD,Qfront⟩,fm,insg,maps⟩,rows⟩ := front.unfold
  have key : ∀ {X₁ X₂ : Endpoint source} (_ : X₁ = X₂) (g : Retention X₁ Q), g.FrontMatch →
      MapsTo g.project Q.field.core.realDomain X₁.field.core.realDomain → out.sameInsertion g →
      ∃ g' : Retention X₂ Q, g'.FrontMatch ∧ out.sameInsertion g' ∧
        MapsTo g'.project Q.field.core.realDomain X₂.field.core.realDomain := by
    intro X₁ X₂ h g a c d
    subst h
    exact ⟨g,a,d,c⟩
  obtain ⟨g',fm',ins',maps'⟩ := key past.first_eq g fm maps (sameInsertion_trans ins insg)
  exact FrontStageAt.fold ⟨same,passive,room,frontRoom,⟨Q,g',⟨QD.trans later,Qfront⟩,fm',ins',maps'⟩,
    rows.advance past later ins⟩

/-- A step of the replay keeps the closed pairing. -/
theorem ClosedThrough.advance {flag : StoreFlag} {E D E' V : Endpoint source} {p : Retention E D} {out : Retention E' V}
    {s s' : ℕ → ℕ} {strict : Bool} (h : p.ClosedThrough s strict) (past : E.Earlier E') (later : D.Earlier V)
    (ins : out.sameInsertion p) (same : out.SameStage s') (passive : out.Passive)
    (room : out.MatchesAlongFree) (frontRoom : p.FrontRoomAt flag.stored → out.FrontRoomAt flag.stored)
    (pairs : ClosedPairs p s true false E.path D.path strict → p.Closed s strict →
      p.FrontRoomAt flag.stored → (strict = true → E.d = D.d) →
      ClosedPairs out s' true false E'.path V.path strict ∧ (strict = true → E'.d = V.d)) :
    out.ClosedThrough s' strict :=
  ⟨h.1.advance past later ins same passive room (frontRoom h.frontRoom),
    pairs h.2.1 h.closed h.frontRoom h.2.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Selecting anchors of the new chart alone keeps the front clause. -/
theorem FrontRoom.selectRight {E D : Endpoint source} {p : Retention E D} {t : ℕ → ℕ}
    (ht : StrictMono t) (h : p.FrontRoom) : (p.selectRight ht).FrontRoom := by
  intro all
  obtain ⟨front, fm, maps⟩ := h all
  exact ⟨front_of_append (D.selectAnchors_path t ht) front (Or.inl trivial), fm, maps⟩

set_option backward.isDefEq.respectTransparency false in
/-- `FrontRoom.selectRight` with the flag. -/
theorem FrontRoomAt.selectRight {w : Bool} {E D : Endpoint source} {p : Retention E D} {t : ℕ → ℕ}
    (ht : StrictMono t) (h : p.FrontRoomAt w) : (p.selectRight ht).FrontRoomAt w :=
  FrontRoomAt.intro fun all => by
    obtain ⟨front, fm, maps⟩ := h.apply all
    exact ⟨front_of_append_at (D.selectAnchors_path t ht) front (Instruction.frontAt_of_front (Or.inl trivial)),
      fm, maps⟩

set_option backward.isDefEq.respectTransparency false in
/-- Synchronized selections keep the front clause. -/
theorem FrontRoom.selectAnchors {E D : Endpoint source} {p : Retention E D} {old new : ℕ → ℕ}
    (hold : StrictMono old) (hnew : StrictMono new) (h : p.FrontRoom) :
    (p.selectAnchors hold hnew).FrontRoom := by
  intro all
  obtain ⟨front, fm, maps⟩ := h (front_before_append (E.selectAnchors_path old hold) all).1
  exact ⟨front_of_append (D.selectAnchors_path new hnew) front (Or.inl trivial), fm, maps⟩

set_option backward.isDefEq.respectTransparency false in
/-- `FrontRoom.selectAnchors` with the flag. -/
theorem FrontRoomAt.selectAnchors {w : Bool} {E D : Endpoint source} {p : Retention E D} {old new : ℕ → ℕ}
    (hold : StrictMono old) (hnew : StrictMono new) (h : p.FrontRoomAt w) :
    (p.selectAnchors hold hnew).FrontRoomAt w :=
  FrontRoomAt.intro fun all => by
    obtain ⟨front, fm, maps⟩ := h.apply (front_before_append (E.selectAnchors_path old hold) all).1
    exact ⟨front_of_append_at (D.selectAnchors_path new hnew) front (Instruction.frontAt_of_front (Or.inl trivial)),
      fm, maps⟩

set_option backward.isDefEq.respectTransparency false in
/-- A selection of the new chart alone, closed at its stage. -/
theorem ClosedThrough.selectRight {flag : StoreFlag} {E D : Endpoint source} {p : Retention E D} {sub t : ℕ → ℕ}
    {strict : Bool}
    (h : p.ClosedThrough sub strict) (ht : StrictMono t) (stage : (p.selectRight ht).SameStage (sub ∘ t))
    (passive : p.Passive) (room : p.MatchesAlongFree) :
    (p.selectRight ht).Closed (sub ∘ t) strict ∧ (p.selectRight ht).FrontRoomAt flag.stored ∧
      ClosedPairs (p.selectRight ht) (sub ∘ t) true true E.path (D.selectAnchors t ht).path strict ∧
      (strict = true → E.d = (D.selectAnchors t ht).d) := by
  have frontRoom := h.frontRoom.selectRight ht
  have pairs := h.2.1.selectRight ht
  have front : (p.selectRight ht).FrontStageAt flag.stored (sub ∘ t) :=
    h.1.advance (Or.inl rfl) (D.history.subsequence_earlier t ht) ⟨HEq.rfl,HEq.rfl,passive,rfl⟩
      stage passive room frontRoom
  exact ⟨.stage front pairs, frontRoom, pairs,
    fun hs => (h.2.2 hs).trans (d_of_append (D.selectAnchors_path t ht)).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- A closed pairing extended by a synchronized selection. -/
theorem ClosedPairs.selectAnchors {flag : StoreFlag} {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}
    {front strict : Bool} (pairs : ClosedPairs p sub front false E.path D.path strict)
    (closed : p.Closed sub strict)
    (room : p.FrontRoomAt flag.stored) (stores : strict = true → E.d = D.d) (same : p.SameStage sub)
    (passive : p.Passive)
    {old new anchor : ℕ → ℕ} (hold : StrictMono old) (hnew : StrictMono new)
    (clock : ∀ a, sub (new a) = old (anchor a)) :
    ClosedPairs (p.selectAnchors hold hnew) anchor front false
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

set_option backward.isDefEq.respectTransparency false in
/-- Two cuts whose rooms commute with the projection keep the front clause:
the cut rooms lie in the previous ones and carry the same real marks. -/
theorem FrontRoom.narrow {E D : Endpoint source} {p : Retention E D}
    {U : Set (Space E.n)} {W : Set (Space E.k)} {U' : Set (Space D.n)} {W' : Set (Space D.k)}
    (oldCut : Stage.cuttable E.slots U W) (newCut : Stage.cuttable D.slots U' W')
    (oldAnchors : ∀ a, E.anchors.point a ∈ productSet U W)
    (newAnchors : ∀ a, D.anchors.point a ∈ productSet U' W')
    (ordinary : MapsTo (fun t => t ∘ p.ordinary) U' U) (free : MapsTo (fun x => x ∘ p.free) W' W)
    (room : (p.narrow oldCut newCut oldAnchors newAnchors).MatchesAlongFree)
    (h : p.FrontRoom) : (p.narrow oldCut newCut oldAnchors newAnchors).FrontRoom := by
  have oldPath : (E.narrowTo U W oldCut oldAnchors).path =
      Position.append E E.path (.narrow U W) id id := by cases E; rfl
  have newPath : (D.narrowTo U' W' newCut newAnchors).path =
      Position.append D D.path (.narrow U' W') id id := by cases D; rfl
  intro all
  obtain ⟨front, ⟨_, erase, real⟩, _⟩ := h (front_before_append oldPath all).1
  refine ⟨front_of_append newPath front (Or.inl trivial),
    ⟨room, erase, fun x hx hp => real x ((newCut.choose 0).2.2.2 hx) ((oldCut.choose 0).2.2.2 hp)⟩, ?_⟩
  intro x hx
  change x ∈ productSet U' W' at hx
  obtain ⟨xU, xW⟩ := hx
  show p.project x ∈ productSet U W
  refine ⟨?_, ?_⟩
  · rw [show (fun j => p.project x (Fin.castAdd E.k j)) = D.field.ordinaryInput x ∘ p.ordinary from
      funext fun _ => Fin.append_left _ _ _]
    exact ordinary xU
  · rw [show (fun j => p.project x (Fin.natAdd E.n j)) = D.field.freeInput x ∘ p.free from
      funext fun _ => Fin.append_right _ _ _]
    exact free xW

set_option backward.isDefEq.respectTransparency false in
/-- `FrontRoom.narrow` with the flag. -/
theorem FrontRoomAt.narrow {w : Bool} {E D : Endpoint source} {p : Retention E D}
    {U : Set (Space E.n)} {W : Set (Space E.k)} {U' : Set (Space D.n)} {W' : Set (Space D.k)}
    (oldCut : Stage.cuttable E.slots U W) (newCut : Stage.cuttable D.slots U' W')
    (oldAnchors : ∀ a, E.anchors.point a ∈ productSet U W)
    (newAnchors : ∀ a, D.anchors.point a ∈ productSet U' W')
    (ordinary : MapsTo (fun t => t ∘ p.ordinary) U' U) (free : MapsTo (fun x => x ∘ p.free) W' W)
    (room : (p.narrow oldCut newCut oldAnchors newAnchors).MatchesAlongFree)
    (h : p.FrontRoomAt w) : (p.narrow oldCut newCut oldAnchors newAnchors).FrontRoomAt w := by
  have oldPath : (E.narrowTo U W oldCut oldAnchors).path =
      Position.append E E.path (.narrow U W) id id := by cases E; rfl
  have newPath : (D.narrowTo U' W' newCut newAnchors).path =
      Position.append D D.path (.narrow U' W') id id := by cases D; rfl
  refine FrontRoomAt.intro fun all => ?_
  obtain ⟨front, ⟨_, erase, real⟩, _⟩ := h.apply (front_before_append oldPath all).1
  refine ⟨front_of_append_at newPath front (Instruction.frontAt_of_front (Or.inl trivial)),
    ⟨room, erase, fun x hx hp => real x ((newCut.choose 0).2.2.2 hx) ((oldCut.choose 0).2.2.2 hp)⟩, ?_⟩
  intro x hx
  change x ∈ productSet U' W' at hx
  obtain ⟨xU, xW⟩ := hx
  show p.project x ∈ productSet U W
  refine ⟨?_, ?_⟩
  · rw [show (fun j => p.project x (Fin.castAdd E.k j)) = D.field.ordinaryInput x ∘ p.ordinary from
      funext fun _ => Fin.append_left _ _ _]
    exact ordinary xU
  · rw [show (fun j => p.project x (Fin.natAdd E.n j)) = D.field.freeInput x ∘ p.free from
      funext fun _ => Fin.append_right _ _ _]
    exact free xW

/-- A store is not in front. -/
theorem FrontRoom.absorbed {E V : Endpoint source} {f : PacketFormula (E.d + 1) E.n E.m E.k}
    {admitted : Stage.wellFormed E.slots E.anchors f} {old : (E.history.packet f).isSome}
    {pos : ((E.history.packet f).get old).Positive} {store : Stage.canStore E.slots E.anchors f old}
    (out : Retention (E.history.absorb f admitted old pos store).endpoint V) : out.FrontRoom :=
  FrontRoom.of_append (show (E.history.absorb f admitted old pos store).endpoint.path =
    Position.append E E.path (.absorb f) id
      (fun a => a + (Stage.store_tail E.slots E.anchors f old E.history.ready store).choose) by
      cases E; rfl) (by simp [Instruction.Front])

/-- `FrontRoom.absorbed` with the flag. -/
theorem FrontRoomAt.absorbed {w : Bool} {E V : Endpoint source} {f : PacketFormula (E.d + 1) E.n E.m E.k}
    {admitted : Stage.wellFormed E.slots E.anchors f} {old : (E.history.packet f).isSome}
    {pos : ((E.history.packet f).get old).Positive} {store : Stage.canStore E.slots E.anchors f old}
    (out : Retention (E.history.absorb f admitted old pos store).endpoint V) : out.FrontRoomAt w :=
  FrontRoomAt.of_append (show (E.history.absorb f admitted old pos store).endpoint.path =
    Position.append E E.path (.absorb f) id
      (fun a => a + (Stage.store_tail E.slots E.anchors f old E.history.ready store).choose) by
      cases E; rfl) (by simp [Instruction.Front])

end General

section Moved

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}
  {l l' : ℕ} {c : Space l} {c' : Space l'}
  {M : Move E.b c} {N : Move D.b c'} {old : (M.calculate E.slots).isSome}
  {new : (N.calculate D.slots).isSome}
  {oldSamples : RegimeAt (M.slots E.slots old 0).core (M.sample E.k E.anchors.point)}
  {newSamples : RegimeAt (N.slots D.slots new 0).core (N.sample D.k D.anchors.point)}
  {ordinary : Fin l ↪ Fin l'} {base : ∀ i, c' (ordinary i) = c i}

private theorem moved_noStores {a d : ℕ} {u : Space a} {v : Space d}
    (move : Move u v) : move.instruction.scalarStores = 0 := by
  cases move <;> rfl

local notation "movedRetention" => p.moved M N old new oldSamples newSamples ordinary base

set_option backward.isDefEq.respectTransparency false in
/-- A closed pairing extended by a matched ordinary move; quiet operations
after the last pair are allowed when the move is a restriction. -/
theorem ClosedPairs.moved {flag : StoreFlag} {front last strict : Bool}
    (pairs : ClosedPairs p sub front last E.path D.path strict)
    (closed : p.Closed sub strict) (room : p.FrontRoomAt flag.stored) (stores : strict = true → E.d = D.d)
    (stage : p.SameStage sub) (passive : p.Passive) (insertion : p.sameInsertion movedRetention)
    (operation : p.step M.instruction N.instruction) (opensIfLast : last = true → M.instruction.Opens) :
    ClosedPairs movedRetention sub front false (E.afterMove M old oldSamples).path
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
    a b ?_ ?_ operation (moved_noStores M) ?_ maps opensIfLast (.of_move M _)
  · rw [inputE a,timeE]
    exact left
  · rw [inputD b,timeD]
    exact right
  · rw [timeE,timeD]
    intro i
    rfl

private theorem move_not_front {a d : ℕ} {u : Space a} {v : Space d}
    (move : Move u v) : ¬ (move.instruction.Front ∨ move.instruction = .adjust) := by
  cases move <;> simp [Move.instruction, Instruction.Front]

/-- A matched ordinary move is not in front. -/
theorem FrontRoom.afterMove {V : Endpoint source} (out : Retention (E.afterMove M old oldSamples) V) :
    out.FrontRoom :=
  FrontRoom.of_append (show (E.afterMove M old oldSamples).path =
    Position.append E E.path M.instruction (M.input E.k) id by cases E; rfl) (move_not_front M)

/-- `FrontRoom.afterMove` with the flag. -/
theorem FrontRoomAt.afterMove {w : Bool} {V : Endpoint source}
    (out : Retention (E.afterMove M old oldSamples) V) : out.FrontRoomAt w :=
  FrontRoomAt.of_append (show (E.afterMove M old oldSamples).path =
    Position.append E E.path M.instruction (M.input E.k) id by cases E; rfl) (move_not_front M)

end Moved

section Solved

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {TU TW : Type} {MU KU NU MW KW NW dU dW q : ℕ}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU+1) → RealPacketField TU GU (NU+q) (Fin.append bU u)}
  {YW : Fin (dW+1) → RealPacketField TW GW (NW+q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A closed pairing extended by a matched regular solve. -/
theorem ClosedPairs.solved {flag : StoreFlag} {HU : StageHistory source YU BU}
    {HW : StageHistory source YW BW} (p : Retention HU.endpoint HW.endpoint)
    {sub t : ℕ → ℕ} {front strict : Bool}
    (pairs : ClosedPairs p sub front false HU.endpoint.path HW.endpoint.path strict)
    (closed : p.Closed sub strict) (room : p.FrontRoomAt flag.stored)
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
    ClosedPairs out t front false (HU.implicit idx regU okU sU strictU alongU).endpoint.path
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

/-- A solve is not in front. -/
theorem FrontRoom.solved {HU : StageHistory source YU BU} {V : Endpoint source}
    {idx : Fin q → Fin (dU+1)} {regU : Stage.Regular YU idx}
    {okU : (Stage.solveWithRaws YU BU idx HU.ready regU).isSome}
    {sU : ℕ → ℕ} {strictU : StrictMono sU}
    {alongU : RegimeAt (((Stage.solveWithRaws YU BU idx HU.ready regU).get okU).scalar 0).core
      (fun a => eraseGraphState (BU.point (sU a)))}
    (out : Retention (HU.implicit idx regU okU sU strictU alongU).endpoint V) : out.FrontRoom :=
  FrontRoom.of_append (HU.implicit_endpoint_path idx regU okU sU strictU alongU)
    (by simp [Instruction.Front])

/-- `FrontRoom.solved` with the flag. -/
theorem FrontRoomAt.solved {w : Bool} {HU : StageHistory source YU BU} {V : Endpoint source}
    {idx : Fin q → Fin (dU+1)} {regU : Stage.Regular YU idx}
    {okU : (Stage.solveWithRaws YU BU idx HU.ready regU).isSome}
    {sU : ℕ → ℕ} {strictU : StrictMono sU}
    {alongU : RegimeAt (((Stage.solveWithRaws YU BU idx HU.ready regU).get okU).scalar 0).core
      (fun a => eraseGraphState (BU.point (sU a)))}
    (out : Retention (HU.implicit idx regU okU sU strictU alongU).endpoint V) : out.FrontRoomAt w :=
  FrontRoomAt.of_append (HU.implicit_endpoint_path idx regU okU sU strictU alongU)
    (by simp [Instruction.Front])

end Solved

#print axioms ClosedThrough.closed
#print axioms instructions_of_append
#print axioms FrontRoom.of_append
#print axioms FrontRoom.of_append_adjust
#print axioms FrontStage.advance
#print axioms ClosedThrough.advance
#print axioms FrontRoom.selectRight
#print axioms FrontRoom.selectAnchors
#print axioms ClosedThrough.selectRight
#print axioms ClosedPairs.selectAnchors
#print axioms FrontRoom.narrow
#print axioms ClosedPairs.moved
#print axioms FrontRoom.afterMove
#print axioms FrontRoom.absorbed
#print axioms ClosedPairs.solved
#print axioms FrontRoom.solved

#print axioms front_of_append_at
#print axioms FrontRoomAt.of_append
#print axioms FrontRoomAt.of_append_adjust
#print axioms FrontStageAt.advance
#print axioms FrontRoomAt.selectRight
#print axioms FrontRoomAt.selectAnchors
#print axioms FrontRoomAt.narrow
#print axioms FrontRoomAt.absorbed
#print axioms FrontRoomAt.afterMove
#print axioms FrontRoomAt.solved

end Hilbert16.CleanRoom.Retention
