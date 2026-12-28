import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.EmbeddedQuietSelection
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RetestRightSelection
/-! # Extending a closed pairing by one actual operation

When both calculations perform one more matched operation, every earlier pair
keeps its stage comparison, read through the actual maps of the new operation,
and the new pair is compared through the previous comparison itself.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:43–48,256–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open private Hilbert16.CleanRoom.Endpoint.selectAnchors_path from Hilbert16.CleanRoom.Calculus.RetestPairedSelection

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A position read through the maps of a later operation. -/
abbrev readThrough {N M : ℕ} (f : Space M → Space N) (s : ℕ → ℕ) (q : Position source N) :
    Position source M :=
  ⟨q.before, q.instruction, q.input ∘ f, q.index ∘ s⟩

theorem append_eq_reread {N : ℕ} (E : Endpoint source) (ps : List (Position source (E.n+E.k)))
    (i : Instruction) (f : Space N → Space (E.n+E.k)) (s : ℕ → ℕ) :
    Position.append E ps i f s = ps.map (readThrough f s) ++ [⟨E, i, f, s⟩] := rfl

/-- One more operation adds the names it stores. -/
theorem d_of_append {U E : Endpoint source} {i : Instruction}
    {f : Space (U.n+U.k) → Space (E.n+E.k)} {s : ℕ → ℕ}
    (h : U.path = Position.append E E.path i f s) : U.d = E.d + i.scalarStores := by
  rw [← U.scalarStores, h, Position.append_scalarStores, E.scalarStores]

/-- Two paired operations keep equal numbers of names. -/
theorem d_step {U V E D E₀ D₀ : Endpoint source} {g : Retention E₀ D₀} {a b : Instruction}
    {f : Space (U.n+U.k) → Space (E.n+E.k)} {s : ℕ → ℕ}
    {f' : Space (V.n+V.k) → Space (D.n+D.k)} {s' : ℕ → ℕ}
    (left : U.path = Position.append E E.path a f s) (right : V.path = Position.append D D.path b f' s')
    (operation : g.step a b) (same : E.d = D.d) : U.d = V.d := by
  rw [d_of_append left, d_of_append right, same, Retention.step.scalarStores _ operation]

/-- A pairing outside its front run is a pairing in any position. -/
theorem ClosedPairs.relax {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front last strict : Bool} :
    ∀ {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairs p s false last xs ys strict → ClosedPairs p s front last xs ys strict
  | _, _, .nil => .nil
  | _, _, .pair g t c r o n st nm rest => .pair g t c r o n st nm rest
  | _, _, .quiet (cutRecord := qr) (cutPlaced := cp) e placed rest =>
    .quiet (cutRecord := qr) (cutPlaced := fun hF hns hs => match cp hF hns hs with
      | .inl h => Bool.noConfusion h
      | .inr h => .inr h) e (fun hs => match placed hs with
      | .inl h => Bool.noConfusion h
      | .inr h => .inr h) rest.relax

/-- A pairing without quiet operations after its last pair may have them. -/
theorem ClosedPairs.allow_last {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front strict : Bool} :
    ∀ {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairs p s front false xs ys strict → ClosedPairs p s front true xs ys strict
  | _, _, .nil => .nil
  | _, _, .pair g t c r o n st nm rest => .pair g t c r o n st nm rest.allow_last
  | _, _, .quiet (cutRecord := qr) (cutPlaced := cp) e placed rest =>
    .quiet (cutRecord := qr) (cutPlaced := cp) e (fun hs => match placed hs with
      | .inl h => .inl h
      | .inr (.inl ⟨h, _⟩) => Bool.noConfusion h
      | .inr (.inr h) => .inr (.inr h)) rest.allow_last
  | _, _, .frontAdjust c rest => .frontAdjust c rest.allow_last

/-- Two pairings in succession; quiet operations after the last pair of the
first stand directly before an old adjustment or restriction of the second. -/
theorem ClosedPairs.append {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front l last strict : Bool} :
    ∀ {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairs p s front l xs ys strict →
    ∀ {xs' : List (Position source (X.n+X.k))} {ys' : List (Position source (D.n+D.k))},
    ClosedPairs p s false last xs' ys' strict →
    (l = true → ∃ x xs'', xs' = x :: xs'' ∧ x.instruction.Opens) →
    ClosedPairs p s front last (xs ++ xs') (ys ++ ys') strict
  | _, _, .nil, _, _, second, _ => second.relax
  | _, _, .pair g t c r o n st nm rest, _, _, second, h => .pair g t c r o n st nm (rest.append second h)
  | _, _, .quiet (cutRecord := qr) (cutPlaced := cp) e placed rest, xs', _, second, h =>
    .quiet (cutRecord := qr)
      (cutPlaced := fun hF hns hs => match cp hF hns hs with
        | .inl f => .inl f
        | .inr ⟨x, xs'', eq, op, ns⟩ => .inr ⟨x, xs'' ++ xs', by rw [eq]; rfl, op, ns⟩)
      e (fun hs => match placed hs with
      | .inl f => .inl f
      | .inr (.inl ⟨hl, eq⟩) => .inr (.inr (match h hl with
          | ⟨x, xs'', e', op⟩ => ⟨x, xs'', by rw [eq, e']; rfl, op⟩))
      | .inr (.inr ⟨x, xs'', eq, op⟩) => .inr (.inr ⟨x, xs'' ++ xs', by rw [eq]; rfl, op⟩))
      (rest.append second h)
  | _, _, .frontAdjust c rest, _, _, second, h => .frontAdjust c (rest.append second h)

/-- A closed pairing read through later maps, every pair keeping its stage
comparison. -/
theorem ClosedPairs.reread {flag : StoreFlag} {X D U V : Endpoint source} {p : Retention X D} {out : Retention U V}
    {sub s : ℕ → ℕ} {front last strict : Bool}
    (fo : Space (U.n+U.k) → Space (X.n+X.k)) (so : ℕ → ℕ)
    (fn : Space (V.n+V.k) → Space (D.n+D.k)) (sn : ℕ → ℕ)
    (step : ∀ (x : Position source (X.n+X.k)) (y : Position source (D.n+D.k))
      (g : Retention x.before y.before) (t : ℕ → ℕ),
      p.StepVia sub x y g t → out.StepVia s (readThrough fo so x) (readThrough fn sn y) g t)
    (quiet : ∀ i, p.quietWithNames i → out.quietWithNames i)
    (old : X.Earlier U) (new : D.Earlier V) :
    ∀ {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairs p sub front last xs ys strict →
      ClosedPairs out s front last (xs.map (readThrough fo so)) (ys.map (readThrough fn sn)) strict
  | _, _, .nil => .nil
  | _, _, .pair g t c r o n st nm rest =>
    .pair g t c r (o.trans old) (n.trans new) (step _ _ g t st) nm
      (ClosedPairs.reread fo so fn sn step quiet old new rest)
  | _, _, .quiet (cutRecord := qr) (cutPlaced := cp) e placed rest =>
    .quiet (cutRecord := qr)
      (cutPlaced := fun hF hns hs => match cp hF hns hs with
        | .inl h => .inl h
        | .inr ⟨x, xs', eq, op, ns⟩ => .inr ⟨readThrough fo so x, xs'.map (readThrough fo so), by rw [eq]; rfl, op, ns⟩)
      (quiet _ e)
      (fun hs => match placed hs with
       | .inl h => .inl h
       | .inr (.inl ⟨h, eq⟩) => .inr (.inl ⟨h, by rw [eq]; rfl⟩)
       | .inr (.inr ⟨x, xs', eq, op⟩) => .inr (.inr ⟨readThrough fo so x, xs'.map (readThrough fo so),
          by rw [eq]; rfl, op⟩))
      (ClosedPairs.reread fo so fn sn step quiet old new rest)
  | _, _, .frontAdjust c rest => .frontAdjust c (ClosedPairs.reread fo so fn sn step quiet old new rest)

variable {E D : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- An earlier pair read through a matched operation which stores no name. -/
theorem StepVia.append_nonstore {p : Retention E D} {sub : ℕ → ℕ}
    {U V : Endpoint source} {out : Retention U V} {s : ℕ → ℕ}
    (insertion : out.sameInsertion p) (count : E.d = U.d)
    (names : ∀ i : Fin (E.d+1), (out.slot (Fin.cast (congrArg (·+1) count) i)).val = (p.slot i).val)
    (old : E.Earlier U) (new : D.Earlier V)
    (clock : ∀ j, sub (D.indexAt V new j) = E.indexAt U old (s j))
    (maps : p.AdjacentMaps out)
    {prev : Position source (E.n+E.k)} {next : Position source (D.n+D.k)}
    {g : Retention prev.before next.before} {t : ℕ → ℕ} (h : p.StepVia sub prev next g t) :
    out.StepVia s (readThrough (E.inputAt U old) (E.indexAt U old) prev)
      (readThrough (D.inputAt V new) (D.indexAt V new) next) g t := by
  obtain ⟨same,keep,step,slots,store,index,read,cut⟩ := h
  refine ⟨same,⟨keep.1.trans insertion.1,keep.2.1.trans insertion.2.1,keep.2.2.1,
    keep.2.2.2.trans insertion.2.2.2⟩,step,?_,?_,?_,?_,cut⟩
  · intro i
    obtain ⟨j,jval,jname⟩ := slots i
    exact ⟨Fin.cast (congrArg (·+1) count) j,jval,(names j).trans jname⟩
  · change match prev.instruction with
      | .absorb _ => ∃ j : Fin (U.d+1), j.val=prev.before.d+1 ∧ (out.slot j).val=next.before.d+1
      | _ => True
    generalize typed : prev.instruction = instr at store ⊢
    cases instr <;> try trivial
    obtain ⟨j,jval,jname⟩ := store
    exact ⟨Fin.cast (congrArg (·+1) count) j,jval,(names j).trans jname⟩
  · filter_upwards [(Endpoint.indexAt_strictMono new).tendsto_atTop.eventually index] with j hj
    change t (next.index (D.indexAt V new j)) = prev.index (E.indexAt U old (s j))
    rw [← clock j]
    exact hj
  · intro B
    filter_upwards [maps old new B,out.project_admitted_free B,read.on_earlier new B] with j map admitted earlier free
    have oldInside := old.inside _ (admitted free)
    have retained : p.FreeAdmitted (D.inputAt V new (B.point j)) := by
      unfold FreeAdmitted
      rw [(map free).self_of_nhds]
      exact ((E.field.core.real_domain_product _).mp oldInside).2
    have cont := (new.analytic_input (B.point j) (B.admissible j)).continuousAt
    filter_upwards [map free,cont.tendsto.eventually (earlier retained)] with x last first
    change g.project (next.input (D.inputAt V new x)) = prev.input (E.inputAt U old (out.project x))
    rw [first,last]

/-- A quiet operation stays quiet after a matched operation which stores no name. -/
theorem quietWithNames.append_nonstore {p : Retention E D} {U V : Endpoint source}
    {out : Retention U V} (count : E.d = U.d)
    (names : ∀ i : Fin (E.d+1), (out.slot (Fin.cast (congrArg (·+1) count) i)).val = (p.slot i).val)
    {i : Instruction} (h : p.quietWithNames i) : out.quietWithNames i := by
  refine ⟨h.1,?_⟩
  have nameQuiet := h.2
  cases i <;> try trivial
  intro ⟨j,hj⟩
  let j' := Fin.cast (congrArg (·+1) count.symm) j
  have same : Fin.cast (congrArg (·+1) count) j' = j := Fin.ext rfl
  have image := congrArg (fun y => (out.slot y).val) same
  exact nameQuiet ⟨j',(names j').symm.trans (image.trans hj)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The new pair is compared through the previous comparison. -/
theorem StepVia.append_last {p : Retention E D} {sub : ℕ → ℕ} (stage : p.SameStage sub)
    {U V : Endpoint source} {out : Retention U V} {s : ℕ → ℕ}
    (insertion : out.sameInsertion p) (count : E.d = U.d)
    (names : ∀ i : Fin (E.d+1), (out.slot (Fin.cast (congrArg (·+1) count) i)).val = (p.slot i).val)
    (old : E.Earlier U) (new : D.Earlier V) {a b : Instruction}
    (operation : p.step a b) (noName : a.scalarStores = 0)
    (clock : ∀ j, sub (D.indexAt V new j) = E.indexAt U old (s j))
    (maps : p.AdjacentMaps out) (cut : p.CutTube a b) :
    out.StepVia s ⟨E,a,E.inputAt U old,E.indexAt U old⟩ ⟨D,b,D.inputAt V new,D.indexAt V new⟩ p sub := by
  refine ⟨stage,insertion,operation,?_,?_,Eventually.of_forall clock,maps old new,cut⟩
  · intro i
    exact ⟨Fin.cast (congrArg (·+1) count) i,rfl,names i⟩
  · cases a <;> simp [Instruction.scalarStores] at noName ⊢

/-- A closed pairing extended by a matched operation which stores no name, the
new pair compared through the previous comparison. -/
theorem ClosedPairs.append_nonstore {flag : StoreFlag} {p : Retention E D} {sub : ℕ → ℕ} {front l strict : Bool}
    (prefixPairs : ClosedPairs p sub front l E.path D.path strict) (closed : p.Closed sub strict)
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
    ClosedPairs out s front false U.path V.path strict ∧ (strict = true → U.d = V.d) := by
  refine ⟨?_, fun hs => d_step left right operation (stores hs)⟩
  rw [left, right, append_eq_reread, append_eq_reread]
  exact (prefixPairs.reread _ _ _ _
      (fun _ _ _ _ h => h.append_nonstore insertion count names old new clock maps)
      (fun _ h => quietWithNames.append_nonstore count names h) old new).append
    (.pair p sub closed room old new
      (StepVia.append_last stage insertion count names old new operation noName clock maps cut) stores .nil)
    (fun h => ⟨_, _, rfl, opensIfLast h⟩)

set_option backward.isDefEq.respectTransparency false in
/-- Selecting anchors of the new chart keeps every earlier pair. -/
theorem StepVia.selectRight {p : Retention E D} {sub t : ℕ → ℕ} (ht : StrictMono t)
    {prev : Position source (E.n+E.k)} {next : Position source (D.n+D.k)}
    {g : Retention prev.before next.before} {s : ℕ → ℕ} (h : p.StepVia sub prev next g s) :
    (p.selectRight ht).StepVia (sub ∘ t) prev (readThrough id t next) g s := by
  obtain ⟨later,input,_⟩ := Endpoint.at_last_step (D.selectAnchors_path t ht)
  obtain ⟨stage,keep,step,slots,store,clock,maps,cut⟩ := h
  refine ⟨stage,keep,step,slots,store,ht.tendsto_atTop.eventually clock,?_,cut⟩
  intro B
  have pull := maps.on_earlier later B
  rwa [input] at pull

/-- Selecting anchors of the new chart keeps a closed pairing. -/
theorem ClosedPairs.selectRight_map {flag : StoreFlag} {p : Retention E D} {sub t : ℕ → ℕ} (ht : StrictMono t)
    (later : D.Earlier (D.selectAnchors t ht)) {front strict : Bool} :
    ∀ {xs : List (Position source (E.n+E.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairs p sub front false xs ys strict →
      ClosedPairs (p.selectRight ht) (sub ∘ t) front false xs (ys.map (readThrough id t)) strict
  | _, _, .nil => .nil
  | _, _, .pair g s c r o n st nm rest =>
    .pair g s c r o (n.trans later) (st.selectRight ht) nm (ClosedPairs.selectRight_map ht later rest)
  | _, _, .quiet (cutRecord := qr) (cutPlaced := cp) e placed rest =>
    .quiet (cutRecord := qr) (cutPlaced := cp) e placed (ClosedPairs.selectRight_map ht later rest)
  | _, _, .frontAdjust c rest => .frontAdjust c (ClosedPairs.selectRight_map ht later rest)

/-- Selecting anchors of the new chart after a closed pairing: the selection is
a quiet operation after the last pair. -/
theorem ClosedPairs.selectRight {flag : StoreFlag} {p : Retention E D} {sub t : ℕ → ℕ} (ht : StrictMono t) {front strict : Bool}
    (pairs : ClosedPairs p sub front false E.path D.path strict) :
    ClosedPairs (p.selectRight ht) (sub ∘ t) front true E.path (D.selectAnchors t ht).path strict := by
  obtain ⟨later,_,_⟩ := Endpoint.at_last_step (D.selectAnchors_path t ht)
  rw [D.selectAnchors_path t ht, append_eq_reread, ← List.append_nil E.path]
  exact (pairs.selectRight_map ht later).append (.quiet (cutRecord := QuietCut.of_select rfl) (cutPlaced := fun _ hns _ => absurd rfl hns)
    ⟨trivial,trivial⟩ (fun _ => .inr (.inl ⟨rfl, rfl⟩)) .nil)
    (fun h => Bool.noConfusion h)


#print axioms append_eq_reread
#print axioms ClosedPairs.relax
#print axioms ClosedPairs.allow_last
#print axioms ClosedPairs.append
#print axioms ClosedPairs.reread
#print axioms StepVia.append_nonstore
#print axioms quietWithNames.append_nonstore
#print axioms StepVia.append_last
#print axioms ClosedPairs.append_nonstore
#print axioms StepVia.selectRight
#print axioms ClosedPairs.selectRight_map
#print axioms ClosedPairs.selectRight

end Hilbert16.CleanRoom.Retention
