import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestSingleNarrow
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.FrontInclusion
import Hilbert16.CleanRoom.Tools.MatchedRoomHistory
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.NamedReplaySuffix
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.RestrictionMatchesFree
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RoomHistory
/-! # A retested start on its first chart cut to the old room

The new chart of a retest may be cut to the preimage of the room of the
old chart. The cut contains the anchors and every compared point, so the
retained comparisons survive it, and the old history replays on the cut
chart. After this front run every point of the new room projects into the
room of the old first chart.
Source: `03-separation.tex:91–93`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:233–239,254–262,636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A product cut appends one narrowing position to the history. -/
theorem Endpoint.narrowTo_path (D : Endpoint source) (U : Set (Space D.n)) (W : Set (Space D.k))
    (cut : Stage.cuttable D.slots U W) (points : ∀ a, D.anchors.point a ∈ productSet U W) :
    (D.narrowTo U W cut points).path = Position.append D D.path (.narrow U W) id id := by
  cases D
  rfl

theorem Endpoint.narrowTo_instructions (D : Endpoint source) (U : Set (Space D.n))
    (W : Set (Space D.k)) (cut : Stage.cuttable D.slots U W)
    (points : ∀ a, D.anchors.point a ∈ productSet U W) :
    (D.narrowTo U W cut points).instructions = D.instructions ++ [.narrow U W] := by
  unfold Endpoint.instructions
  rw [D.narrowTo_path U W cut points]
  exact Position.append_instructions (E := D) (.narrow U W) id id

namespace Retention

variable {E D J : Endpoint source} (p : Retention E D)
  {U : Set (Space D.n)} {W : Set (Space D.k)} (cut : Stage.cuttable D.slots U W)
  (points : ∀ a, D.anchors.point a ∈ productSet U W)

/-- The retained names and inputs are unchanged by a product cut of the
target chart alone. -/
def narrowRight : Retention E (D.narrowTo U W cut points) where
  node := p.node
  free := p.free
  ordinary := p.ordinary
  slot := p.slot
  zero := p.zero
  base := p.base
  original := p.original
  oldFree := p.oldFree
  freeNode := p.freeNode
  dependent := p.dependent
  coefficients := p.coefficients
  unused := p.unused

set_option backward.isDefEq.respectTransparency false in
/-- A cut of the target containing every compared point keeps the stage
comparison. -/
theorem sameStage_narrowRight {sub : ℕ → ℕ} (same : p.SameStage sub)
    (covers : ∀ x ∈ D.field.core.realDomain, p.project x ∈ E.field.core.realDomain →
      x ∈ productSet U W) :
    (p.narrowRight cut points).SameStage sub := by
  obtain ⟨clock, hits, indices, ⟨r, hr, room⟩, arrays⟩ := same
  refine ⟨clock, hits, indices, ⟨r, hr, ?_⟩, arrays⟩
  filter_upwards [room] with a access
  obtain ⟨ε, hε, checked⟩ := access
  refine ⟨ε, hε, fun x ox fx => ?_⟩
  obtain ⟨hx, hy, input, scale, slots⟩ := checked x ox fx
  have xnew : x ∈ productSet U W := covers x hx hy
  refine ⟨xnew, hy, input, fun j => ?_, slots⟩
  have new := recutField_restriction U W (D.slots 0) (cut.choose 0) (cut.choose_spec.complex 0)
  exact (congrFun (new.scale x xnew) (p.node j)).trans (scale j)

set_option backward.isDefEq.respectTransparency false in
/-- A cut of the target keeps the comparison along every regime of the
cut chart. -/
theorem MatchesAlongFree.narrowRight (h : p.MatchesAlongFree) :
    (p.narrowRight cut points).MatchesAlongFree := by
  let D' := D.narrowTo U W cut points
  intro V
  have cmp := h.pullback_free (K := D'.field.core) id
    (fun x hx => (cut.choose 0).2.2.2 hx) (fun _ _ => rfl)
    (fun V => ⟨id, strictMono_id, V.ordinary_converges⟩) V
  filter_upwards [cmp] with a prev free
  filter_upwards [D'.field.core.realDomain_open.mem_nhds (V.admissible a), prev free] with x hx eq
  refine ⟨hx, eq.2.1, eq.2.2.1, ?_, eq.2.2.2.2⟩
  intro j
  have new := recutField_restriction U W (D.slots 0) (cut.choose 0) (cut.choose_spec.complex 0)
  exact (congrFun (new.scale x hx) (p.node j)).trans (eq.2.2.2.1 j)

set_option backward.isDefEq.respectTransparency false in
/-- A cut of the target appends one quiet position beyond the paired
operations, which stay valid on every admitted regime of the cut chart. -/
theorem EmbeddedFreeSteps.narrowRight {sub : ℕ → ℕ} (steps : p.EmbeddedFreeSteps sub) :
    (p.narrowRight cut points).EmbeddedFreeSteps sub := by
  let D' := D.narrowTo U W cut points
  let out := p.narrowRight cut points
  let copy (q : Position source (D.n+D.k)) : Position source (D'.n+D'.k) :=
    ⟨q.before, q.instruction, q.input ∘ id, q.index ∘ id⟩
  have path : D'.path = Position.append D D.path (.narrow U W) id id := D.narrowTo_path U W cut points
  obtain ⟨later, input, _⟩ := Endpoint.at_last_step path
  have pre : PairedPaths (out.EmbeddedFreeStep sub) (fun q => out.quietWithNames q.instruction)
      E.path (D.path.map copy) := by
    rw [← List.map_id E.path]
    apply PairedPaths.map steps id copy
    · intro old new h
      obtain ⟨g, s, stage, keep, step, slots, store, clock, maps⟩ := h
      refine ⟨g, s, stage, keep, step, slots, store, clock, ?_⟩
      intro B
      have pull := maps.on_earlier later B
      rwa [input] at pull
    · intro _ h
      exact h
  unfold EmbeddedFreeSteps
  rw [path, ← List.append_nil E.path]
  exact pre.append (.quiet ⟨trivial, trivial⟩ .nil)

set_option backward.isDefEq.respectTransparency false in
/-- The replay data survive a cut of the target which contains every
compared point and admits every retained free input of the old room. -/
theorem NamedReplayData.narrowRight {sub track : ℕ → ℕ} (data : p.NamedReplayData J sub track)
    (covers : ∀ x ∈ D.field.core.realDomain, p.project x ∈ E.field.core.realDomain →
      x ∈ productSet U W)
    (admits : ∀ v ∈ D.field.core.freeDomain, v ∘ p.free ∈ E.field.core.freeDomain → v ∈ W) :
    (p.narrowRight cut points).NamedReplayData J sub track := by
  refine ⟨data.passive, p.sameStage_narrowRight cut points data.stage covers,
    MatchesAlongFree.narrowRight p cut points data.room, data.background,
    EmbeddedFreeSteps.narrowRight p cut points data.steps, data.hits, data.added, ?_⟩
  change D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain) ∧
    ∀ x ∈ D.field.core.freeDomain, x ∘ p.free ∈ E.field.core.freeDomain → x ∈ W
  exact ⟨data.cuts, admits⟩

set_option backward.isDefEq.respectTransparency false in
/-- The target chart may be cut to the preimage of the room of the old
chart. The replay data survive, and every point of the cut room projects
into the old room. Source: `03-separation.tex:91–93`, `04-calculus.tex:1121–1125`. -/
theorem NamedReplayData.cut_to_room {sub track : ℕ → ℕ} (data : p.NamedReplayData J sub track) :
    ∃ (U : Set (Space D.n)) (W : Set (Space D.k)) (cut : Stage.cuttable D.slots U W)
      (points : ∀ a, D.anchors.point a ∈ productSet U W),
      (p.narrowRight cut points).NamedReplayData J sub track ∧
      MapsTo (p.narrowRight cut points).project (D.narrowTo U W cut points).field.core.realDomain
        E.field.core.realDomain := by
  let C := E.field.core
  have inside : Inside C C.ordinaryDomain C.freeDomain :=
    ⟨C.ordinaryDomain_open, C.ordinary_contains, C.freeDomain_open,
      fun x hx => (C.real_domain_product x).mpr hx⟩
  have anchors (a : ℕ) : E.anchors.point a ∈ productSet C.ordinaryDomain C.freeDomain :=
    (C.real_domain_product _).mp (E.anchors.admissible a)
  obtain ⟨_, ord, free, refined, newCut⟩ := p.narrow_rooms_exact data.hits inside anchors
  have reads (x : Space (D.n+D.k)) :
      (fun j => p.project x (Fin.castAdd E.k j)) = (fun j => x (Fin.castAdd D.k j)) ∘ p.ordinary ∧
      (fun j => p.project x (Fin.natAdd E.n j)) = (fun j => x (Fin.natAdd D.n j)) ∘ p.free :=
    ⟨funext fun _ => Fin.append_left _ _ _, funext fun _ => Fin.append_right _ _ _⟩
  refine ⟨_, _, newCut, refined, data.narrowRight p newCut refined ?_ ?_, ?_⟩
  · intro x hx hy
    have here := (D.field.core.real_domain_product x).mp hx
    have there := (C.real_domain_product _).mp hy
    rw [(reads x).1, (reads x).2] at there
    exact ⟨⟨here.1, there.1⟩, ⟨here.2, there.2⟩⟩
  · intro v hv hv'
    exact ⟨hv, hv'⟩
  · intro x hx
    apply (C.real_domain_product _).mpr
    change (fun j => p.project x (Fin.castAdd E.k j)) ∈ C.ordinaryDomain ∧
      (fun j => p.project x (Fin.natAdd E.n j)) ∈ C.freeDomain
    rw [(reads x).1, (reads x).2]
    exact ⟨ord hx.1, free hx.2⟩

end Retention

set_option backward.isDefEq.respectTransparency false in
/-- A retested start pays the inclusion of its room: replay the old
history from its first chart onto the new chart cut to the preimage of
the old first room. After this front run every point of the new room
projects into the old first room.
Source: `03-separation.tex:91–93`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:233–239,254–262,636–659`. -/
theorem retested_start_included (calculus : Packages.FormulaPacketClosure source)
    (arrays : PureSelectedGraphArrays source) {E D J : Endpoint source} (p : Retention E.first D)
    {u v : ℕ → ℕ} (hv : StrictMono v) (first : D.first = J)
    (front : ∀ i ∈ D.instructions, i.Front)
    (data : p.NamedReplayData J (E.first.indexAt E E.first_earlier ∘ v) u)
    (g : Retention E.first J) (inserted : p.sameInsertion g)
    (corrected : FloorPlan.correctedAt (V := E) g v u) :
    Reached source fun V => V.first = J ∧ ∃ (out : Retention E V) (w : ℕ → ℕ),
      out.sameInsertion g ∧ out.NamedReplayData J (v ∘ w) (u ∘ w) ∧ out.FrontIncluded := by
  obtain ⟨U, W, cut, points, data', maps⟩ := Retention.NamedReplayData.cut_to_room p data
  let D' := D.narrowTo U W cut points
  let p' := p.narrowRight cut points
  have first' : D'.first = J := (D.first_narrowTo U W cut points).trans first
  apply Reached.elim (E.first_earlier.replay_named_suffix p' calculus arrays hv first' data' g
    inserted corrected)
  rintro V ⟨out, w, same, dataOut, prior, _⟩
  have frontOf : D'.FrontOf V := by
    refine ⟨prior, fun i hi => ?_⟩
    rw [D.narrowTo_instructions U W cut points] at hi
    rcases List.mem_append.mp hi with old | new
    · exact .inl (front i old)
    · rw [List.mem_singleton.mp new]
      exact .inl trivial
  exact V.reached _ ⟨prior.first_eq.symm.trans first', out, w,
    Retention.sameInsertion_trans same inserted, dataOut, D', p', frontOf, same, maps⟩

#print axioms Endpoint.narrowTo_instructions
#print axioms Retention.sameStage_narrowRight
#print axioms Retention.MatchesAlongFree.narrowRight
#print axioms Retention.EmbeddedFreeSteps.narrowRight
#print axioms Retention.NamedReplayData.narrowRight
#print axioms Retention.NamedReplayData.cut_to_room
#print axioms retested_start_included

end Hilbert16.CleanRoom
