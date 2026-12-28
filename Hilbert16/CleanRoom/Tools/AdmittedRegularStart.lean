import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestAncestorClock
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedReplay
import Hilbert16.CleanRoom.Tools.AdmittedReplayRootRoom
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.CompletedReplayHits
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.FixedRegularReplay
import Hilbert16.CleanRoom.Tools.MatchedProductRoom
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionReplayFields
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RootReadingCut
import Hilbert16.CleanRoom.Tools.TraceChangeLift
import Hilbert16.CleanRoom.Tools.TraceMaps
import Hilbert16.CleanRoom.Transport
import Hilbert16.FlagSequences.ExponentTransport
/-! # The active block replayed on an admitted chart

The replay of the active block on an admitted chart, recorded operation
by operation, is a segment of structural changes of that chart on the
same clock, with the same input maps and the same literal factors. Its
old names keep their positions. Read on a common tail and product cut
it hits the original block exactly.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,636–673,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- An actual operation never removes a name. -/
theorem ActualStep.d_le {U V : Endpoint source} {i : Instruction} (h : ActualStep U V i) : U.d ≤ V.d := by
  cases h <;> first | exact le_rfl | exact Nat.le_succ _

/-- The old names keep their positions along a replayed continuation. -/
theorem Retention.Trace.nameAt {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'}
    {is js : List Instruction} (h : p.Trace r is js) {a v : ℕ} (ha : a ≤ E.d) (name : p.NameAt a v) :
    r.NameAt a v := by
  revert ha name
  induction h with
  | nil => exact fun _ name => name
  | cons actual _ record _ ih => exact fun ha name => ih (ha.trans actual.d_le) (record.nameAt ha name)
  | selected _ _ _ _ slots _ _ ih =>
    intro ha name
    apply ih ha
    intro x hx
    rw [slots x]
    exact name x hx

namespace Segment

variable {X W J K : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The active block replayed operation by operation on an admitted
chart is a segment of that chart on the reference clock. -/
theorem replay_admitted_start (B : Segment X X W) (plain : B.Plain)
    (replayable : ∀ c ∈ B.changes, c.Replayable)
    (q : Retention X J) (t : ℕ → ℕ) (start : q.Starts t)
    (earlier : J.Earlier K) (p : Retention W K) (s : ℕ → ℕ) (stage : p.SameStage s)
    {js : List Instruction} (trace : q.Trace p (W.instructions.drop X.path.length) js) :
    ∃ C : Segment X J K, C.retention = q ∧ C.clock = t ∧ C.changes.length = B.changes.length ∧
      (∀ c ∈ C.changes, c.Structural) ∧ C.shape.length = B.shape.length ∧
      List.Forall₂ Shape.Replayed B.shape C.shape ∧
      (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
      (∀ᶠ a in atTop, C.index a = B.index (s a)) ∧
      p.AlongFree (fun x => C.input x = B.input (p.project x)) ∧
      C.literalFactors = B.literalFactors.map
        (Hilbert16.FlagSequences.extendScaleCoefficient C.retention.node) := by
  have flat : W.instructions.drop X.path.length = B.changes.flatMap Change.instructions := by
    rw [← B.expands,show X.path.length = X.instructions.length by simp [Endpoint.instructions],
      List.drop_left]
  rw [flat] at trace
  obtain ⟨cs,eq,struct,_,shapes,length,keep,_,replayed⟩ :=
    Change.replay_traced_list B.changes replayable trace (rfl : J.n-X.n = J.n-X.n) rfl rfl
  obtain ⟨hK,_,hm,hk⟩ := trace.instructions
  let C : Segment X J K := {
    retention := q
    clock := t
    initial := start
    earlier := earlier
    sameFlag := hm.symm
    sameFree := hk.symm
    changes := cs
    expands := by rw [eq,hK] }
  refine ⟨C,rfl,rfl,length,struct,shapes.symm,replayed,keep,?_,?_,?_⟩
  · have clock := start.reference_clock
    obtain ⟨mono,ancestor⟩ := Endpoint.ancestor_clock earlier
    filter_upwards [mono.tendsto_atTop.eventually clock,stage.2.2.1] with a ha hb
    apply X.history.strict.injective
    calc X.index (C.index a) = J.index (J.indexAt K earlier a) := ha.symm
      _ = K.index a := congrFun ancestor a
      _ = W.index (s a) := hb
      _ = X.index (B.index (s a)) := by
        rw [plain.index]
        exact (congrFun (Endpoint.ancestor_clock B.earlier).2 (s a)).symm
  · intro V
    filter_upwards [trace.maps B.earlier earlier V] with a cmp free
    refine (cmp free).mono fun x e => ?_
    rw [plain.input]
    exact e
  · have lits := trace.literals (rfl : X.m = X.m) (rfl : J.m = J.m) q.node HEq.rfl
    change (cs.flatMap Change.instructions).flatMap (Instruction.literalExponents J.m) = _
    rw [eq,lits]
    rfl

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Read the original block on the replay at every point of its
selected room, for a replay on an admitted chart; the old names are
read through their recorded positions. -/
theorem admitted_replay_hits_with_cut_and_clock (B : Segment X X W) (plain : B.Plain) (hits : B.Hits)
    (C : Segment X J K) (p : Retention W K) (s : ℕ → ℕ) (adm : p.Replays s)
    (ins : p.sameInsertion C.retention)
    (slots : ∀ j : Fin (X.d+1), (C.retention.slot j).val = (p.slot (B.outputSlot j hits.slots)).val)
    (clock : ∀ᶠ a in atTop, C.index a = B.index (s a))
    (compare : p.AlongFree (fun x => C.input x = B.input (p.project x))) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (O : Set (Space K.n)) (F : Set (Space K.k))
      (cut : Stage.cuttable K.slots O F) (keep : ∀ a, K.anchors.point (t a) ∈ productSet O F),
      let E := (K.selectedCut ht cut keep).endpoint
      ∃ (S : Segment W K E), S.retention = p ∧ S.clock = s ∧ S.Hits ∧ S.atStart = id ∧
      S.index = s ∘ t ∧ S.changes = [.select,.narrow O F] ∧ (C.extend S.suffix).Hits ∧
      (C.extend S.suffix).index = B.index ∘ S.index ∧
      (∀ x ∈ E.field.core.realDomain, (C.extend S.suffix).input x = B.input (S.input x)) ∧
      (∀ {pw : ℕ} {ρ : ℕ → ℝ}, (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn K.anchors.point ρ pw (frozenSlice p.free K.anchors.point) K.field.core.realDomain →
        RoomIn E.anchors.point (ρ ∘ t) pw (frozenSlice S.retention.free E.anchors.point)
          E.field.core.realDomain) ∧
      (W.history.chain.cutsKeepSlices → K.history.chain.cutsKeepSlices →
        RoomIn E.anchors.point (fun _ => 1) 0 (frozenSlice E.oldFree E.anchors.point)
          E.field.core.realDomain) := by
  classical
  have matched := adm.room
  let W₀ : Set (Space K.k) := (fun z : Space K.k => z ∘ p.free) ⁻¹' W.field.core.freeDomain
  have openW₀ : IsOpen W₀ := W.field.core.freeDomain_open.preimage (continuous_pi fun j => continuous_apply (p.free j))
  have freeEq (x : Space (K.n+K.k)) : p.FreeAdmitted x ↔ K.field.freeInput x ∈ W₀ := by
    change W.field.freeInput (p.project x) ∈ W.field.core.freeDomain ↔ K.field.freeInput x ∘ p.free ∈ W.field.core.freeDomain
    have read : W.field.freeInput (p.project x) = K.field.freeInput x ∘ p.free := by
      funext j
      change p.project x (Fin.natAdd W.n j) = x (Fin.natAdd K.n (p.free j))
      rw [Retention.project,Fin.append_right]
    rw [read]
  have anchor : ∀ᶠ a in atTop, K.field.freeInput (K.anchors.point a) ∈ W₀ := by
    filter_upwards [adm.stage.2.1] with a ha
    apply (freeEq _).mp
    unfold Retention.FreeAdmitted
    rw [ha]
    exact ((W.field.core.real_domain_product _).mp (W.anchors.admissible _)).2
  let test (x : Space (K.n+K.k)) : Prop := p.project x ∈ W.field.core.realDomain ∧ p.matchesAt x ∧
    C.input x = B.input (p.project x)
  have every (V : PacketRegimeWitness K.field.core) : ∀ᶠ a in atTop,
      K.field.freeInput (V.point a) ∈ W₀ → test (V.point a) := by
    filter_upwards [matched V,compare V] with a hm hc hf
    have admitted := (freeEq _).mpr hf
    have m := (hm admitted).self_of_nhds
    exact ⟨m.2.1,m.2.2.2,(hc admitted).self_of_nhds⟩
  have roomProduct : ∃ (N : ℕ) (U : Set (Space K.n)) (O : Set (Space K.k))
      (cut : Stage.cuttable K.slots U O),
      (∀ a, K.anchors.point (a + N) ∈ productSet U O) ∧
      (∀ x ∈ productSet U O, test x) ∧
      (∀ {pw : ℕ} {ρ : ℕ → ℝ}, (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn K.anchors.point ρ pw (frozenSlice p.free K.anchors.point) K.field.core.realDomain →
        RoomIn K.anchors.point ρ pw (frozenSlice p.free K.anchors.point) (productSet U O)) ∧
      (W.history.chain.cutsKeepSlices → K.history.chain.cutsKeepSlices →
        RoomIn K.anchors.point (fun _ => 1) 0 (frozenSlice K.oldFree K.anchors.point)
          (productSet U O)) := by
    by_cases cuts : W.history.chain.cutsKeepSlices ∧ K.history.chain.cutsKeepSlices
    · obtain ⟨N,U,O,cut,points,all,root⟩ :=
        B.admitted_replay_product_root C p s adm compare cuts.1 cuts.2
      refine ⟨N,U,O,cut,points,all,?_,fun _ _ => root⟩
      intro pw ρ unit _
      exact root.of_fixed unit
        (fun _ x hx j => by simpa only [p.oldFree j] using hx (W.oldFree j))
    · obtain ⟨N,U,O,cut,points,all,rooms⟩ := K.matched_product_room test W₀ openW₀ anchor every
      refine ⟨N,U,O,cut,points,all,?_,fun hW hK => (cuts ⟨hW,hK⟩).elim⟩
      intro pw ρ unit room
      apply rooms p.free ρ pw unit _ room
      filter_upwards [anchor] with a ha x hx
      change K.field.freeInput x ∘ p.free ∈ W.field.core.freeDomain
      have eq : K.field.freeInput x ∘ p.free = K.field.freeInput (K.anchors.point a) ∘ p.free := funext hx
      rw [eq]
      exact ha
  obtain ⟨N,U,O,cut,points,all,rooms,root⟩ := roomProduct
  obtain ⟨M,tail⟩ := eventually_atTop.mp (clock.and adm.stage.2.1)
  let t (a : ℕ) := a+max N M
  have ht : StrictMono t := fun _ _ hab => Nat.add_lt_add_right hab _
  have keep (a : ℕ) : K.anchors.point (t a) ∈ productSet U O := by
    have eq : t a - N + N = t a := by have := le_max_left N M; dsimp [t]; omega
    simpa only [eq] using points (t a-N)
  let R := K.readingSegment ht cut keep
  let E := (K.selectedCut ht cut keep).endpoint
  let S : Segment W K E := {
    retention := p
    clock := s
    initial := adm.starts
    earlier := R.earlier
    sameFlag := R.sameFlag
    sameFree := R.sameFree
    changes := R.changes
    expands := R.expands }
  have inputS : S.atStart = id := (K.readingSegment_maps ht cut keep).1
  have indexS : S.index = s ∘ t := by
    change s ∘ K.indexAt E R.earlier = s ∘ t
    rw [(K.readingSegment_maps ht cut keep).2]
  have SInput : S.input = p.project := by
    change p.project ∘ S.atStart = p.project
    rw [inputS,Function.comp_id]
  have hitS : S.Hits := by
    apply S.hits_of_image
    · intro x hx
      obtain ⟨inside,reads,_⟩ := all x hx
      rw [SInput,inputS]
      exact ⟨inside,reads.1,reads.2⟩
    · intro a
      rw [SInput,indexS]
      exact (tail (t a) (by have := le_max_right N M; dsimp [t]; omega)).2
  have fullMap (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) :
      C.input (S.atStart x) = B.input (S.input x) := by
    rw [inputS,SInput]
    exact (all x hx).2.2
  have fullClock : (C.extend S.suffix).index = B.index ∘ S.index := by
    rw [Segment.extend_index,indexS]
    have eq : K.indexAt E S.suffix.earlier = t := (K.readingSegment_maps ht cut keep).2
    rw [eq]
    funext a
    exact (tail (t a) (by have := le_max_right N M; dsimp [t]; omega)).1
  have positions := replay_positions B C S plain ins
  have slots' (j : Fin (X.d+1)) :
      (C.retention.slot j).val = (S.retention.slot (B.outputSlot j hits.slots)).val := slots j
  have fullHits := hits_prepend_retested B C S hits hitS fullMap fullClock positions.1 positions.2 slots'
  refine ⟨t,ht,U,O,cut,keep,S,rfl,rfl,hitS,inputS,indexS,rfl,fullHits,fullClock,?_,?_,?_⟩
  · intro x hx
    rw [Segment.extend_input]
    exact fullMap x hx
  · intro pw ρ unit room
    exact (rooms unit room).reindex ht.tendsto_atTop
  · intro hW hK
    exact (root hW hK).reindex ht.tendsto_atTop

end Segment

#print axioms Retention.Trace.nameAt
#print axioms Segment.replay_admitted_start
#print axioms Segment.admitted_replay_hits_with_cut_and_clock

end Hilbert16.CleanRoom
