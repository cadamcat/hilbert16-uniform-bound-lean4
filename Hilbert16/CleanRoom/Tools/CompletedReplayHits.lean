import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.CompletedPrefixReplay
import Hilbert16.CleanRoom.Tools.MatchedProductRoom
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionReplayFields
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
/-! # Exact hits on the common replayed room

The completed old calculation and its chronological replay agree
on the image of the retained free room. Choose a further common
tail and product cut so all old field and scale values are read
exactly. The cut preserves power rooms on the slices fixing the old
free inputs. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:636–649,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X V J K : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Read the original block on the actual replay at every point of
its selected room, keeping the complete retest and the exact clock. -/
theorem completed_replay_hits_with_cut_and_clock (B : Segment X X V) (plain : B.Plain) (hits : B.Hits)
    (C : Segment X J K) (p : Retention V K) (s : ℕ → ℕ)
    (chron : p.chronological s)
    (primitive : ∃ (g : Retention V.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (ins : p.sameInsertion C.retention)
    (count : X.d = J.d)
    (clock : ∀ᶠ a in atTop, C.index a = B.index (s a))
    (compare : p.AlongFree (fun x => C.input x = B.input (p.project x))) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (O : Set (Space K.n)) (F : Set (Space K.k))
      (cut : Stage.cuttable K.slots O F) (keep : ∀ a, K.anchors.point (t a) ∈ productSet O F),
      let E := (K.selectedCut ht cut keep).endpoint
      ∃ (S : Segment V K E), S.retention = p ∧ S.clock = s ∧ S.Hits ∧ S.atStart = id ∧
      S.index = s ∘ t ∧ S.changes = [.select,.narrow O F] ∧ (C.extend S.suffix).Hits ∧
      (C.extend S.suffix).index = B.index ∘ S.index ∧
      (∀ x ∈ E.field.core.realDomain, (C.extend S.suffix).input x = B.input (S.input x)) ∧
      (∀ {pw : ℕ} {ρ : ℕ → ℝ}, (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn K.anchors.point ρ pw (frozenSlice p.free K.anchors.point) K.field.core.realDomain →
        RoomIn E.anchors.point (ρ ∘ t) pw (frozenSlice S.retention.free E.anchors.point)
          E.field.core.realDomain) := by
  obtain ⟨g,u,prim,primitiveIns⟩ := primitive
  have matched := chron.matchesAlongFree_of_adjacent prim primitiveIns (Retention.adjacentComparison (source := source))
  let W₀ : Set (Space K.k) := (fun z : Space K.k => z ∘ p.free) ⁻¹' V.field.core.freeDomain
  have openW₀ : IsOpen W₀ := V.field.core.freeDomain_open.preimage (continuous_pi fun j => continuous_apply (p.free j))
  have freeEq (x : Space (K.n+K.k)) : p.FreeAdmitted x ↔ K.field.freeInput x ∈ W₀ := by
    change V.field.freeInput (p.project x) ∈ V.field.core.freeDomain ↔ K.field.freeInput x ∘ p.free ∈ V.field.core.freeDomain
    have read : V.field.freeInput (p.project x) = K.field.freeInput x ∘ p.free := by
      funext j
      change p.project x (Fin.natAdd V.n j) = x (Fin.natAdd K.n (p.free j))
      rw [Retention.project,Fin.append_right]
    rw [read]
  have anchor : ∀ᶠ a in atTop, K.field.freeInput (K.anchors.point a) ∈ W₀ := by
    filter_upwards [chron.1.2.1] with a ha
    apply (freeEq _).mp
    unfold Retention.FreeAdmitted
    rw [ha]
    exact ((V.field.core.real_domain_product _).mp (V.anchors.admissible _)).2
  let test (x : Space (K.n+K.k)) : Prop := p.project x ∈ V.field.core.realDomain ∧ p.matchesAt x ∧
    C.input x = B.input (p.project x)
  have every (W : PacketRegimeWitness K.field.core) : ∀ᶠ a in atTop,
      K.field.freeInput (W.point a) ∈ W₀ → test (W.point a) := by
    filter_upwards [matched W,compare W] with a hm hc hf
    have admitted := (freeEq _).mpr hf
    have m := (hm admitted).self_of_nhds
    exact ⟨m.2.1,m.2.2.2,(hc admitted).self_of_nhds⟩
  obtain ⟨N,U,W,cut,points,all,rooms⟩ := K.matched_product_room test W₀ openW₀ anchor every
  obtain ⟨M,tail⟩ := eventually_atTop.mp (clock.and chron.1.2.1)
  let t (a : ℕ) := a+max N M
  have ht : StrictMono t := fun _ _ hab => Nat.add_lt_add_right hab _
  have keep (a : ℕ) : K.anchors.point (t a) ∈ productSet U W := by
    have eq : t a - N + N = t a := by have := le_max_left N M; dsimp [t]; omega
    simpa only [eq] using points (t a-N)
  let R := K.readingSegment ht cut keep
  let E := (K.selectedCut ht cut keep).endpoint
  let S : Segment V K E := {
    retention := p
    clock := s
    initial := Or.inr ⟨chron.general,chron.1.formulas,chron.1.leading,
      Retention.firstCompared_of_primitive ⟨g,u,prim,primitiveIns⟩⟩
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
  have slots (j : Fin (X.d+1)) :
      (C.retention.slot j).val = (S.retention.slot (B.outputSlot j hits.slots)).val := by
    change (C.retention.slot j).val = (p.slot (B.outputSlot j hits.slots)).val
    rw [C.retention.slot_eq_cast count,p.slot_eq_cast chron.count]
    simp only [Fin.val_cast,Segment.outputSlot,Fin.val_castLE,plain.1]
    rfl
  have fullHits := hits_prepend_retested B C S hits hitS fullMap fullClock positions.1 positions.2 slots
  refine ⟨t,ht,U,W,cut,keep,S,rfl,rfl,hitS,inputS,indexS,rfl,fullHits,fullClock,?_,?_⟩
  · intro x hx
    rw [Segment.extend_input]
    exact fullMap x hx
  · intro pw ρ unit room
    have admits : ∀ᶠ a in atTop, ∀ x ∈ frozenSlice p.free K.anchors.point a, K.field.freeInput x ∈ W₀ := by
      filter_upwards [anchor] with a ha x hx
      change K.field.freeInput x ∘ p.free ∈ V.field.core.freeDomain
      have eq : K.field.freeInput x ∘ p.free = K.field.freeInput (K.anchors.point a) ∘ p.free := funext hx
      rw [eq]
      exact ha
    exact (rooms p.free ρ pw unit admits room).reindex ht.tendsto_atTop

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Read the original block on the actual replay at every point of
its selected room, keeping the complete retest and the exact clock. -/
theorem completed_replay_hits_with_cut (B : Segment X X V) (plain : B.Plain) (hits : B.Hits)
    (C : Segment X J K) (p : Retention V K) (s : ℕ → ℕ)
    (chron : p.chronological s)
    (primitive : ∃ (g : Retention V.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (ins : p.sameInsertion C.retention)
    (count : X.d = J.d)
    (clock : ∀ᶠ a in atTop, C.index a = B.index (s a))
    (compare : p.AlongFree (fun x => C.input x = B.input (p.project x))) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (O : Set (Space K.n)) (F : Set (Space K.k))
      (cut : Stage.cuttable K.slots O F) (keep : ∀ a, K.anchors.point (t a) ∈ productSet O F),
      let E := (K.selectedCut ht cut keep).endpoint
      ∃ (S : Segment V K E), S.retention = p ∧ S.clock = s ∧ S.Hits ∧ S.atStart = id ∧
      S.index = s ∘ t ∧ S.changes = [.select,.narrow O F] ∧ (C.extend S.suffix).Hits ∧
      (∀ x ∈ E.field.core.realDomain, (C.extend S.suffix).input x = B.input (S.input x)) ∧
      (∀ {pw : ℕ} {ρ : ℕ → ℝ}, (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn K.anchors.point ρ pw (frozenSlice p.free K.anchors.point) K.field.core.realDomain →
        RoomIn E.anchors.point (ρ ∘ t) pw (frozenSlice S.retention.free E.anchors.point)
          E.field.core.realDomain) := by
  obtain ⟨t,ht,O,F,cut,keep,S,same,time,hit,atStart,index,steps,full,_,map,room⟩ :=
    B.completed_replay_hits_with_cut_and_clock plain hits C p s chron primitive ins count clock compare
  exact ⟨t,ht,O,F,cut,keep,S,same,time,hit,atStart,index,steps,full,map,room⟩

/-- The selected common room and its exact original hits. -/
theorem completed_replay_hits (B : Segment X X V) (plain : B.Plain) (hits : B.Hits)
    (C : Segment X J K) (p : Retention V K) (s : ℕ → ℕ)
    (chron : p.chronological s)
    (primitive : ∃ (g : Retention V.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (ins : p.sameInsertion C.retention)
    (count : X.d = J.d)
    (clock : ∀ᶠ a in atTop, C.index a = B.index (s a))
    (compare : p.AlongFree (fun x => C.input x = B.input (p.project x))) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (O : Set (Space K.n)) (F : Set (Space K.k))
      (cut : Stage.cuttable K.slots O F) (keep : ∀ a, K.anchors.point (t a) ∈ productSet O F),
      let E := (K.selectedCut ht cut keep).endpoint
      ∃ (S : Segment V K E), S.retention = p ∧ S.clock = s ∧ S.Hits ∧ S.atStart = id ∧
      S.index = s ∘ t ∧ (C.extend S.suffix).Hits ∧
      (∀ x ∈ E.field.core.realDomain, (C.extend S.suffix).input x = B.input (S.input x)) ∧
      (∀ {pw : ℕ} {ρ : ℕ → ℝ}, (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn K.anchors.point ρ pw (frozenSlice p.free K.anchors.point) K.field.core.realDomain →
        RoomIn E.anchors.point (ρ ∘ t) pw (frozenSlice S.retention.free E.anchors.point)
          E.field.core.realDomain) := by
  obtain ⟨t,ht,O,F,cut,keep,S,same,time,hit,atStart,index,_,full,map,room⟩ :=
    B.completed_replay_hits_with_cut plain hits C p s chron primitive ins count clock compare
  exact ⟨t,ht,O,F,cut,keep,S,same,time,hit,atStart,index,full,map,room⟩

#print axioms completed_replay_hits_with_cut

#print axioms completed_replay_hits

end Hilbert16.CleanRoom.Segment
