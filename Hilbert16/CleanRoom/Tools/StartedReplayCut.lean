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
import Hilbert16.CleanRoom.ReadingSelection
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
import Hilbert16.CleanRoom.Tools.AdmittedRegularStart
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.MatchedProductRoom
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionReplayFields
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The cut of a replaying chart from the comparison it needs

The common tail and product cut on which a replayed block hits the
original block exactly need of the comparison only that it starts, keeps
the stage of its clock, and compares near the anchors along every regime
whose retained free inputs lie in the old free room. A comparison which
replays has these three properties.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,636–673,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The part of a replaying comparison which a cut of the new chart
reads: its start, the stage of its clock and its comparison along the
admitted free regimes. -/
structure Retention.CutReplays {W K : Endpoint source} (p : Retention W K) (s : ℕ → ℕ) : Prop where
  stage : p.SameStage s
  start : p.Starts s
  room : p.MatchesAlongFree

/-- A replaying comparison gives the part which the cut reads. -/
theorem Retention.Replays.cutReplays {W K : Endpoint source} {p : Retention W K} {s : ℕ → ℕ}
    (h : p.Replays s) : p.CutReplays s :=
  ⟨h.stage,h.starts,h.room⟩

namespace Segment

variable {X W J K : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Read the original block on the replay at every point of its
selected room, for a comparison which starts, keeps the stage of its clock
and compares along the admitted free regimes; the old names are read
through their recorded positions. -/
theorem replay_hits_with_cut_of_cutReplays (B : Segment X X W) (plain : B.Plain) (hits : B.Hits)
    (C : Segment X J K) (p : Retention W K) (s : ℕ → ℕ) (adm : p.CutReplays s)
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
          E.field.core.realDomain) := by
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
  obtain ⟨N,U,O,cut,points,all,rooms⟩ := K.matched_product_room test W₀ openW₀ anchor every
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
    initial := adm.start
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
  refine ⟨t,ht,U,O,cut,keep,S,rfl,rfl,hitS,inputS,indexS,rfl,fullHits,fullClock,?_,?_⟩
  · intro x hx
    rw [Segment.extend_input]
    exact fullMap x hx
  · intro pw ρ unit room
    have admits : ∀ᶠ a in atTop, ∀ x ∈ frozenSlice p.free K.anchors.point a, K.field.freeInput x ∈ W₀ := by
      filter_upwards [anchor] with a ha x hx
      change K.field.freeInput x ∘ p.free ∈ W.field.core.freeDomain
      have eq : K.field.freeInput x ∘ p.free = K.field.freeInput (K.anchors.point a) ∘ p.free := funext hx
      rw [eq]
      exact ha
    exact (rooms p.free ρ pw unit admits room).reindex ht.tendsto_atTop

end Segment

#print axioms Retention.Replays.cutReplays
#print axioms Segment.replay_hits_with_cut_of_cutReplays

end Hilbert16.CleanRoom
