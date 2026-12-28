import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CopiedStartRoom
import Hilbert16.CleanRoom.Tools.MatchedProductRoom
import Hilbert16.CleanRoom.Tools.QuietPreludeCompose
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.StartedReplayCut
/-! # The final cut of a replayed member

A member which replays a block on a realization of its start reads the block
through the comparison of the two ends. On every admitted free regime of the
end of the member the two input maps agree, so a final selection and product cut
of the end of the member, taken where this comparison and any further relation
along the admitted free regimes hold, makes the member an exact hit of the
physical chart: the member followed by the cut reads the block followed by the
comparison. The cut adds quiet changes only, after the replayed changes.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Segment

variable {X I Y J K E : Endpoint source}

/-- The two input maps of a block and of a member agree on the final room
through the comparison of the two ends: the member followed by the comparison
is an exact hit, for a block on any start. -/
theorem hits_prepend_compared
    (B : Segment X I Y) (V : Segment X J K) (S : Segment Y K E)
    (hb : B.Hits) (hs : S.Hits)
    (map : ∀ x ∈ E.field.core.realDomain,
      V.input (S.atStart x) = B.input (S.input x))
    (clock : (V.extend S.suffix).index = B.index ∘ S.index)
    (nodes : ∀ i, (V.extend S.suffix).oldNode i = S.oldNode (B.oldNode i))
    (free : ∀ i, (V.extend S.suffix).oldFree i = S.oldFree (B.oldFree i))
    (slots : ∀ i, (V.retention.slot i).val = (S.retention.slot (B.outputSlot i hb.slots)).val) :
    (V.extend S.suffix).Hits := by
  let C := V.extend S.suffix
  have cmp (x : Space (E.n + E.k)) (hx : x ∈ E.field.core.realDomain) :
      C.input x = B.input (S.input x) := by
    rw [Segment.extend_input]
    exact map x hx
  refine ⟨hb.slots.trans hs.slots, C.input_analytic, ?_, ?_, ?_, ?_, C.index_strict, ?_⟩
  · intro x hx
    rw [cmp x hx]
    exact hb.inside (hs.inside hx)
  · intro x hx i
    rw [cmp x hx, nodes, hs.current x hx, hb.current _ (hs.inside hx)]
  · intro x hx i
    rw [cmp x hx, free, hb.explicit _ (hs.inside hx), hs.explicit x hx]
  · intro i x hx
    rw [cmp x hx]
    have slot : C.outputSlot i (hb.slots.trans hs.slots) =
      S.outputSlot (B.outputSlot i hb.slots) hs.slots := Fin.ext (slots i)
    rw [slot, hs.values _ x hx, hb.values _ _ (hs.inside hx)]
  · intro a
    rw [cmp _ (E.anchors.admissible a), hs.exact_hit, hb.exact_hit, clock]
    rfl

variable {W : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Read a block on a member at every point of a selected room, for a
comparison of the two ends which starts, keeps the stage of its clock and
compares along the admitted free regimes, and through which the old names of
the member are those of the block. A further relation which holds along the
admitted free regimes holds on the whole selected room. -/
theorem replay_hits_with_cut_compared (B : Segment X I W) (hits : B.Hits)
    (C : Segment X J K) (p : Retention W K) (s : ℕ → ℕ) (adm : p.CutReplays s)
    (nodes : ∀ i, (C.retention.node i).val = (p.node (B.oldNode i)).val)
    (frees : ∀ i, (C.retention.free i).val = (p.free (B.oldFree i)).val)
    (slots : ∀ j : Fin (X.d+1), (C.retention.slot j).val = (p.slot (B.outputSlot j hits.slots)).val)
    (clock : ∀ᶠ a in atTop, C.index a = B.index (s a))
    (compare : p.AlongFree (fun x => C.input x = B.input (p.project x)))
    (extra : Space (K.n+K.k) → Prop) (extraFree : p.AlongFree extra) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (O : Set (Space K.n)) (F : Set (Space K.k))
      (cut : Stage.cuttable K.slots O F) (keep : ∀ a, K.anchors.point (t a) ∈ productSet O F),
      let E := (K.selectedCut ht cut keep).endpoint
      ∃ (S : Segment W K E), S.retention = p ∧ S.clock = s ∧ S.Hits ∧ S.atStart = id ∧
      S.index = s ∘ t ∧ S.changes = [.select,.narrow O F] ∧ (C.extend S.suffix).Hits ∧
      (C.extend S.suffix).index = B.index ∘ S.index ∧
      (∀ x ∈ E.field.core.realDomain, (C.extend S.suffix).input x = B.input (S.input x)) ∧
      (∀ x ∈ E.field.core.realDomain, extra (S.atStart x)) ∧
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
    C.input x = B.input (p.project x) ∧ extra x
  have every (V : PacketRegimeWitness K.field.core) : ∀ᶠ a in atTop,
      K.field.freeInput (V.point a) ∈ W₀ → test (V.point a) := by
    filter_upwards [matched V,compare V,extraFree V] with a hm hc he hf
    have admitted := (freeEq _).mpr hf
    have m := (hm admitted).self_of_nhds
    exact ⟨m.2.1,m.2.2.2,(hc admitted).self_of_nhds,(he admitted).self_of_nhds⟩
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
    exact (all x hx).2.2.1
  have fullClock : (C.extend S.suffix).index = B.index ∘ S.index := by
    rw [Segment.extend_index,indexS]
    have eq : K.indexAt E S.suffix.earlier = t := (K.readingSegment_maps ht cut keep).2
    rw [eq]
    funext a
    exact (tail (t a) (by have := le_max_right N M; dsimp [t]; omega)).1
  have posN (i : Fin X.m) : (C.extend S.suffix).oldNode i = S.oldNode (B.oldNode i) := Fin.ext (nodes i)
  have posF (i : Fin X.k) : (C.extend S.suffix).oldFree i = S.oldFree (B.oldFree i) := Fin.ext (frees i)
  have fullHits := hits_prepend_compared B C S hits hitS fullMap fullClock posN posF slots
  refine ⟨t,ht,U,O,cut,keep,S,rfl,rfl,hitS,inputS,indexS,rfl,fullHits,fullClock,?_,?_,?_⟩
  · intro x hx
    rw [Segment.extend_input]
    exact fullMap x hx
  · intro x hx
    rw [inputS]
    exact (all x hx).2.2.2
  · intro pw ρ unit room
    have admits : ∀ᶠ a in atTop, ∀ x ∈ frozenSlice p.free K.anchors.point a, K.field.freeInput x ∈ W₀ := by
      filter_upwards [anchor] with a ha x hx
      change K.field.freeInput x ∘ p.free ∈ W.field.core.freeDomain
      have eq : K.field.freeInput x ∘ p.free = K.field.freeInput (K.anchors.point a) ∘ p.free := funext hx
      rw [eq]
      exact ha
    exact (rooms p.free ρ pw unit admits room).reindex ht.tendsto_atTop

end Segment

/-- A member which keeps the active part keeps it after quiet changes at its
end: the stage after the replayed changes is unchanged and the quiet changes
join the counted prelude. -/
theorem KeepsActive.extend_quiet {X I V J K E : Endpoint source} {B : Segment X I V}
    {p : Retention I J} {s : ℕ → ℕ} {w : StageWidth J} {C : Segment X J K}
    (h : KeepsActive B [] p s w C) (length : C.changes.length = B.changes.length)
    (S : Segment K K E) (quiet : S.QuietPrelude 0 S.changes.length) :
    KeepsActive B [] p s w (C.extend S) := by
  obtain ⟨clock,node,free,ord,slot,reach⟩ := h
  refine ⟨clock,node,free,ord,slot,?_⟩
  apply Reached.elim reach
  rintro K₀ ⟨first,last,g,sub,start,gn,gf,names,stage,_⟩
  apply K₀.reached
  refine ⟨first,last.trans S.earlier,g,sub,start,gn,gf,names,?_,(C.extend S).changes.length,?_,?_,Or.inl ?_⟩
  · rw [Segment.extend_stage C S (le_of_eq length.symm)]
    exact stage
  · rw [← length]
    exact Segment.quiet_continuation C S quiet
  · rw [List.drop_length]
    exact .nil
  · rw [List.drop_length]
    rfl

/-- A continuation of quiet changes only is its own counted prelude. -/
theorem Segment.quietPrelude_of_quiet {K E : Endpoint source} (S : Segment K K E)
    (quiet : ∀ c ∈ S.changes, c.shape = none ∧ c ≠ .adjust) :
    S.QuietPrelude 0 S.changes.length := by
  refine ⟨Nat.zero_le _, le_rfl, ?_⟩
  intro c hc
  rw [List.drop_zero, Nat.sub_zero, List.take_length] at hc
  exact quiet c hc

#print axioms Segment.hits_prepend_compared
#print axioms Segment.replay_hits_with_cut_compared
#print axioms KeepsActive.extend_quiet

end Hilbert16.CleanRoom
