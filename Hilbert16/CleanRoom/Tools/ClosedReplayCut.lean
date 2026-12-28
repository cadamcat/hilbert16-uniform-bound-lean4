import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.RealRestriction
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.RegionCalculus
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
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedReplayHits
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionReplayFields
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # Exact hits of a block replayed along a closed stage

A completed block followed by a closed stage of its end is replayed on the
ancestor of the stage. On a selected product cut of the final chart the
replayed block reads the original block through the stage, at every point and
on the exact clock, and power rooms with the old free inputs fixed are kept.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,636–649,710–729`. -/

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
/-- The selected room of `matched_product_room`, with its free room: every free
point of the chart which the retained admission allows and which is near a
selected anchor lies in it. -/
theorem product_room_with_free (E : Endpoint source) (test : Space (E.n+E.k) → Prop)
    (W₀ : Set (Space E.k)) (openW₀ : IsOpen W₀)
    (anchors : ∀ᶠ a in atTop, E.field.freeInput (E.anchors.point a) ∈ W₀)
    (holds : ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop,
      E.field.freeInput (W.point a) ∈ W₀ → test (W.point a)) :
    ∃ (N : ℕ) (U : Set (Space E.n)) (V : Set (Space E.k))
      (cut : Stage.cuttable E.slots U V),
      (∀ a, E.anchors.point (a+N) ∈ productSet U V) ∧
      (∀ x ∈ productSet U V, test x) ∧
      (∀ {k' : ℕ} (f : Fin k' → Fin E.k) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        (∀ᶠ a in atTop, ∀ x ∈ frozenSlice f E.anchors.point a, E.field.freeInput x ∈ W₀) →
        RoomIn E.anchors.point ρ pw (frozenSlice f E.anchors.point) E.field.core.realDomain →
        RoomIn E.anchors.point ρ pw (frozenSlice f E.anchors.point) (productSet U V)) ∧
      ∀ (a : ℕ) (v : Space E.k), v ∈ E.field.core.freeDomain → v ∈ W₀ →
        dist v (E.field.freeInput (E.anchors.point (a+N))) < 1 → v ∈ V := by
  obtain ⟨r,hr,box⟩ := ordinary_free_box E.anchors
    (fun x => E.field.freeInput x ∈ W₀ → test x) holds 1
  let U := E.field.core.ordinaryDomain ∩ ball E.b r
  have openU : IsOpen U := E.field.core.ordinaryDomain_open.inter isOpen_ball
  have base : E.b ∈ U := ⟨E.field.core.ordinary_contains,mem_ball_self hr⟩
  have ord := E.anchors.ordinary_converges.eventually (openU.mem_nhds base)
  obtain ⟨N,tail⟩ := eventually_atTop.mp (box.and (ord.and anchors))
  let V := (E.field.core.freeDomain ∩ W₀) ∩ ⋃ a : ℕ, ball (E.field.freeInput (E.anchors.point (a+N))) 1
  have openV : IsOpen V := (E.field.core.freeDomain_open.inter openW₀).inter (isOpen_iUnion fun _ => isOpen_ball)
  have inside : Inside E.field.core U V := ⟨openU,base,openV,fun x hx =>
    (E.field.core.real_domain_product _).mpr ⟨hx.1.1,hx.2.1.1⟩⟩
  have points (a : ℕ) : E.anchors.point (a+N) ∈ productSet U V := by
    refine ⟨(tail _ (Nat.le_add_left _ _)).2.1,
      ⟨((E.field.core.real_domain_product _).mp (E.anchors.admissible _)).2,
        (tail _ (Nat.le_add_left _ _)).2.2⟩,?_⟩
    exact mem_iUnion.mpr ⟨a,mem_ball_self one_pos⟩
  let strict : StrictMono (fun a : ℕ => a+N) := fun _ _ hab => Nat.add_lt_add_right hab _
  let selected := E.selectAnchors (fun a => a+N) strict
  have cut : Stage.cuttable E.slots U V := selected.history.restrictions U V inside points
  refine ⟨N,U,V,cut,points,?_,?_,fun a v hv hw hd => ⟨⟨hv,hw⟩,mem_iUnion.mpr ⟨a,mem_ball.mpr hd⟩⟩⟩
  · intro x hx
    obtain ⟨a,near⟩ := mem_iUnion.mp hx.2.2
    apply (tail _ (Nat.le_add_left _ _)).1 x (inside.2.2.2 hx)
    · intro j
      exact (dist_le_pi_dist (E.field.ordinaryInput x) E.b j).trans_lt (mem_ball.mp hx.1.2)
    · intro j
      have d := (dist_le_pi_dist (E.field.freeInput x) (E.field.freeInput (E.anchors.point (a+N))) j).trans_lt (mem_ball.mp near)
      rw [Real.dist_eq] at d
      exact d.le
    · exact hx.2.1.2
  · intro k' f ρ pw unit admitted room
    obtain ⟨c,hc,old⟩ := room
    let c' := min c (min 1 (r/2))
    have hc' : 0 < c' := lt_min hc (lt_min one_pos (by linarith))
    refine ⟨c',hc',?_⟩
    filter_upwards [unit,admitted,old,eventually_ge_atTop N,
      E.anchors.ordinary_converges.eventually (ball_mem_nhds _ (show 0 < r/2 by linarith))] with a un free room ha ord
    intro x hx
    have bound : ρ a ^ pw ≤ 1 := pow_le_one₀ un.1 un.2
    have hnonneg : 0 ≤ ρ a ^ pw := pow_nonneg un.1 _
    have small : dist x (E.anchors.point a) < c' * ρ a ^ pw := hx.1
    have oldInside := room ⟨small.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hnonneg),hx.2⟩
    obtain ⟨op,fr⟩ := (E.field.core.real_domain_product _).mp oldInside
    have ordClose : dist (E.field.ordinaryInput x) (E.field.ordinaryInput (E.anchors.point a)) ≤ dist x (E.anchors.point a) := by
      rw [dist_eq_norm,dist_eq_norm]
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro j
      exact norm_le_pi_norm (x - E.anchors.point a) (Fin.castAdd E.k j)
    have freeClose : dist (E.field.freeInput x) (E.field.freeInput (E.anchors.point a)) ≤ dist x (E.anchors.point a) := by
      rw [dist_eq_norm,dist_eq_norm]
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro j
      exact norm_le_pi_norm (x - E.anchors.point a) (Fin.natAdd E.n j)
    have shrunk : dist x (E.anchors.point a) < c' := small.trans_le (mul_le_of_le_one_right hc'.le bound)
    have ordBound : dist x (E.anchors.point a) < r/2 := shrunk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have freeBound : dist x (E.anchors.point a) < 1 := shrunk.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have idx : a-N+N = a := Nat.sub_add_cancel ha
    refine ⟨⟨op,mem_ball.mpr ((dist_triangle (E.field.ordinaryInput x) (E.field.ordinaryInput (E.anchors.point a)) E.b).trans_lt ?_)⟩,⟨fr,free x hx.2⟩,?_⟩
    · have hord := mem_ball.mp ord
      have h := ordClose.trans_lt ordBound
      change dist (E.field.ordinaryInput (E.anchors.point a)) E.b < r / 2 at hord
      linarith
    · apply mem_iUnion.mpr
      refine ⟨a-N,?_⟩
      rw [idx]
      exact mem_ball.mpr (freeClose.trans_lt freeBound)


set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Read the original block on its replay along a closed stage at every point
of a selected room, keeping the stage and the exact clock. -/
theorem closed_replay_hits_with_cut_and_clock (B : Segment X X V) (plain : B.Plain) (hits : B.Hits)
    (C : Segment X J K) (p : Retention V K) (s : ℕ → ℕ)
    (here : p.FrontStage s) (starts : p.Starts s) (stageCount : V.d = K.d)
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
          E.field.core.realDomain) ∧
      (∀ (a : ℕ) (v : Space K.k), v ∈ K.field.core.freeDomain → v ∘ p.free ∈ V.field.core.freeDomain →
        dist v (K.field.freeInput (K.anchors.point (t a))) < 1 → v ∈ E.field.core.freeDomain) := by
  have matched : p.MatchesAlongFree := here.2.2.1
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
    filter_upwards [here.1.2.1] with a ha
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
  obtain ⟨N,U,W,cut,points,all,rooms,freeW⟩ := product_room_with_free K test W₀ openW₀ anchor every
  obtain ⟨M,tail⟩ := eventually_atTop.mp (clock.and here.1.2.1)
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
    initial := starts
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
    rw [C.retention.slot_eq_cast count,p.slot_eq_cast stageCount]
    simp only [Fin.val_cast,Segment.outputSlot,Fin.val_castLE,plain.1]
    rfl
  have fullHits := hits_prepend_retested B C S hits hitS fullMap fullClock positions.1 positions.2 slots
  refine ⟨t,ht,U,W,cut,keep,S,rfl,rfl,hitS,inputS,indexS,rfl,fullHits,fullClock,?_,?_,?_⟩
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
  · intro a v hv hw hd
    have eq : t a - N + N = t a := by have := le_max_left N M; dsimp [t]; omega
    have hd' : dist v (K.field.freeInput (K.anchors.point (t a - N + N))) < 1 := by rw [eq]; exact hd
    exact freeW (t a - N) v hv hw hd'


#print axioms product_room_with_free
#print axioms closed_replay_hits_with_cut_and_clock

end Hilbert16.CleanRoom.Segment
