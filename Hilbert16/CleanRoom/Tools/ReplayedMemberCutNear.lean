import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.RealRestriction
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.ReplayedMemberCut
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.StartedReplayCut
/-! # The final cut of a replayed member near its anchors

The selected product room of the final cut contains, near the anchors, every
point of the room of the member whose retained free inputs are admitted: the
ordinary room of the cut is a fixed ball about the base, to which the anchors
converge, and its free room is the admitted free room near the free inputs of
the anchors. So the final cut keeps every room of the member near its anchors
in which the retained free inputs are admitted, also in slices which fix only
some of the free inputs.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,495–506,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected room gives the comparison throughout its product, and
near the anchors it contains every point of the room whose free inputs
satisfy the retained free admissibility. -/
theorem matched_product_room_near (E : Endpoint source) (test : Space (E.n+E.k) → Prop)
    (W₀ : Set (Space E.k)) (openW₀ : IsOpen W₀)
    (anchors : ∀ᶠ a in atTop, E.field.freeInput (E.anchors.point a) ∈ W₀)
    (holds : ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop,
      E.field.freeInput (W.point a) ∈ W₀ → test (W.point a)) :
    ∃ (N : ℕ) (U : Set (Space E.n)) (V : Set (Space E.k))
      (cut : Stage.cuttable E.slots U V),
      (∀ a, E.anchors.point (a+N) ∈ productSet U V) ∧
      (∀ x ∈ productSet U V, test x) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in atTop, ∀ x ∈ E.field.core.realDomain,
        dist x (E.anchors.point a) < ε → E.field.freeInput x ∈ W₀ → x ∈ productSet U V := by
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
  refine ⟨N,U,V,cut,points,?_,?_⟩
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
  · refine ⟨min 1 (r/2), lt_min one_pos (by linarith), ?_⟩
    filter_upwards [eventually_ge_atTop N,
      E.anchors.ordinary_converges.eventually (ball_mem_nhds _ (show 0 < r/2 by linarith))] with a ha ord
    intro x hx dx free
    obtain ⟨op,fr⟩ := (E.field.core.real_domain_product _).mp hx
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
    have ordBound : dist x (E.anchors.point a) < r/2 := dx.trans_le (min_le_right _ _)
    have freeBound : dist x (E.anchors.point a) < 1 := dx.trans_le (min_le_left _ _)
    have idx : a-N+N = a := Nat.sub_add_cancel ha
    refine ⟨⟨op,mem_ball.mpr ((dist_triangle (E.field.ordinaryInput x) (E.field.ordinaryInput (E.anchors.point a)) E.b).trans_lt ?_)⟩,⟨fr,free⟩,?_⟩
    · have hord := mem_ball.mp ord
      have h := ordClose.trans_lt ordBound
      change dist (E.field.ordinaryInput (E.anchors.point a)) E.b < r / 2 at hord
      linarith
    · apply mem_iUnion.mpr
      refine ⟨a-N,?_⟩
      rw [idx]
      exact mem_ball.mpr (freeClose.trans_lt freeBound)

end Endpoint

namespace Segment

variable {X I Y J K E : Endpoint source} {W : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Read a block on a member at every point of a selected room, for a
comparison of the two ends which starts, keeps the stage of its clock and
compares along the admitted free regimes, and through which the old names of
the member are those of the block. A further relation which holds along the
admitted free regimes holds on the whole selected room, and near its anchors
the selected room contains every point of the room of the member whose
retained free inputs are admitted. -/
theorem replay_hits_with_cut_compared_near (B : Segment X I W) (hits : B.Hits)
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
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in atTop, ∀ x ∈ K.field.core.realDomain,
        dist x (K.anchors.point (t a)) < ε → p.FreeAdmitted x → x ∈ E.field.core.realDomain := by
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
  obtain ⟨N,U,O,cut,points,all,ε,hε,nearRoom⟩ := K.matched_product_room_near test W₀ openW₀ anchor every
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
  · refine ⟨ε,hε,?_⟩
    filter_upwards [ht.tendsto_atTop.eventually nearRoom] with a ha x hx dx free
    exact ha x hx dx ((freeEq x).mp free)

end Segment

#print axioms Endpoint.matched_product_room_near
#print axioms Segment.replay_hits_with_cut_compared_near

end Hilbert16.CleanRoom
