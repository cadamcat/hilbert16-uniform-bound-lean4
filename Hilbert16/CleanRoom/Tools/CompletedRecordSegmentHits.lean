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
import Hilbert16.CleanRoom.ReadingCut
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.CompletedFreeInsertionSegment
import Hilbert16.CleanRoom.Tools.CompletedReplayHits
import Hilbert16.CleanRoom.Tools.LiteralSlots
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestedAdmittedProduct
/-! # Exact hits for a completed retest with retained records

The composed retention reads the previous start through its matching
ancestor. On a common product cut all retained evaluations agree,
and the exact hit indices follow the composed clock.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:636–649,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E J K D : Endpoint source}

private theorem retained_values {a a' c c' : ℕ}
    (dom : a = a') (cod : c = c') {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c'}
    (same : HEq f g) (i : Fin a) : (f i).val = (g (Fin.cast dom i)).val := by
  subst a' c'
  rw [eq_of_heq same]
  rfl

/-- Reading a further retest commutes with the old segment's
composition of node and free embeddings. -/
theorem composed_retest_positions
    (B : Segment X I E) (C : Segment X J K) (S : Segment E K D) (q : Retention I J)
    (start : C.retention = B.retention.compose q) (ins : S.retention.sameInsertion q) :
    (∀ i, (C.extend S.suffix).oldNode i = S.oldNode (B.oldNode i)) ∧
    ∀ j, (C.extend S.suffix).oldFree j = S.oldFree (B.oldFree j) := by
  constructor
  · intro i
    apply Fin.ext
    change (C.retention.node i).val = (S.retention.node (Fin.cast B.sameFlag (B.retention.node i))).val
    rw [start]
    exact retained_values B.sameFlag C.sameFlag ins.1 (B.retention.node i)
  · intro j
    apply Fin.ext
    change (C.retention.free j).val = (S.retention.free (Fin.cast B.sameFree (B.retention.free j))).val
    rw [start]
    exact retained_values B.sameFree C.sameFree ins.2.1 (B.retention.free j)

set_option backward.isDefEq.respectTransparency false in
/-- The selected common room follows a prescribed cofinal reference.
It keeps the old records and the exact composed physical input. -/
theorem record_retest_hits_with_selected_room
    (B : Segment X I E) (hb : B.Hits) (C : Segment X J K)
    (p : Retention E K) (q : Retention I J) (s : ℕ → ℕ)
    (start : C.retention = B.retention.compose q) (ins : p.sameInsertion q)
    (names : I.d = J.d) (chron : p.chronological s)
    (primitive : ∃ (g : Retention E.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (clock : ∀ᶠ i in atTop, C.index i = B.index (s i))
    (v : ℕ → ℕ) (hv : StrictMono v)
    (compare : p.AlongFree (fun x => q.project (C.atStart x) = B.atStart (p.project x))) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (U : Set (Space K.n)) (V : Set (Space K.k))
      (cut : Stage.cuttable K.slots U V) (keep : ∀ a, K.anchors.point (t a) ∈ productSet U V),
      (∃ u : ℕ → ℕ, StrictMono u ∧ t = v ∘ u) ∧
      let D := (K.selectedCut ht cut keep).endpoint
      ∃ (S : Segment E K D), S.retention = p ∧ S.clock = s ∧ S.Hits ∧ S.atStart = id ∧
      S.index = s ∘ t ∧ S.changes = [.select,.narrow U V] ∧ (C.extend S.suffix).Hits ∧
      (C.extend S.suffix).index = B.index ∘ S.index ∧
      (∀ x ∈ D.field.core.realDomain, (C.extend S.suffix).input x = B.input (S.input x)) ∧
      (∀ x ∈ D.field.core.realDomain, q.project ((C.extend S.suffix).atStart x) = B.atStart (S.input x)) ∧
      ∀ {ρ : ℕ → ℝ} {a : ℕ}, (∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) →
        RoomIn K.anchors.point ρ a (frozenSlice K.oldFree K.anchors.point)
          (K.field.core.realDomain ∩ p.project ⁻¹' E.field.core.realDomain) →
        RoomIn D.anchors.point (ρ ∘ t) a (frozenSlice D.oldFree D.anchors.point) D.field.core.realDomain := by
  obtain ⟨g,u,prim,primitiveIns⟩ := primitive
  have matched := chron.matchesAlongFree prim primitiveIns
  let test (x : Space (K.n+K.k)) : Prop := p.project x ∈ E.field.core.realDomain ∧ p.matchesAt x ∧
    q.project (C.atStart x) = B.atStart (p.project x)
  have every : p.AlongFree test := by
    intro W
    filter_upwards [matched W,compare W] with a hm hc admitted
    filter_upwards [hm admitted,hc admitted] with x matchAt mapped
    exact ⟨matchAt.2.1,matchAt.2.2.2,mapped⟩
  obtain ⟨N,U,V,cut,points,all,δ,pos,around⟩ := every.admitted_product chron.1
  obtain ⟨M,tail⟩ := eventually_atTop.mp (clock.and chron.1.2.1)
  let u' (a : ℕ) := a+max N M
  have hu' : StrictMono u' := fun _ _ hab => Nat.add_lt_add_right hab _
  let t := v ∘ u'
  have ht := hv.comp hu'
  have large (a : ℕ) : max N M ≤ t a := (Nat.le_add_left _ _).trans (hv.id_le _)
  have keep (a : ℕ) : K.anchors.point (t a) ∈ productSet U V := by
    have after : N ≤ t a := (le_max_left N M).trans (large a)
    have eq : t a - N + N = t a := Nat.sub_add_cancel after
    simpa only [eq] using points (t a-N)
  let R := K.readingSegment ht cut keep
  let D := (K.selectedCut ht cut keep).endpoint
  let S : Segment E K D :=
    { retention := p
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
    change s ∘ K.indexAt D R.earlier = s ∘ t
    rw [(K.readingSegment_maps ht cut keep).2]
  have readS : S.input = p.project := by
    change p.project ∘ S.atStart = p.project
    rw [inputS,Function.comp_id]
  have late (a : ℕ) : M ≤ t a := (le_max_right N M).trans (large a)
  have hs : S.Hits := by
    apply S.hits_of_image
    · intro x hx
      obtain ⟨inside,reads,_⟩ := (all x hx).2
      rw [readS,inputS]
      exact ⟨inside,reads.1,reads.2⟩
    · intro a
      rw [readS,indexS]
      exact (tail (t a) (late a)).2
  let Q := C.extend S.suffix
  have reference (x : Space (D.n+D.k)) (hx : x ∈ D.field.core.realDomain) :
      q.project (Q.atStart x) = B.atStart (S.input x) := by
    rw [Segment.extend_atStart]
    change q.project (C.atStart (S.atStart x)) = B.atStart (S.input x)
    rw [inputS,readS]
    exact (all x hx).2.2.2
  have map (x : Space (D.n+D.k)) (hx : x ∈ D.field.core.realDomain) :
      Q.input x = B.input (S.input x) := by
    change C.retention.project (Q.atStart x) = B.retention.project (B.atStart (S.input x))
    rw [start,Retention.compose_project,Function.comp_apply,reference x hx]
  have index : Q.index = B.index ∘ S.index := by
    rw [Segment.extend_index,indexS]
    have eq : K.indexAt D S.suffix.earlier = t := (K.readingSegment_maps ht cut keep).2
    rw [eq]
    funext a
    exact (tail (t a) (late a)).1
  obtain ⟨nodes,free⟩ := composed_retest_positions B C S q start ins
  have hQ : Q.Hits := by
    refine ⟨hb.slots.trans hs.slots,Q.input_analytic,?_,?_,?_,?_,Q.index_strict,?_⟩
    · intro x hx
      rw [map x hx]
      exact hb.inside (hs.inside hx)
    · intro x hx i
      rw [map x hx,nodes,hs.current x hx,hb.current _ (hs.inside hx)]
    · intro x hx i
      rw [map x hx,free,hb.explicit _ (hs.inside hx),hs.explicit x hx]
    · intro i x hx
      rw [map x hx]
      have slot : Q.outputSlot i (hb.slots.trans hs.slots) =
        S.outputSlot (B.outputSlot i hb.slots) hs.slots := by
        apply Fin.ext
        change (C.retention.slot i).val = (p.slot (B.outputSlot i hb.slots)).val
        rw [start,p.slot_val chron.count]
        exact q.slot_val names (B.retention.slot i)
      rw [slot,hs.values _ x hx,hb.values _ _ (hs.inside hx)]
    · intro a
      rw [map _ (D.anchors.admissible a),hs.exact_hit,hb.exact_hit,index]
      rfl
  refine ⟨t,ht,U,V,cut,keep,⟨u',hu',rfl⟩,S,rfl,rfl,hs,inputS,indexS,rfl,hQ,index,map,reference,?_⟩
  intro ρ a unit room
  have within : ∀ᶠ i in atTop, ∀ x ∈ K.field.core.realDomain ∩ p.project ⁻¹' E.field.core.realDomain,
      dist x (K.anchors.point i) < δ → x ∈ frozenSlice K.oldFree K.anchors.point i → x ∈ productSet U V := by
    filter_upwards [around] with i read x hx close _
    exact read x hx.1 close ((E.field.core.real_domain_product _).mp hx.2).2
  exact room.cut_of_fixed_radius unit pos within ht.tendsto_atTop

set_option backward.isDefEq.respectTransparency false in
/-- The selected common room keeps both the old record outputs and
the exact composed physical input. -/
theorem record_retest_hits_with_reference_room
    (B : Segment X I E) (hb : B.Hits) (C : Segment X J K)
    (p : Retention E K) (q : Retention I J) (s : ℕ → ℕ)
    (start : C.retention = B.retention.compose q) (ins : p.sameInsertion q)
    (names : I.d = J.d) (chron : p.chronological s)
    (primitive : ∃ (g : Retention E.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (clock : ∀ᶠ i in atTop, C.index i = B.index (s i))
    (compare : p.AlongFree (fun x => q.project (C.atStart x) = B.atStart (p.project x))) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (U : Set (Space K.n)) (V : Set (Space K.k))
      (cut : Stage.cuttable K.slots U V) (keep : ∀ a, K.anchors.point (t a) ∈ productSet U V),
      let D := (K.selectedCut ht cut keep).endpoint
      ∃ (S : Segment E K D), S.retention = p ∧ S.clock = s ∧ S.Hits ∧ S.atStart = id ∧
      S.index = s ∘ t ∧ S.changes = [.select,.narrow U V] ∧ (C.extend S.suffix).Hits ∧
      (C.extend S.suffix).index = B.index ∘ S.index ∧
      (∀ x ∈ D.field.core.realDomain, (C.extend S.suffix).input x = B.input (S.input x)) ∧
      (∀ x ∈ D.field.core.realDomain, q.project ((C.extend S.suffix).atStart x) = B.atStart (S.input x)) ∧
      ∀ {ρ : ℕ → ℝ} {a : ℕ}, (∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) →
        RoomIn K.anchors.point ρ a (frozenSlice K.oldFree K.anchors.point)
          (K.field.core.realDomain ∩ p.project ⁻¹' E.field.core.realDomain) →
        RoomIn D.anchors.point (ρ ∘ t) a (frozenSlice D.oldFree D.anchors.point) D.field.core.realDomain := by
  obtain ⟨t,ht,U,V,cut,keep,_,rest⟩ :=
    record_retest_hits_with_selected_room B hb C p q s start ins names chron primitive clock id strictMono_id compare
  exact ⟨t,ht,U,V,cut,keep,rest⟩

/-- The selected common room keeps the old record outputs and the
composed physical input. -/
theorem record_retest_hits_with_room
    (B : Segment X I E) (hb : B.Hits) (C : Segment X J K)
    (p : Retention E K) (q : Retention I J) (s : ℕ → ℕ)
    (start : C.retention = B.retention.compose q) (ins : p.sameInsertion q)
    (names : I.d = J.d) (chron : p.chronological s)
    (primitive : ∃ (g : Retention E.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (clock : ∀ᶠ i in atTop, C.index i = B.index (s i))
    (compare : p.AlongFree (fun x => q.project (C.atStart x) = B.atStart (p.project x))) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (U : Set (Space K.n)) (V : Set (Space K.k))
      (cut : Stage.cuttable K.slots U V) (keep : ∀ a, K.anchors.point (t a) ∈ productSet U V),
      let D := (K.selectedCut ht cut keep).endpoint
      ∃ (S : Segment E K D), S.retention = p ∧ S.clock = s ∧ S.Hits ∧ S.atStart = id ∧
      S.index = s ∘ t ∧ S.changes = [.select,.narrow U V] ∧ (C.extend S.suffix).Hits ∧
      (C.extend S.suffix).index = B.index ∘ S.index ∧
      (∀ x ∈ D.field.core.realDomain, (C.extend S.suffix).input x = B.input (S.input x)) ∧
      ∀ {ρ : ℕ → ℝ} {a : ℕ}, (∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) →
        RoomIn K.anchors.point ρ a (frozenSlice K.oldFree K.anchors.point)
          (K.field.core.realDomain ∩ p.project ⁻¹' E.field.core.realDomain) →
        RoomIn D.anchors.point (ρ ∘ t) a (frozenSlice D.oldFree D.anchors.point) D.field.core.realDomain := by
  obtain ⟨t,ht,U,V,cut,keep,S,ret,time,hh,input,index,changes,full,clock,map,_,room⟩ :=
    record_retest_hits_with_reference_room B hb C p q s start ins names chron primitive clock compare
  exact ⟨t,ht,U,V,cut,keep,S,ret,time,hh,input,index,changes,full,clock,map,room⟩

/-- The selected room gives the exact composed input map and hits. -/
theorem record_retest_hits
    (B : Segment X I E) (hb : B.Hits) (C : Segment X J K)
    (p : Retention E K) (q : Retention I J) (s : ℕ → ℕ)
    (start : C.retention = B.retention.compose q) (ins : p.sameInsertion q)
    (names : I.d = J.d) (chron : p.chronological s)
    (primitive : ∃ (g : Retention E.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (clock : ∀ᶠ i in atTop, C.index i = B.index (s i))
    (compare : p.AlongFree (fun x => q.project (C.atStart x) = B.atStart (p.project x))) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (U : Set (Space K.n)) (V : Set (Space K.k))
      (cut : Stage.cuttable K.slots U V) (keep : ∀ a, K.anchors.point (t a) ∈ productSet U V),
      let D := (K.selectedCut ht cut keep).endpoint
      ∃ (S : Segment E K D), S.retention = p ∧ S.clock = s ∧ S.Hits ∧ S.atStart = id ∧
      S.index = s ∘ t ∧ S.changes = [.select,.narrow U V] ∧ (C.extend S.suffix).Hits ∧
      (C.extend S.suffix).index = B.index ∘ S.index ∧
      ∀ x ∈ D.field.core.realDomain, (C.extend S.suffix).input x = B.input (S.input x) := by
  obtain ⟨t,ht,U,V,cut,keep,S,ret,time,hh,input,index,changes,full,clock,map,_⟩ :=
    record_retest_hits_with_room B hb C p q s start ins names chron primitive clock compare
  exact ⟨t,ht,U,V,cut,keep,S,ret,time,hh,input,index,changes,full,clock,map⟩

#print axioms composed_retest_positions
#print axioms record_retest_hits_with_selected_room
#print axioms record_retest_hits_with_reference_room
#print axioms record_retest_hits_with_room
#print axioms record_retest_hits

end Hilbert16.CleanRoom.Segment
