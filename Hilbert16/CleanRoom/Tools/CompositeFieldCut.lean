import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.MatchedProductRoom
import Hilbert16.CleanRoom.Tools.RestrictionCofinalAssembly
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RestrictionReplayFields
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
/-! # The common exact input map and coarse estimate on one product

Choose one cofinal real product on which the composite input map and
the normalized field estimate hold everywhere. The selected clock
agrees exactly with the original physical composition. The cut
preserves each already fixed power room, including the comparison
and inverse source balls used by the lifted member.
Source: `05-elimination.tex:636–673,870–909,943–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y J K E : Endpoint source}
  (B : Segment X X Y) (G : Segment X J K) (S : Segment Y K E)

set_option backward.isDefEq.respectTransparency false in
/-- The selected common physical comparison applies on every
regime of the actual lifted chart. -/
theorem composited_map_on_regimes (hits : S.Hits)
    (maps : S.retention.AlongFree (fun x => G.input x = B.input (S.retention.project x))) :
    ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop,
      G.input (S.atStart (W.point a)) = B.input (S.input (W.point a)) := by
  intro W
  filter_upwards [Retention.AlongFree.on_earlier maps S.earlier W] with a ha
  have admitted := hits.inside (W.admissible a)
  have free : S.retention.FreeAdmitted (S.atStart (W.point a)) :=
    ((Y.field.core.real_domain_product _).mp admitted).2
  exact (ha free).self_of_nhds

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Both the actual field estimate and exact physical input map hold
on one selected real product, preserving all the prescribed rooms. -/
theorem composite_field_cut (hb : B.Hits) (hs : S.Hits) (plain : B.Plain)
    (active : 0 < G.shape.length)
    (first : ∀ j c, G.changes[j]?=some c → G.validChange j c)
    (second : ∀ j c, S.changes[j]?=some c → S.validChange j c)
    (added : ∀ j ∉ range S.retention.position, ∃ l ∉ range G.retention.position,
      Change.preserves G.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j))
    (maps : S.retention.AlongFree (fun x => G.input x = B.input (S.retention.project x)))
    (clock : ∀ᶠ a in atTop, (G.extend S.suffix).index a = (B.index ∘ S.index) a)
    (ins : S.retention.sameInsertion G.retention)
    (slots : ∀ i, (G.retention.slot i).val = (S.retention.slot (B.outputSlot i hb.slots)).val)
    (w : StageWidth J) (i : Fin (X.d+1)) (M : ℕ)
    (field : ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop,
      let ρ := w.current J ((G.extend S.suffix).atStart (W.point a))
      0 < ρ ∧ |(E.slots (S.outputSlot (B.outputSlot i hb.slots) hs.slots)).value (W.point a)| ≤ ρ^M) :
    ∃ (s : ℕ → ℕ) (ht : StrictMono s) (U : Set (Space E.n)) (F₀ : Set (Space E.k))
      (cut : Stage.cuttable E.slots U F₀) (points : ∀ a, E.anchors.point (s a) ∈ productSet U F₀),
      let T := E.readingSegment ht cut points
      let Z := (E.selectedCut ht cut points).endpoint
      let S' := S.extend T
      let Q := G.extend S'.suffix
      ∃ (hS : S'.Hits) (hQ : Q.Hits),
        (∀ j c, S'.changes[j]?=some c → S'.validChange j c) ∧
        (∀ j c, Q.changes[j]?=some c → Q.validChange j c) ∧
        (∀ x ∈ Z.field.core.realDomain, Q.input x = B.input (S'.input x)) ∧
        Q.index = B.index ∘ S'.index ∧
        (∀ x ∈ Z.field.core.realDomain, let ρ := w.current J (Q.atStart x)
          0 < ρ ∧ |(Z.slots (Q.outputSlot i hQ.slots)).value x| ≤ ρ^M) ∧
        ∀ {k' : ℕ} (f : Fin k' → Fin E.k) (ρ : ℕ → ℝ) (q : ℕ),
          (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
          RoomIn E.anchors.point ρ q (frozenSlice f E.anchors.point) E.field.core.realDomain →
          RoomIn E.anchors.point ρ q (frozenSlice f E.anchors.point) (productSet U F₀) := by
  let test (x : Space (E.n+E.k)) : Prop :=
    G.input (S.atStart x) = B.input (S.input x) ∧
      let ρ := w.current J ((G.extend S.suffix).atStart x)
      0 < ρ ∧ |(E.slots (S.outputSlot (B.outputSlot i hb.slots) hs.slots)).value x| ≤ ρ^M
  have map := composited_map_on_regimes B G S hs maps
  obtain ⟨N,U,F₀,cut,points,all,room⟩ := E.matched_product_room test univ isOpen_univ
    (Eventually.of_forall fun _ => mem_univ _) fun W => ((map W).and (field W)).mono fun _ h _ => h
  obtain ⟨N₀,tail⟩ := eventually_atTop.mp clock
  let s (a : ℕ) := a+max N N₀
  have ht : StrictMono s := fun _ _ hab => Nat.add_lt_add_right hab _
  have keeps (a : ℕ) : E.anchors.point (s a) ∈ productSet U F₀ := by
    have eq : s a-N+N=s a := by
      have := le_max_left N N₀
      dsimp [s]
      omega
    simpa only [eq] using points (s a-N)
  let T := E.readingSegment ht cut keeps
  let Z := (E.selectedCut ht cut keeps).endpoint
  let S' := S.extend T
  let Q := G.extend S'.suffix
  have hit := hs.extend (E.readingSegment_hits ht cut keeps) (E.readingSegment_plain ht cut keeps)
  have read := (E.readingSegment_maps ht cut keeps).1
  have tick := (E.readingSegment_maps ht cut keeps).2
  have valid : ∀ j c, S'.changes[j]?=some c → S'.validChange j c := by
    apply S.extend_valid T second
    intro j c hc
    change ([.select,.narrow U F₀] : List (Change E.m E.k))[j]?=some c at hc
    have mem := List.mem_of_getElem? hc
    rcases List.mem_cons.mp mem with rfl | rest
    · trivial
    · obtain rfl := List.mem_singleton.mp rest
      trivial
  have map' : ∀ x ∈ Z.field.core.realDomain, G.input (S'.atStart x) = B.input (S'.input x) := by
    intro x hx
    rw [Segment.extend_atStart,Segment.extend_input,Function.comp_apply,Function.comp_apply,read]
    exact (all x hx).1
  have time' : Q.index = B.index ∘ S'.index := by
    funext a
    have eq : Q.index a = (G.extend S.suffix).index (s a) := by
      rw [Segment.extend_index,Segment.extend_index]
      change G.index (K.indexAt Z (S.earlier.trans T.earlier) a) = G.index (K.indexAt E S.earlier (s a))
      rw [Endpoint.indexAt_trans S.earlier T.earlier,Function.comp_apply,tick]
    rw [eq,tail _ (by have := le_max_right N N₀; dsimp [s]; omega),Function.comp_apply,
      Segment.extend_index,Function.comp_apply,tick]
    rfl
  have positions := Segment.replay_positions B G S' plain ins
  have global := Segment.hits_prepend_retested B G S' hb hit map' time' positions.1 positions.2 slots
  have validGlobal := G.extend_valid_retested S' active first valid added
  refine ⟨s,ht,U,F₀,cut,keeps,hit,global,valid,validGlobal,?_,time',?_,?_⟩
  · intro x hx
    rw [Segment.extend_input]
    exact map' x hx
  · intro x hx
    have localSlot : Q.outputSlot i global.slots =
        S'.outputSlot (B.outputSlot i hb.slots) hit.slots := Fin.ext (slots i)
    have same := (all x hx).2
    have input : Q.atStart x = G.atStart (S.atStart x) := by
      rw [Segment.extend_atStart,Function.comp_apply]
      change G.atStart (S'.atStart x) = _
      rw [Segment.extend_atStart,Function.comp_apply,read]
      rfl
    rw [input]
    change 0 < w.current J (G.atStart (S.atStart x)) ∧
      |(Z.slots (Q.outputSlot i global.slots)).value x| ≤ w.current J (G.atStart (S.atStart x))^M
    have value := (E.readingSegment_hits ht cut keeps).values
      (S.outputSlot (B.outputSlot i hb.slots) hs.slots) x hx
    rw [(E.readingSegment_plain ht cut keeps).input,read] at value
    have idx : Q.outputSlot i global.slots =
        T.outputSlot (S.outputSlot (B.outputSlot i hb.slots) hs.slots) (E.readingSegment_hits ht cut keeps).slots := by
      apply localSlot.trans
      apply Fin.ext
      change (S.retention.slot _).val = (T.retention.slot _).val
      rw [(E.readingSegment_plain ht cut keeps).1]
      rfl
    rw [idx,value]
    have inputOld : (G.extend S.suffix).atStart x = G.atStart (S.atStart x) := by
      rw [Segment.extend_atStart,Function.comp_apply]
      rfl
    dsimp only at same
    rw [inputOld] at same
    exact same
  · intro k' f ρ q unit before
    exact room f ρ q unit (Eventually.of_forall fun _ _ _ => mem_univ _) before

#print axioms composite_field_cut

end Hilbert16.CleanRoom.Segment
