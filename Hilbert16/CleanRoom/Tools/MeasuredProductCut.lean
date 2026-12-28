import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CommonCorrection
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LayoutRestriction
import Hilbert16.CleanRoom.LayoutThroughStores
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.MeasuredRestriction
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The measured layout on its selected real product

The concluding product restriction retains the inverse-record estimate
at the same precision. Both independent maps are exactly the earlier
maps at the selected time, and the prescribed source room remains
available. Source: `05-elimination.tex:413–418,495–506,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r order pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} (L : Layout C e r) {powers : Powers}
  {accuracy : Option ℕ} {ρ : ℕ → ℝ} {s : ℕ → ℕ} (hs : StrictMono s)
  {U : Set (Space E.n)} {V : Set (Space E.k)}
  (cut : Stage.cuttable E.slots U V) (points : ∀ a, E.anchors.point (s a) ∈ productSet U V)

set_option backward.isDefEq.respectTransparency false in
/-- The selected product admits the same layout, square and record
maps, with unchanged powers and measured inverse accuracy. -/
theorem measured_product_cut_with_maps (hits : C.Hits) (stored : C.StoredStart)
    (bounds : L.Bounds (C.hitScale ρ) order powers accuracy)
    (lim : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (le : pw ≤ powers.availableSource) (margin : pw < powers.inverseSource)
    (room : RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point) (productSet U V)) :
    let S := E.readingSegment hs cut points
    let W := C.extend S
    ∃ (M : Layout W e r), M.perm = L.perm ∧ M.records = L.records ∧ M.exogenous = L.exogenous ∧
      W.Hits ∧ W.StoredStart ∧ M.Bounds (W.hitScale ρ) order powers accuracy ∧
      M.anchor = L.anchor ∘ s ∧ (∀ i, M.square i = L.square (s i)) ∧ (∀ i, M.output i = L.output (s i)) := by
  let S := E.readingSegment hs cut points
  let Z := (E.selectedCut hs cut points).endpoint
  let W := C.extend S
  obtain ⟨input, idx⟩ := E.readingSegment_maps hs cut points
  have same : E.SameInputs Z := by
    refine ⟨S.earlier,rfl,fun x j => ?_⟩
    rw [show E.inputAt Z S.earlier = id from input]
    rfl
  have shape : W.shape = C.shape := C.extend_shape_empty (S := S) rfl
  let M := L.follow W same rfl (stored.last.extend S.earlier) shape
  have clock (a : ℕ) : W.index a = C.index (s a) := by
    rw [C.extend_index S,idx]
    rfl
  have square (a : ℕ) : M.square a = L.square (s a) :=
    L.follow_square _ same rfl _ shape a _ (clock a)
  have output (a : ℕ) : M.output a = L.output (s a) :=
    L.follow_output _ same rfl _ shape a _ (clock a)
  have selected : M.anchor = L.anchor ∘ s := by
    funext a j
    rfl
  have scale : W.hitScale ρ = C.hitScale ρ ∘ s := by
    rw [Segment.hitScale,Endpoint.indexAt_trans C.earlier S.earlier,idx]
    rfl
  have ok : W.Hits := hits.extend (E.readingSegment_hits hs cut points) (E.readingSegment_plain hs cut points)
  have room' : RoomIn Z.anchors.point (W.hitScale ρ) pw
      (frozenSlice W.oldFree Z.anchors.point) Z.field.core.realDomain := by
    rw [scale]
    exact room.reindex hs.tendsto_atTop
  have domain := M.domain_of_cut_room (time := id) (z := M.anchor)
    (Eventually.of_forall (M.assemble_anchor ok)) room'
  have old : L.boundsAt s M.anchor (W.hitScale ρ) order powers accuracy := by
    rw [selected,scale]
    obtain ⟨c,d,b,K,hc,hd,hb,hK,ev⟩ := bounds
    exact ⟨c,d,b,K,hc,hd,hb,hK,hs.tendsto_atTop.eventually ev⟩
  have measured := L.boundsAt_restrict_measured M old square output
    (scale.symm ▸ lim.comp hs.tendsto_atTop) (scale.symm ▸ hs.tendsto_atTop.eventually unit)
    le margin domain
  exact ⟨M,Equiv.ext (fun _ => rfl),rfl,rfl,ok,stored.extend S,measured,selected,square,output⟩

theorem measured_product_cut (hits : C.Hits) (stored : C.StoredStart)
    (bounds : L.Bounds (C.hitScale ρ) order powers accuracy)
    (lim : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (le : pw ≤ powers.availableSource) (margin : pw < powers.inverseSource)
    (room : RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point) (productSet U V)) :
    let S := E.readingSegment hs cut points
    let W := C.extend S
    ∃ (M : Layout W e r), M.perm = L.perm ∧ M.records = L.records ∧ M.exogenous = L.exogenous ∧
      W.Hits ∧ W.StoredStart ∧ M.Bounds (W.hitScale ρ) order powers accuracy := by
  obtain ⟨M,perm,recs,exos,ok,saved,controlled,_,_,_⟩ :=
    L.measured_product_cut_with_maps hs cut points hits stored bounds lim unit le margin room
  exact ⟨M,perm,recs,exos,ok,saved,controlled⟩

#print axioms measured_product_cut_with_maps

#print axioms measured_product_cut

end Hilbert16.CleanRoom.Layout
