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
import Hilbert16.CleanRoom.LayoutThroughStores
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingCut
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PromotionFinalRoom
import Hilbert16.CleanRoom.Tools.RestrictionCofinalAssembly
import Hilbert16.CleanRoom.Tools.RestrictionReplayFields
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
import Hilbert16.CleanRoom.UnchangedSteps
/-! # Exact composition on a selected room retaining its power estimates

The physical prefix agrees with the lifted suffix along every
admitted regime. A common selection and product restriction then
make the input and clock identities exact. The same layout, square
inverse and available power room survive the restriction.
Source: `05-elimination.tex:495–526,627–635,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r pw loss : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I J E : Endpoint source} {S : Segment Y J E} (M : Layout S e r)

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Retain the quantitative local square and its actual power room
while restricting the final common physical calculation. -/
theorem physical_prepend_cofinal_cut (B : Segment X X Y) (G : Segment X I J)
    (hb : B.Hits) (hs : S.Hits) (plain : B.Plain)
    (active : 0 < G.shape.length)
    (first : ∀ j c, G.changes[j]? = some c → G.validChange j c)
    (second : ∀ j c, S.changes[j]? = some c → S.validChange j c)
    (trace : ∀ j ∉ range S.retention.position, ∃ l ∉ range G.retention.position,
      Change.preserves G.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j))
    (map : ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop,
      G.input (S.atStart (W.point a)) = B.input (S.input (W.point a)))
    (clock : ∀ᶠ a in atTop, (G.extend S.suffix).index a = (B.index ∘ S.index) a)
    (ins : S.retention.sameInsertion G.retention)
    (slots : ∀ i, (G.retention.slot i).val = (S.retention.slot (B.outputSlot i hb.slots)).val)
    (stored : S.StoredStart)
    (ρ : ℕ → ℝ) (unit : ∀ᶠ a in atTop, 0 < S.hitScale ρ a ∧ S.hitScale ρ a ≤ 1)
    (room : RoomIn E.anchors.point (S.hitScale ρ) pw (frozenSlice S.oldFree E.anchors.point) E.field.core.realDomain)
    (jac : M.JacobianBound id M.anchor (S.hitScale ρ) loss) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (U : Set (Space E.n)) (W : Set (Space E.k))
      (cut : Stage.cuttable E.slots U W) (points : ∀ a, E.anchors.point (t a) ∈ productSet U W),
      let T := E.readingSegment ht cut points
      let E' := (E.selectedCut ht cut points).endpoint
      let S' := S.extend T
      let C := G.extend S'.suffix
      ∃ L : Layout S' e r,
        S'.Hits ∧ C.Hits ∧ S'.shape = S.shape ∧
        (∀ j c, S'.changes[j]? = some c → S'.validChange j c) ∧
        (∀ j c, C.changes[j]? = some c → C.validChange j c) ∧
        (∀ x ∈ E'.field.core.realDomain, G.input (S'.atStart x) = B.input (S'.input x)) ∧
        C.index = B.index ∘ S'.index ∧ C.index = (G.extend S.suffix).index ∘ t ∧
        S'.hitScale ρ = S.hitScale ρ ∘ t ∧ L.records = M.records ∧ L.exogenous = M.exogenous ∧
        (∀ a, L.square a = M.square (t a)) ∧ (∀ a, L.anchor a = M.anchor (t a)) ∧
        RoomIn E'.anchors.point (S'.hitScale ρ) pw (frozenSlice S'.oldFree E'.anchors.point) E'.field.core.realDomain ∧
        L.JacobianBound id L.anchor (S'.hitScale ρ) loss := by
  obtain ⟨N,U,W,cut,points,all,δ,hδ,ballInside⟩ := E.cofinal_product_room_fixed
    (fun x => G.input (S.atStart x) = B.input (S.input x)) map
  obtain ⟨M₀,tail⟩ := eventually_atTop.mp clock
  let t (a : ℕ) := a + max N M₀
  have ht : StrictMono t := fun _ _ hab => Nat.add_lt_add_right hab _
  have keeps (a : ℕ) : E.anchors.point (t a) ∈ productSet U W := by
    have eq : t a - N + N = t a := by
      have := le_max_left N M₀
      dsimp [t]
      omega
    simpa only [eq] using points (t a - N)
  let T := E.readingSegment ht cut keeps
  let E' := (E.selectedCut ht cut keeps).endpoint
  let S' := S.extend T
  let C := G.extend S'.suffix
  have hitT := E.readingSegment_hits ht cut keeps
  have hit := hs.extend hitT (E.readingSegment_plain ht cut keeps)
  have read := (E.readingSegment_maps ht cut keeps).1
  have tick := (E.readingSegment_maps ht cut keeps).2
  have valid : ∀ j c, S'.changes[j]? = some c → S'.validChange j c := by
    apply S.extend_valid T second
    intro j c hc
    change ([.select, .narrow U W] : List (Change E.m E.k))[j]? = some c at hc
    have mem := List.mem_of_getElem? hc
    rcases List.mem_cons.mp mem with rfl | rest
    · trivial
    · obtain rfl := List.mem_singleton.mp rest
      trivial
  have map' : ∀ x ∈ E'.field.core.realDomain,
      G.input (S'.atStart x) = B.input (S'.input x) := by
    intro x hx
    rw [Segment.extend_atStart,Segment.extend_input,Function.comp_apply,Function.comp_apply,read]
    exact all x hx
  have newTime : S'.index = S.index ∘ t := by
    rw [Segment.extend_index, tick]
  have combined : C.index = (G.extend S.suffix).index ∘ t := by
    funext a
    rw [Segment.extend_index,Segment.extend_index]
    change G.index (J.indexAt E' (S.earlier.trans T.earlier) a) = G.index (J.indexAt E S.earlier (t a))
    rw [Endpoint.indexAt_trans S.earlier T.earlier,Function.comp_apply,tick]
  have clock' : C.index = B.index ∘ S'.index := by
    funext a
    rw [combined,Function.comp_apply,tail _ (by have := le_max_right N M₀; dsimp [t]; omega),newTime]
    rfl
  have positions := Segment.replay_positions B G S' plain ins
  have global := Segment.hits_prepend_retested B G S' hb hit map' clock' positions.1 positions.2 slots
  have allValid := G.extend_valid_retested S' active first valid trace
  have shape : S'.shape = S.shape := S.extend_shape_empty (S := T) rfl
  have same : E.SameInputs E' := ⟨T.earlier,rfl,fun x j => congrFun (congrFun read x) j⟩
  let L := M.follow S' same rfl (stored.extend T).last shape
  have hitWidth : S'.hitScale ρ = S.hitScale ρ ∘ t := by
    change ρ ∘ J.indexAt E' (S.earlier.trans T.earlier) = _
    rw [Endpoint.indexAt_trans S.earlier T.earlier,tick]
    rfl
  have squares (a : ℕ) : L.square a = M.square (t a) := M.follow_square S' same rfl (stored.extend T).last shape a (t a) (congrFun newTime a)
  have anchors (a : ℕ) : L.anchor a = M.anchor (t a) := by
    funext j
    change E'.anchors.point a ((M.perm.trans (finCongr same.choose_spec.choose)) (Fin.castAdd Y.k j)) =
      E.anchors.point (t a) (M.perm (Fin.castAdd Y.k j))
    simp only [Equiv.trans_apply,finCongr_apply]
    rfl
  have room' := room.cut_of_fixed_radius unit hδ (ballInside.mono fun a h x hx near _ => h x hx near) ht.tendsto_atTop
  have roomFinal : RoomIn E'.anchors.point (S'.hitScale ρ) pw (frozenSlice S'.oldFree E'.anchors.point) E'.field.core.realDomain := by
    rw [hitWidth]
    exact room'
  have jacFinal : L.JacobianBound id L.anchor (S'.hitScale ρ) loss := by
    obtain ⟨K,hK,old⟩ := jac
    refine ⟨K,hK,?_⟩
    rw [hitWidth]
    filter_upwards [ht.tendsto_atTop.eventually old] with a ha
    rw [squares,anchors]
    exact ha
  exact ⟨t,ht,U,W,cut,keeps,L,hit,global,shape,valid,allValid,map',clock',combined,hitWidth,rfl,rfl,squares,anchors,roomFinal,jacFinal⟩

#print axioms physical_prepend_cofinal_cut

end Hilbert16.CleanRoom.Layout
