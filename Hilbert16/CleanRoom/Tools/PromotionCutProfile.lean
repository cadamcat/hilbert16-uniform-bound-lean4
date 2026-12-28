import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActiveBoundaries
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.BackgroundClosure
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LayoutThroughStores
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ControlledFromBoundaries
import Hilbert16.CleanRoom.Tools.PromotionBoundaryProfiles
import Hilbert16.CleanRoom.Tools.PromotionChargeAppend
import Hilbert16.CleanRoom.Tools.PromotionCofinalCut
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The completed boundary orders after the common final cut

The final product restriction adds only a selection and a restriction
of the real domain. Every earlier layout reads the same coordinates.
The last layout has the same record order on the selected final
room, and both new steps introduce no monomial charge.
Source: `05-elimination.tex:408–435,495–526,627–635,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r order pw loss : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} (V : Segment X I E)
  {s : ℕ → ℕ} (hs : StrictMono s) {U : Set (Space E.n)} {W : Set (Space E.k)}
  (cut : Stage.cuttable E.slots U W) (points : ∀ a, E.anchors.point (s a) ∈ productSet U W)

namespace Segment

private theorem cut_tail_charges {m k m' k' n' : ℕ} (F : FlagSignature m k)
    (hm : m' = m) (hk : k' = k) (U : Set (Space n')) (W : Set (Space k')) (ps : List Instruction) :
    Factors.inventory F ps ([.select, .narrow U W].map (Change.cast hm hk)) = [] := by
  subst m' k'
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The selected common room retains all original charged factors at
its actual selected anchors. -/
theorem charges_after_reading_cut (ρ : ℕ → ℝ) (charged : V.chargesAtHits ρ) :
    (V.extend (E.readingSegment hs cut points)).chargesAtHits ρ := by
  let S := E.readingSegment hs cut points
  let Z := (E.selectedCut hs cut points).endpoint
  let C := V.extend S
  have sameScale : C.hitScale ρ = V.hitScale ρ ∘ s := by
    change ρ ∘ I.indexAt Z (V.earlier.trans S.earlier) = _
    rw [Endpoint.indexAt_trans V.earlier S.earlier,(E.readingSegment_maps hs cut points).2]
    rfl
  have sameRead (a : ℕ) : C.atStart (Z.anchors.point a) = V.atStart (E.anchors.point (s a)) := by
    rw [Segment.extend_atStart,Function.comp_apply,(E.readingSegment_maps hs cut points).1]
    rfl
  intro γ member
  change γ ∈ Factors.inventory I.F I.instructions C.changes at member
  rw [V.extend_changes,Factors.inventory_concat] at member
  have empty : Factors.inventory I.F (I.instructions ++ V.changes.flatMap Change.instructions)
      (S.changes.map (Change.cast V.sameFlag.symm V.sameFree.symm)) = [] :=
    cut_tail_charges I.F V.sameFlag.symm V.sameFree.symm U W _
  rw [empty,List.append_nil] at member
  obtain ⟨N,old⟩ := charged γ member
  refine ⟨N,?_⟩
  rw [show (V.extend S).hitScale ρ = V.hitScale ρ ∘ s from sameScale]
  filter_upwards [hs.tendsto_atTop.eventually old] with a ha
  change _ ≤ Factors.exponential γ (I.field.scale (C.atStart (Z.anchors.point a))) ∧
    _ ≤ (Factors.exponential γ (I.field.scale (C.atStart (Z.anchors.point a))))⁻¹
  rw [sameRead]
  exact ha

end Segment

namespace Layout

variable (M : Layout V e r)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The actual selected cut preserves the profile's list of boundary
layouts, with all constants paid on the new common room. -/
theorem controlled_after_reading_cut {D : PrefixData I} {ρ : ℕ → ℝ}
    (calculus : Packages.FormulaPacketClosure source)
    (old : M.Controlled D ρ order none) (stored : V.StoredStart) (active : 0 < V.shape.length)
    (unit : ∀ᶠ a in atTop, 0 < V.hitScale ρ a ∧ V.hitScale ρ a ≤ 1)
    (lim : Tendsto (V.hitScale ρ) atTop (𝓝 0))
    (charges : V.chargesAtHits ρ)
    (L : Layout (V.extend (E.readingSegment hs cut points)) e r)
    (records : L.records = M.records) (extra : L.exogenous = M.exogenous)
    (room : RoomIn (E.selectedCut hs cut points).endpoint.anchors.point
      ((V.extend (E.readingSegment hs cut points)).hitScale ρ) pw
      (frozenSlice (V.extend (E.readingSegment hs cut points)).oldFree
        (E.selectedCut hs cut points).endpoint.anchors.point) (E.selectedCut hs cut points).endpoint.field.core.realDomain)
    (jac : L.JacobianBound id L.anchor ((V.extend (E.readingSegment hs cut points)).hitScale ρ) loss) :
    ∃ D' : PrefixData I, L.Controlled D' ρ order none := by
  let S := E.readingSegment hs cut points
  let Z := (E.selectedCut hs cut points).endpoint
  let C := V.extend S
  have shape : C.shape = V.shape := V.extend_shape_empty (S := S) rfl
  have dShape : D.shape = V.shape := old.2.1.1.1.symm
  have nonempty : 0 < C.shape.length := by rwa [shape]
  have hits := old.1.extend (E.readingSegment_hits hs cut points) (E.readingSegment_plain hs cut points)
  have sameScale : C.hitScale ρ = V.hitScale ρ ∘ s := by
    change ρ ∘ I.indexAt Z (V.earlier.trans S.earlier) = _
    rw [Endpoint.indexAt_trans V.earlier S.earlier,(E.readingSegment_maps hs cut points).2]
    rfl
  have units : ∀ᶠ a in atTop, 0 < C.hitScale ρ a ∧ C.hitScale ρ a ≤ 1 := by
    rw [sameScale]
    exact hs.tendsto_atTop.eventually unit
  have decay : Tendsto (C.hitScale ρ) atTop (𝓝 0) := by
    rw [sameScale]
    exact lim.comp hs.tendsto_atTop
  have noRest : C.noRestriction := by
    intro l mem
    rw [Segment.extend_changes,List.mem_append] at mem
    rcases mem with prev | later
    · exact old.2.1.2.1 l prev
    · have empty := Change.filterMap_cast_empty V.sameFlag.symm V.sameFree.symm (show S.shape = [] from rfl)
      have impossible : Shape.restrict l ∈ (S.changes.map (Change.cast V.sameFlag.symm V.sameFree.symm)).filterMap Change.shape :=
        List.mem_filterMap.mpr ⟨.restrict l,later,rfl⟩
      rw [empty] at impossible
      exact List.not_mem_nil impossible
  let recs (j : ℕ) := if j = 0 then [] else D.recordOrder j
  let exos (j : ℕ) := if j = 0 then List.ofFn C.retention.extra else D.exogenousOrder j
  have last : recs C.shape.length = List.ofFn L.records ∧ exos C.shape.length = List.ofFn L.exogenous := by
    dsimp [recs,exos]
    rw [if_neg nonempty.ne',if_neg nonempty.ne',shape,← dShape,records,extra,old.2.2.1,old.2.2.2.1]
    exact ⟨rfl,rfl⟩
  refine L.controlled_of_boundary_layouts calculus hits (fun E => E.near_background_jets) ρ order pw loss decay units noRest nonempty
    (V.charges_after_reading_cut hs cut points ρ charges) room jac recs exos ⟨rfl,rfl⟩ last ?_
  intro j hj positive
  by_cases earlier : j ≤ V.changes.length
  · have st := V.extend_stage S earlier
    have steps : (V.atBoundary j).changes = C.changes.take j := by
      change V.changes.take j = _
      rw [V.extend_changes,List.take_append_of_le_length earlier]
    have index : C.structuralIndex j = V.structuralIndex j := by
      change ((C.changes.take j).filterMap Change.shape).length = _
      rw [← steps]
      rfl
    have fixed := Eventually.of_forall (f := atTop) old.1.fixed_inputs
    obtain ⟨e',r',Q,recs',exos',_⟩ := (V.completed_iff_layout j fixed).mp (old.2.1.2.2.2.1 j earlier).1
    obtain ⟨Q',hr,he⟩ := Segment.boundary_layout_transport j st (V.atBoundary j) Q rfl rfl steps
    refine ⟨e',r',Q',?_,?_⟩
    · change List.ofFn Q'.records = recs (C.structuralIndex j)
      rw [hr,recs']
      dsimp only [recs]
      rw [if_neg positive.ne',index]
    · change List.ofFn Q'.exogenous = exos (C.structuralIndex j)
      rw [he,exos']
      dsimp only [exos]
      rw [if_neg positive.ne',index]
  obtain ⟨q,rfl⟩ : ∃ q, j = V.changes.length+q := ⟨j-V.changes.length,by omega⟩
  have qlt : q < S.changes.length := by
    rw [V.extend_changes,List.length_append,List.length_map] at hj
    exact Nat.lt_of_add_lt_add_left hj
  have noShapes : (S.atBoundary q).shape = [] := by
    have empty : S.shape = [] := rfl
    change (S.changes.take q).filterMap Change.shape = []
    apply List.eq_nil_of_length_eq_zero
    have h := List.Sublist.length_le ((List.take_sublist q S.changes).filterMap Change.shape)
    change S.changes.filterMap Change.shape = [] at empty
    rw [empty,List.length_nil] at h
    omega
  let Q := V.extend (S.atBoundary q)
  have shapeQ : Q.shape = V.shape := V.extend_shape_empty (S := S.atBoundary q) noShapes
  have same : E.SameInputs (S.stage q) := S.sameInputs_initial qlt.le (by exact congrArg List.length noShapes)
  let M' := M.follow Q same rfl (stored.extend (S.atBoundary q)).last shapeQ
  have st : C.stage (V.changes.length+q) = S.stage q := V.extend_stage_tail S q
  have steps : Q.changes = C.changes.take (V.changes.length+q) := by
    change V.changes ++ ((S.changes.take q).map (Change.cast V.sameFlag.symm V.sameFree.symm)) =
      (V.changes ++ S.changes.map (Change.cast V.sameFlag.symm V.sameFree.symm)).take (V.changes.length+q)
    rw [List.take_length_add_append,List.map_take]
  have index : C.structuralIndex (V.changes.length+q) = V.shape.length := by
    change ((C.changes.take (V.changes.length+q)).filterMap Change.shape).length = _
    rw [← steps]
    exact congrArg List.length shapeQ
  obtain ⟨M'',hr,he⟩ := Segment.boundary_layout_transport (V.changes.length+q) st Q M' rfl rfl steps
  refine ⟨e,r,M'',?_,?_⟩
  · change List.ofFn M''.records = recs (C.structuralIndex (V.changes.length+q))
    rw [hr]
    change List.ofFn M.records = _
    dsimp only [recs]
    rw [if_neg positive.ne',index,← dShape]
    exact old.2.2.1
  · change List.ofFn M''.exogenous = exos (C.structuralIndex (V.changes.length+q))
    rw [he]
    change List.ofFn M.exogenous = _
    dsimp only [exos]
    rw [if_neg positive.ne',index,← dShape]
    exact old.2.2.2.1

#print axioms Segment.charges_after_reading_cut
#print axioms controlled_after_reading_cut

end Layout
end Hilbert16.CleanRoom
