import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActiveBoundaries
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.BoundaryForward
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LayoutThroughStores
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixBuild
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ExtendedSuffixIntervals
import Hilbert16.CleanRoom.Tools.MeasuredProductCut
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
import Hilbert16.CleanRoom.Tools.SelectedComparisonReceipts
import Hilbert16.CleanRoom.Tools.SelectedCompletedProfile
import Hilbert16.CleanRoom.Tools.SelectedProfileAgreement
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The common lifted profile on the final selected product

The original profile remains valid on the final real product. Its
earlier layouts retain the selected transported hits. The two new
nonstructural boundaries carry the same record order and the actual
terminal source room. No power or finite generator list needs to
be chosen again when the record accuracy changes.
Source: `05-elimination.tex:408–435,495–526,649–673,943–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {V : Segment X I E} (M : Layout V e r)
  {D : PrefixData I} {ρ : ℕ → ℝ} {accuracy : Option ℕ}
  {s : ℕ → ℕ} (hs : StrictMono s) {O : Set (Space E.n)} {F₀ : Set (Space E.k)}
  (cut : Stage.cuttable E.slots O F₀) (points : ∀ a, E.anchors.point (s a) ∈ productSet O F₀)
  (L : Layout (V.extend (E.readingSegment hs cut points)) e r)

set_option backward.isDefEq.respectTransparency false in
/-- The selected product retains the full chronological profile,
using the actual final measured bounds on its prescribed powers. -/
theorem controlled_selected_product (calculus : Packages.FormulaPacketClosure source)
    (old : M.Controlled D ρ order none) (stored : V.StoredStart)
    (active : 0 < V.shape.length)
    (records : L.records=M.records) (extra : L.exogenous=M.exogenous)
    (unit : ∀ᶠ a in atTop, 0 < V.hitScale ρ a ∧ V.hitScale ρ a ≤ 1)
    (bounds : L.Bounds ((V.extend (E.readingSegment hs cut points)).hitScale ρ) order
      (D.powers D.shape.length) accuracy) : L.Controlled D ρ order accuracy := by
  let S := E.readingSegment hs cut points
  let Z := (E.selectedCut hs cut points).endpoint
  let G := V.extend S
  have shape : G.shape=V.shape := V.extend_shape_empty (S := S) rfl
  have scale := V.hitScale_selected_product hs cut points (ρ := ρ)
  have hits := old.1.extend (E.readingSegment_hits hs cut points) (E.readingSegment_plain hs cut points)
  have agree := V.agrees_selected_product hs cut points calculus old.2.1.1
  obtain ⟨generatorRoom,generators⟩ := Segment.selected_generator_tests hs cut points old.2.1
  have units : ∀ᶠ a in atTop, 0 < G.hitScale ρ a ∧ G.hitScale ρ a ≤ 1 := by
    rw [scale]
    exact hs.tendsto_atTop.eventually unit
  have noRest : G.noRestriction := by
    intro l mem
    rw [Segment.extend_changes,List.mem_append] at mem
    rcases mem with prev | later
    · exact old.2.1.2.1 l prev
    · have empty := Change.filterMap_cast_empty V.sameFlag.symm V.sameFree.symm (show S.shape=[] from rfl)
      have bad : Shape.restrict l ∈ (S.changes.map (Change.cast V.sameFlag.symm V.sameFree.symm)).filterMap Change.shape :=
        List.mem_filterMap.mpr ⟨.restrict l,later,rfl⟩
      rw [empty] at bad
      exact List.not_mem_nil bad
  have recs : List.ofFn L.records = D.recordOrder D.shape.length := by rw [records]; exact old.2.2.1
  have exos : List.ofFn L.exogenous = D.exogenousOrder D.shape.length := by rw [extra]; exact old.2.2.2.1
  have fixed := Eventually.of_forall (f := atTop) hits.fixed_inputs
  refine ⟨hits,?_,recs,exos,bounds⟩
  apply PrefixInvariant.of_completed units agree noRest generatorRoom generators
  intro j hj
  by_cases earlier : j ≤ V.changes.length
  · exact ((old.2.1.2.2.2.1 j earlier).1).selected_product hs cut points earlier
  obtain ⟨q,rfl⟩ : ∃ q, j=V.changes.length+q := ⟨j-V.changes.length,by omega⟩
  have qle : q ≤ S.changes.length := by
    rw [V.extend_changes,List.length_append,List.length_map] at hj
    omega
  have zero : S.structuralIndex q=0 := by
    have empty : S.shape=[] := rfl
    have count : S.structuralIndex q ≤ S.structuralIndex S.changes.length := (S.boundaries_mono qle).2
    rw [S.structuralIndex_last,empty] at count
    exact Nat.eq_zero_of_le_zero count
  have index : G.structuralIndex (V.changes.length+q)=D.shape.length := by
    rw [V.structuralIndex_extend_tail S q,zero,Nat.add_zero,old.2.1.1.1]
  have stage : G.stage (V.changes.length+q)=S.stage q := V.extend_stage_tail S q
  let j := V.changes.length+q
  let B := G.atBoundary j
  have same : E.SameInputs (G.stage j) := by
    rw [show G.stage j = S.stage q from stage]
    exact S.sameInputs_initial qle zero
  have sameShape : B.shape = V.shape := by
    change (G.changes.take j).filterMap Change.shape = _
    rw [V.extend_changes,show j=V.changes.length+q from rfl,List.take_length_add_append,
      ← List.map_take,List.filterMap_append]
    have empty : ((S.changes.take q).map (Change.cast V.sameFlag.symm V.sameFree.symm)).filterMap Change.shape = [] := by
      apply List.length_eq_zero_iff.mp
      rw [Change.shape_length_cast]
      exact zero
    rw [empty,List.append_nil]
    rfl
  have positive : 0 < G.structuralIndex j := by
    rw [show G.structuralIndex j = D.shape.length from index,← old.2.1.1.1]
    exact active
  have saved := (stored.extend S).after positive
  let P := M.follow B same rfl saved sameShape
  apply (G.completed_iff_layout j fixed).mpr
  have room := L.room_at_boundary bounds (fixed.mono L.assemble_anchor_of_free) units le_rfl j
  refine ⟨e,r,P,?_,?_,?_⟩
  · change List.ofFn M.records = _
    rw [show G.structuralIndex j = D.shape.length from index]
    exact old.2.2.1
  · change List.ofFn M.exogenous = _
    rw [show G.structuralIndex j = D.shape.length from index]
    exact old.2.2.2.1
  · rw [show G.structuralIndex j = D.shape.length from index]
    exact G.boundary_forward P fixed units room le_rfl

#print axioms controlled_selected_product

end Hilbert16.CleanRoom.Layout
