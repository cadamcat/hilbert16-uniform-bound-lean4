import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundaryForward
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LayoutThroughStores
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixBuild
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.SelectedComparisonReceipts
import Hilbert16.CleanRoom.Tools.SelectedProfileAgreement
/-! # The prescribed prefix invariant after the final product cut

The earlier completed layouts are measured at the very same selected
images of the final hit. The remaining selection and domain restriction
use the terminal record order and the actual independent source room
of the final layout. Thus the original profile still serves the
entire chronological calculation.
Source: `05-elimination.tex:408–435,495–526,649–673,943–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {V : Segment X I E} {D : PrefixData I} {ρ : ℕ → ℝ}
  {s : ℕ → ℕ} (hs : StrictMono s) {O : Set (Space E.n)} {F₀ : Set (Space E.k)}
  (cut : Stage.cuttable E.slots O F₀) (points : ∀ a, E.anchors.point (s a) ∈ productSet O F₀)

set_option backward.isDefEq.respectTransparency false in
/-- Each boundary up to the end of the earlier calculation keeps
its actual layout, maps, fixed powers and forward estimates. -/
theorem Completed.selected_product {j : ℕ} (hj : j ≤ V.changes.length)
    (completed : V.Completed j ρ order D) :
    (V.extend (E.readingSegment hs cut points)).Completed j ρ order D := by
  let S := E.readingSegment hs cut points
  let Z := (E.selectedCut hs cut points).endpoint
  let G := V.extend S
  have stage : G.stage j=V.stage j := V.extend_stage S hj
  have index : G.structuralIndex j=V.structuralIndex j := by
    unfold structuralIndex
    rw [V.extend_changes,List.take_append_of_le_length hj]
  unfold Segment.Completed at completed ⊢
  rw [stage,index]
  obtain ⟨B,tail,retain,clock,steps,through,e',r',L,assemble,recs,exos,forward⟩ := completed
  have hit := V.hitAt_selected_product hs cut points tail
  have scale := V.hitScale_selected_product hs cut points (ρ := ρ)
  have time : (V.stage j).indexAt Z (tail.trans S.earlier) = ((V.stage j).indexAt E tail) ∘ s := by
    rw [Endpoint.indexAt_trans tail S.earlier,(E.readingSegment_maps hs cut points).2]
  have physical (a : ℕ) : G.input (Z.anchors.point a) = V.input (E.anchors.point (s a)) := by
    rw [Segment.extend_input,Function.comp_apply,(E.readingSegment_maps hs cut points).1]
    rfl
  refine ⟨B,tail.trans S.earlier,retain,clock,?_,?_,e',r',L,?_,recs,exos,?_⟩
  · rw [V.extend_changes,List.take_append_of_le_length hj]
    exact steps
  · intro a
    have read := through (s a)
    rw [hit,Function.comp_apply,physical]
    exact read
  · rw [hit,time]
    exact hs.tendsto_atTop.eventually assemble
  · rw [hit,scale,time]
    obtain ⟨c,K,hc,hK,ev⟩ := forward
    exact ⟨c,K,hc,hK,hs.tendsto_atTop.eventually ev⟩

/-- The selected generator tests and generator room are read at
exactly the same original independent initial inputs. -/
theorem selected_generator_tests (old : PrefixInvariant V D ρ order) :
    let G := V.extend (E.readingSegment hs cut points)
    G.generatorRoom ρ order D ∧ G.GeneratorsAt (E.selectedCut hs cut points).endpoint ρ D := by
  let S := E.readingSegment hs cut points
  let Z := (E.selectedCut hs cut points).endpoint
  let G := V.extend S
  have scale := V.hitScale_selected_product hs cut points (ρ := ρ)
  have read : G.atStart ∘ Z.anchors.point = V.atStart ∘ E.anchors.point ∘ s := by
    funext a
    rw [Function.comp_apply,Segment.extend_atStart,Function.comp_apply,(E.readingSegment_maps hs cut points).1]
    rfl
  refine ⟨?_,?_⟩
  · intro γ mem
    obtain ⟨c,K,hc,hK,N,ev⟩ := old.2.2.1 γ mem
    refine ⟨c,K,hc,hK,N,?_⟩
    filter_upwards [hs.tendsto_atTop.eventually ev] with a ha
    dsimp only
    have eq := congrFun read a
    change G.atStart (Z.anchors.point a) = V.atStart (E.anchors.point (s a)) at eq
    rw [eq,scale]
    exact ha
  · have last := (old.2.2.2.1 V.changes.length le_rfl).2
    rw [V.stage_last] at last
    obtain ⟨tail,eq,paid⟩ := last
    refine ⟨Or.inl rfl,G.sameFlag,fun γ mem => ?_⟩
    have h := paid γ mem
    change Factors.moderate γ (fun a l => E.field.scale (V.hitAt E tail a) (Fin.cast eq l)) (V.hitScale ρ) at h
    rw [V.scale_at_suffix tail eq] at h
    change Factors.moderate γ (fun a l => Z.field.scale (G.hitAt Z (Or.inl rfl) a) (Fin.cast G.sameFlag l)) (G.hitScale ρ)
    rw [G.scale_at_suffix (Or.inl rfl) G.sameFlag,scale]
    obtain ⟨N,near⟩ := h
    refine ⟨N,?_⟩
    filter_upwards [hs.tendsto_atTop.eventually near] with a ha
    have eq := congrFun read a
    change G.atStart (Z.anchors.point a) = V.atStart (E.anchors.point (s a)) at eq
    rw [eq]
    exact ha

end Hilbert16.CleanRoom.Segment

#print axioms Hilbert16.CleanRoom.Segment.Completed.selected_product
#print axioms Hilbert16.CleanRoom.Segment.selected_generator_tests
