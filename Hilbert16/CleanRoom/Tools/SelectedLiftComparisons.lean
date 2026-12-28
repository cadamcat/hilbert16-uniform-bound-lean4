import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.ChronologicalOpening
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedPositions
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.SelectedComparisonReceipts
import Hilbert16.CleanRoom.Tools.SelectedFinalComparison
import Hilbert16.CleanRoom.TubeComparison
import Hilbert16.Retest.PrefixSupport
/-! # The entire chronological comparison on the final product

The concluding product restriction retains the prescribed
chronological chain. Earlier regular equation comparisons stay at
the same positions and their trial tubes are reindexed on the new
clock. The final comparison is restricted to the common retained
power room. Source: `05-elimination.tex:319–332,439–493,528–573,653–673,943–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {V : Segment X I E}
  {ρ : ℕ → ℝ} {N trial : ℕ → ℕ}
  {s : ℕ → ℕ} (hs : StrictMono s) {O : Set (Space E.n)} {F₀ : Set (Space E.k)}
  (cut : Stage.cuttable E.slots O F₀) (points : ∀ a, E.anchors.point (s a) ∈ productSet O F₀)

/-- The last selection and product restriction extend the quiet
tail of the chronological lift. -/
theorem Chronological.selected_product (h : R.Chronological V) :
    R.Chronological (V.extend (E.readingSegment hs cut points)) := by
  let S := E.readingSegment hs cut points
  let letters := S.changes.map (Change.cast V.sameFlag.symm V.sameFree.symm)
  obtain ⟨ret,clock,depth,extra,perm,rest,positive,steps,only,reorder,lifted⟩ := h
  refine ⟨ret,clock,depth,extra,perm,rest++letters,positive,?_,only,reorder,?_⟩
  · rw [V.extend_changes,steps]
    simp only [letters,List.append_assoc,List.cons_append]
    rfl
  · have empty := Change.filterMap_cast_empty V.sameFlag.symm V.sameFree.symm (show S.shape=[] from rfl)
    rw [List.filterMap_append,show letters.filterMap Change.shape=[] from empty,List.append_nil]
    exact lifted

set_option backward.isDefEq.respectTransparency false in
/-- Each paired comparison and regular trial is retained on the
selected product. The common room of the final comparison
continues to have its already fixed power exponent. -/
theorem Comparisons.selected_product (h : R.Comparisons V ρ N trial order accuracy)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ V.hitScale ρ i)
    (keepRoom : RoomIn E.anchors.point (V.hitScale ρ) (N C.shape.length) (frozenSlice V.oldFree E.anchors.point)
      E.field.core.realDomain → RoomIn E.anchors.point (V.hitScale ρ) (N C.shape.length)
        (frozenSlice V.oldFree E.anchors.point) (productSet O F₀)) :
    R.Comparisons (V.extend (E.readingSegment hs cut points)) ρ N trial order accuracy := by
  let S := E.readingSegment hs cut points
  have shape := V.extend_shape_empty (S := S) rfl
  obtain ⟨chron,last,each⟩ := h
  refine ⟨chron.selected_product hs cut points,last.final_selected_product hs cut points nonneg keepRoom,?_⟩
  intro i hi c hc active
  obtain ⟨j,hj,offset,target,pre,post,equations⟩ := each i hi c hc active
  obtain ⟨lt,index,before,after,letter⟩ := Segment.selected_position hj S
  refine ⟨j,lt,?_,?_,?_,?_,?_⟩
  · rwa [index,shape]
  · rwa [letter]
  · rw [before]
    exact pre.selected_product hs cut points
  · rw [after]
    exact post.selected_product hs cut points
  · intro l q d b v idx old
    obtain ⟨l',d',b',idx',entry,cmp⟩ := equations l q d b v idx old
    obtain ⟨mem,stage⟩ := Segment.selected_instruction S hj entry
    refine ⟨l',d',b',idx',mem,?_⟩
    rw [stage]
    exact cmp.selected_product hs cut points

set_option backward.isDefEq.respectTransparency false in
/-- Every pair of earlier trial tubes tests the same differentiated
equations at the selected images of the final hit. -/
theorem Tubes.selected_product (h : R.Tubes V ρ N trial order accuracy) :
    R.Tubes (V.extend (E.readingSegment hs cut points)) ρ N trial order accuracy := by
  let S := E.readingSegment hs cut points
  have shape := V.extend_shape_empty (S := S) rfl
  intro i hi c hc active l q d b v idx old
  obtain ⟨j,hj,offset,target,l',d',b',idx',entry,cmp⟩ := h i hi c hc active l q d b v idx old
  obtain ⟨lt,index,_,after,letter⟩ := Segment.selected_position hj S
  obtain ⟨mem,stage⟩ := Segment.selected_instruction S hj entry
  refine ⟨j,lt,?_,?_,l',d',b',idx',mem,?_⟩
  · rwa [index,shape]
  · rwa [letter]
  · rw [stage,after]
    exact cmp.selected_product hs cut points

#print axioms Comparisons.selected_product
#print axioms Tubes.selected_product

end Hilbert16.CleanRoom.LiftRequest
