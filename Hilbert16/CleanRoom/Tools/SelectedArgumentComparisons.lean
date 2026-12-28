import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallDepth
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Consumers
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OperandPositions
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.RecordedGerms
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedPositions
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ExtendedPrefixIntervals
import Hilbert16.CleanRoom.Tools.SelectedComparisonReceipts
import Hilbert16.CleanRoom.Tools.SelectedOperandOccurrences
import Hilbert16.CleanRoom.Tools.SelectedOperandTransport
import Hilbert16.Retest.PrefixSupport
/-! # The complete argument comparison on the final product

All the actual stored formulas, analytic arguments, relative widths
and monomial corrections remain matched at their earlier positions.
The final selection reindexes the power estimates and leaves the
ordinary tests of the regular equations unchanged.
Source: `05-elimination.tex:264–332,439–493,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {V : Segment X I E}
  {ρ : ℕ → ℝ} {N : ℕ → ℕ}
  {s : ℕ → ℕ} (hs : StrictMono s) {O : Set (Space E.n)} {F₀ : Set (Space E.k)}
  (cut : Stage.cuttable E.slots O F₀) (points : ∀ a, E.anchors.point (s a) ∈ productSet O F₀)

set_option backward.isDefEq.respectTransparency false in
/-- Each operand assignment persists at its actual retained store
or equation position. -/
theorem operands.selected_product (h : R.operands V ρ N order accuracy) :
    R.operands (V.extend (E.readingSegment hs cut points)) ρ N order accuracy := by
  let S := E.readingSegment hs cut points
  have shape := V.extend_shape_empty (S := S) rfl
  obtain ⟨slot,mono,start,each⟩ := h
  refine ⟨slot,mono,start,?_⟩
  intro i hi q hq
  obtain ⟨stores,solves⟩ := each i hi q hq
  refine ⟨?_,?_⟩
  · intro f read
    obtain ⟨pos,mem,size,g,proj,write,keep,⟨operand⟩⟩ := stores f read
    refine ⟨S.earlier.extendPosition pos,?_,size,g,proj,write,keep,⟨operand.selected_product hs cut points⟩⟩
    rw [shape]
    exact V.interval_prefix_mem S mem
  · intro l d t b v idx solve
    obtain ⟨pos,mem,l',d',b',idx',read,assigned⟩ := solves l d t b v idx solve
    refine ⟨S.earlier.extendPosition pos,?_,l',d',b',idx',read,assigned⟩
    rw [shape]
    exact V.interval_prefix_mem S mem

set_option backward.isDefEq.respectTransparency false in
theorem compareCalls.selected_product (calculus : Packages.FormulaPacketClosure source)
    (h : R.compareCalls V ρ N order accuracy) :
    R.compareCalls (V.extend (E.readingSegment hs cut points)) ρ N order accuracy := by
  let S := E.readingSegment hs cut points
  let G := V.extend S
  have shape := V.extend_shape_empty (S := S) rfl
  refine ⟨fun a t ht => (G.admitted_sites_of_calculus calculus a t ht).2,?_⟩
  intro i hi
  obtain ⟨targets,sub,paired⟩ := h.2 i hi
  let trans := fun p : Position source (E.n+E.k) × AnalyticSite source => (S.earlier.extendPosition p.1,p.2)
  refine ⟨targets.map trans,?_,?_⟩
  · rw [shape]
    exact (sub.map trans).trans (V.occurrences_extend_prefix S _)
  · apply List.forall₂_map_right_iff.mpr
    apply List.Forall₂.imp _ paired
    intro a b hb
    exact ⟨hb.1.extend_empty V S rfl,hb.2.selected_product hs cut points⟩

set_option backward.isDefEq.respectTransparency false in
theorem relativeWidths.selected_product (h : R.relativeWidths V ρ N order accuracy) :
    R.relativeWidths (V.extend (E.readingSegment hs cut points)) ρ N order accuracy := by
  let S := E.readingSegment hs cut points
  have shape := V.extend_shape_empty (S := S) rfl
  intro i hi c hc _ γ unit factor
  obtain ⟨j,hj,offset,d,hd,p,ν,mult,retain,same,active,rel⟩ := h i hi c hc γ unit factor
  obtain ⟨lt,index,stage,_,get⟩ := Segment.selected_position hj S
  refine ⟨j,lt,?_,d,get.trans hd,?_⟩
  · rwa [index,shape]
  · rw [stage]
    exact ⟨p,ν,mult,retain,same,active,rel.selected_product hs cut points⟩

set_option backward.isDefEq.respectTransparency false in
theorem relativeDivisors.selected_product (h : R.relativeDivisors V ρ N order accuracy) :
    R.relativeDivisors (V.extend (E.readingSegment hs cut points)) ρ N order accuracy := by
  let S := E.readingSegment hs cut points
  have shape := V.extend_shape_empty (S := S) rfl
  intro i hi q hq _ f store γ mem neg
  obtain ⟨pos,hpos,g,unit,p,ν,write,reads,retain,same,uses,good,rel⟩ := h i hi q hq f store γ mem neg
  refine ⟨S.earlier.extendPosition pos,?_,g,unit,p,ν,write,reads.extend_empty V S rfl,retain,same,uses,good,
    rel.selected_product hs cut points⟩
  rw [shape]
  exact V.interval_prefix_mem S hpos

set_option backward.isDefEq.respectTransparency false in
/-- The selected product retains every clause of the actual
differentiated argument comparison. -/
theorem argumentComparisons.selected_product (calculus : Packages.FormulaPacketClosure source)
    (h : R.argumentComparisons V ρ N order accuracy) :
    R.argumentComparisons (V.extend (E.readingSegment hs cut points)) ρ N order accuracy := by
  let S := E.readingSegment hs cut points
  have shape := V.extend_shape_empty (S := S) rfl
  obtain ⟨stores,calls,widths,divisors,eqs⟩ := h
  refine ⟨stores.selected_product hs cut points,calls.selected_product hs cut points calculus,widths.selected_product hs cut points,
    divisors.selected_product hs cut points,?_⟩
  intro i hi c hc active l q d b v idx old
  obtain ⟨j,hj,offset,target,l',d',b',idx',entry,test⟩ := eqs i hi c hc active l q d b v idx old
  obtain ⟨lt,count,_,_,get⟩ := Segment.selected_position hj S
  obtain ⟨mem,stage⟩ := Segment.selected_instruction S hj entry
  refine ⟨j,lt,?_,?_,l',d',b',idx',mem,?_⟩
  · rwa [count,shape]
  · rwa [get]
  · rw [stage]
    exact test

#print axioms argumentComparisons.selected_product

end Hilbert16.CleanRoom.LiftRequest
