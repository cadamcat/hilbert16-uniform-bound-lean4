import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.ComparedFree
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingCompared
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.RootReadingCut
import Hilbert16.CleanRoom.TrackedRegime
/-! # Exact initial readings before lifting the remaining changes

A selected restriction adds no structural step. It retains the
same comparison order, the same time correspondence after selection,
and the exact initial readings on the whole new product. The latter
then persist through every further map of the lifted chart.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,319–332,383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r budget pw cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {ρ : ℕ → ℝ} {time : ℕ → ℕ}
  {old : J.Earlier O} {after : O.Earlier D}
  {p : CommonInputs O E R.mode.fresh} {proj : CommonInputs J I 1}
  {γ : Fin cnt → Space O.m}

theorem orderedThrough.append_empty {t : ℕ} (prev : R.orderedThrough V t)
    (S : Segment E E Z) (empty : S.shape = []) : R.orderedThrough (V.extend S) t := by
  obtain ⟨keep, clock, depth, extra, perm, rest, pos, reorder, stores, changes, paired⟩ := prev
  refine ⟨keep, clock, depth, extra, perm,
    rest ++ S.changes.map (Change.cast V.sameFlag.symm V.sameFree.symm), pos, reorder, stores, ?_, ?_⟩
  · rw [V.extend_changes S, changes, List.append_assoc]
  · rw [List.filterMap_append, Change.filterMap_cast_empty _ _ empty, List.append_nil]
    exact paired

theorem compared.on_readings (h : R.compared V old after p proj time ρ pw budget γ)
    (calculus : Packages.FormulaPacketClosure source) (hits : C.Hits)
    (stored : V.StoredStart) (ordered : R.orderedThrough V 0)
    (valid : ∀ i c, V.changes[i]? = some c → V.validChange i c) :
    ∃ (s : ℕ → ℕ) (U : Set (Space E.n)) (W : Set (Space E.k)) (hs : StrictMono s)
      (cut : Stage.cuttable E.slots U W) (points : ∀ a, E.anchors.point (s a) ∈ productSet U W),
      let S := E.readingSegment hs cut points
      let B := V.extend S
      B.InitialReadings ∧ B.StoredStart ∧ R.orderedThrough B 0 ∧
      (∀ i c, B.changes[i]? = some c → B.validChange i c) ∧
      R.compared B old after ⟨p.ordinary, p.count, p.base, p.free⟩ proj (time ∘ s) ρ pw budget γ ∧
      (X.history.chain.cutsKeepSlices → I.history.chain.cutsKeepSlices →
        E.history.chain.cutsKeepSlices →
        (E.selectedCut hs cut points).endpoint.history.chain.cutsKeepSlices) ∧
      ∃ σ r : ℝ, 0 < σ ∧ 0 < r ∧ V.ReadsCut W σ r := by
  have row := h
  obtain ⟨_, _, _, _, _, _, _, _, unit, slots, _⟩ := row
  obtain ⟨_, _, _, room, _⟩ := slots
  obtain ⟨s, U, W, hs, cut, points, read, small, cutSlices, rc⟩ :=
    V.reading_cut_keeps_slices calculus (h.retained_free hits) room unit
  let S := E.readingSegment hs cut points
  refine ⟨s, U, W, hs, cut, points,
    Endpoint.readingSegment_exact (X := X) (I := I) (E := E) (hs := hs) (cut := cut)
      (points := points) (V := V) (reads := read),
    stored.extend S, ordered.append_empty S rfl, V.extend_valid S valid ?_,
    h.selected_cut hs cut points small, cutSlices, rc⟩
  intro i c hi
  have mem : c ∈ ([.select, .narrow U W] : List (Change E.m E.k)) := List.mem_of_getElem? hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> trivial

#print axioms orderedThrough.append_empty
#print axioms compared.on_readings

end Hilbert16.CleanRoom.LiftRequest
