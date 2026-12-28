import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.ComparedReadings
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StableAdjustment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.HistoryKeepsSlices
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.RootReadingCut
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparedFree
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.NonstructuralStep
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReadingCompared
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # Exact initial readings before lifting the remaining changes, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,319–332,383–400`.  -/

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

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem comparedSel.on_readings (h : R.comparedSel fr V old after p proj time ρ pw budget γ)
    (calculus : Packages.FormulaPacketClosure source) (hits : C.Hits)
    (stored : V.StoredStart) (ordered : R.orderedThrough V 0)
    (valid : ∀ i c, V.changes[i]? = some c → V.validChange i c)
    (cutsX : X.history.chain.cutsKeepSlices) (cutsI : I.history.chain.cutsKeepSlices)
    (uncut : ∀ c ∈ V.changes, ¬ c.IsNarrow) :
    ∃ (s : ℕ → ℕ) (U : Set (Space E.n)) (W : Set (Space E.k)) (hs : StrictMono s)
      (cut : Stage.cuttable E.slots U W) (points : ∀ a, E.anchors.point (s a) ∈ productSet U W),
      let S := E.readingSegment hs cut points
      let B := V.extend S
      B.InitialReadings ∧ B.StoredStart ∧ R.orderedThrough B 0 ∧
      (∀ i c, B.changes[i]? = some c → B.validChange i c) ∧
      R.comparedSel fr B old after ⟨p.ordinary, p.count, p.base, p.free⟩ proj (time ∘ s) ρ pw budget γ ∧
      (E.selectedCut hs cut points).endpoint.history.chain.cutsKeepSlices ∧
      ∃ σ r : ℝ, 0 < σ ∧ 0 < r ∧ V.ReadsCut W σ r := by
  have unit := h.2.2.2.2.2.2.2.2.1
  have cutsE := V.earlier.cutsKeepSlices_uncut cutsI (V.uncut_of_changes uncut)
  obtain ⟨s, U, W, hs, cut, points, read, fixed, slices, rc⟩ :=
    V.reading_cut_root calculus cutsX cutsI cutsE (h.retained_free hits)
  have unit' : ∀ᶠ i in atTop, 0 ≤ (V.hitScale ρ ∘ s) i ∧ (V.hitScale ρ ∘ s) i ≤ 1 :=
    (hs.tendsto_atTop.eventually unit).mono fun _ hu => ⟨hu.1.le, hu.2⟩
  have small := fixed.of_fixed (pw := pw) unit'
    (smaller := frozenSlice (fun j => V.oldFree (fr j)) (E.anchors.point ∘ s)) (fun _ x hx j => by
      obtain ⟨l, hl⟩ := Endpoint.CoversRoot.covers (fr := fr) j
      have eq := (congrArg V.oldFree hl).trans (V.retained_original j)
      simpa only [eq] using hx l)
  let S := E.readingSegment hs cut points
  refine ⟨s, U, W, hs, cut, points,
    Endpoint.readingSegment_exact (X := X) (I := I) (E := E) (hs := hs) (cut := cut)
      (points := points) (V := V) (reads := read),
    stored.extend S, ordered.append_empty S rfl, V.extend_valid S valid ?_,
    h.selected_cut hs cut points small, slices, rc⟩
  intro i c hi
  have mem : c ∈ ([.select, .narrow U W] : List (Change E.m E.k)) := List.mem_of_getElem? hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> trivial

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedSel.on_readings
