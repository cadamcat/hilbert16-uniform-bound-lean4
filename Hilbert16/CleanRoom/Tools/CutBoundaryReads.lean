import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundaryReads
import Hilbert16.CleanRoom.Tools.BoundedOutputCut
import Hilbert16.CleanRoom.Tools.ComposedLayout
import Hilbert16.CleanRoom.Tools.ExtendBoundaryReads
import Hilbert16.CleanRoom.Tools.StoredRecordReads
/-! # Bounded readings at the boundaries of a calculation followed by a reading cut

A selection of the anchors keeps the slots and the chart and reads the anchors
along a subsequence. A formula admissible along the anchors is admissible along
the subsequence, and a value bounded near the base along the anchors is bounded
along the subsequence; with the formula closure its packet after the selection
is formed and positive. So every bounded output of a calculation is a bounded
output at the selection, and after the product cut by the reading cut. A
calculation which reads its added ordinary inputs boundedly at each boundary
does so also when followed by the reading cut. A prefix invariant gives these
readings at each boundary.
Source: `04-calculus.tex:223–241,561–615`, `05-elimination.tex:84–98,383–400,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Segment

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A bounded output of a calculation is a bounded output after a selection of
the anchors of its final chart. -/
theorem boundedOutput_after_select (calculus : Packages.FormulaPacketClosure source)
    {X Y I E : Endpoint source} (C : Segment X I E) {s : ℕ → ℕ} (hs : StrictMono s)
    (B : Segment Y I (E.history.subsequence s hs).endpoint) {i : Fin (I.n + I.k)}
    (h : C.boundedOutput i) : B.boundedOutput i := by
  obtain ⟨f, adm, kind, read⟩ := h
  let Z := (E.history.subsequence s hs).endpoint
  have input : B.atStart = C.atStart := by
    have e := Endpoint.inputAt_trans C.earlier (E.history.subsequence_earlier s hs)
    change I.inputAt Z (C.earlier.trans (E.history.subsequence_earlier s hs)) = C.atStart
    have ide : E.inputAt (E.history.subsequence s hs).endpoint (E.history.subsequence_earlier s hs) = id :=
      E.history.subsequence_inputAt s hs _
    rw [e, ide]
    rfl
  have adm' : Stage.wellFormed Z.slots Z.anchors f :=
    PacketFormula.Admissible.comp hs.tendsto_atTop f adm
  refine ⟨f, adm', ?_, ?_⟩
  · rcases kind with ⟨j, rfl⟩ | ⟨ok, pos⟩
    · exact Or.inl ⟨j, rfl⟩
    · obtain ⟨ok₀, result₀, _⟩ := (calculus.1 E).1 f adm
      have bounded := Result.boundedNear_of_positive result₀ pos
      have bounded' : PacketFormula.BoundedNear Z.anchors.point Z.b (Z.history.value f) :=
        bounded.comp hs.tendsto_atTop
      obtain ⟨ok', result', _⟩ := (calculus.1 Z).1 f adm'
      exact Or.inr ⟨ok', result'.2.2.2 bounded'⟩
  · intro x hx
    rw [input]
    exact read x hx

/-- A calculation which reads its added ordinary inputs boundedly at each
boundary does so also when followed by a reading cut of its final chart. -/
theorem BoundaryReads.readingCut (calculus : Packages.FormulaPacketClosure source)
    {X I E : Endpoint source} {C : Segment X I E} (reads : C.BoundaryReads)
    {t : ℕ → ℕ} (ht : StrictMono t) {U : Set (Space E.n)} {W : Set (Space E.k)}
    (cut : Stage.cuttable E.slots U W) (points : ∀ a, E.anchors.point (t a) ∈ productSet U W) :
    (C.extend (E.readingSegment ht cut points)).BoundaryReads := by
  intro j hj i fresh
  change Fin.castAdd I.k i ∉ range C.retention.position at fresh
  have len : (C.extend (E.readingSegment ht cut points)).changes.length = C.changes.length + 2 := by
    rw [Segment.extend_changes, List.length_append, List.length_map]
    rfl
  have whole : C.boundedOutput (Fin.castAdd I.k i) :=
    C.boundedOutput_of_last _ (reads C.changes.length le_rfl i fresh)
  rcases (by omega : j ≤ C.changes.length ∨ j = C.changes.length + 1 ∨ j = C.changes.length + 2)
    with early | rfl | rfl
  · exact (boundedOutput_stage_congr (C.extend_stage (E.readingSegment ht cut points) early) ((C.extend (E.readingSegment ht cut points)).atBoundary j)
      (C.atBoundary j) _).mpr (reads j early i fresh)
  · have stage₁ : (C.extend (E.readingSegment ht cut points)).stage (C.changes.length + 1) = (E.history.subsequence t ht).endpoint := by
      rw [C.extend_stage_tail (E.readingSegment ht cut points) 1]
      unfold Segment.stage
      have b₁ : (E.readingSegment ht cut points).boundary 1 = (E.history.subsequence t ht).endpoint.instructions.length := by
        unfold Segment.boundary
        rw [E.history.subsequence_instructions t ht, List.length_append]
        rfl
      rw [b₁]
      exact ((E.history.subsequence t ht).narrow_earlier U W cut points).atStep
    have key : ∀ (Z : Endpoint source) (hZ : Z = (E.history.subsequence t ht).endpoint)
        (B : Segment X I Z), B.boundedOutput (Fin.castAdd I.k i) := by
      intro Z hZ B
      subst hZ
      exact C.boundedOutput_after_select calculus ht B whole
    exact key _ stage₁ _
  · have stage₂ : (C.extend (E.readingSegment ht cut points)).stage (C.changes.length + 2) = (E.selectedCut ht cut points).endpoint := by
      rw [← len]
      exact (C.extend (E.readingSegment ht cut points)).stage_last
    exact (boundedOutput_stage_congr stage₂ ((C.extend (E.readingSegment ht cut points)).atBoundary _) (C.extend (E.readingSegment ht cut points)) _).mpr
      (C.boundedOutput_readingCut calculus ht cut points whole)

end Segment

/-- A calculation with its prefix invariant reads every added ordinary input
of its start boundedly at each boundary. -/
theorem PrefixInvariant.boundaryReads {X I E : Endpoint source} {C : Segment X I E} {D : PrefixData I}
    {ρ : ℕ → ℝ} {order : ℕ} (inv : PrefixInvariant C D ρ order)
    (fixed : ∀ᶠ a in atTop, ∀ i,
      C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
        X.anchors.point (C.index a) (Fin.natAdd X.n i)) :
    C.BoundaryReads :=
  fun _ hj i added => C.boundary_read_of_invariant inv fixed hj i added

#print axioms Segment.boundedOutput_after_select
#print axioms Segment.BoundaryReads.readingCut
#print axioms PrefixInvariant.boundaryReads

end Hilbert16.CleanRoom
