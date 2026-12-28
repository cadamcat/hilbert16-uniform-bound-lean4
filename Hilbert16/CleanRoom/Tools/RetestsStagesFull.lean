import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ClosedPairsStepPairs
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.RetestsStagesSelect
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # A retest of the stages with quiet selections and cuts between its pairs

A start which retests the stages of a chart runs selections and product cuts in
front, then pairs the old operations in order with replayed ones. A closed start
of the strict form may hold further selections and cuts between its pairs: after
the last pair, and directly before an old operation which opens. The retest of
the stages is read in this form; a start without quiet stores whose pairing is
closed is such a retest.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:41–48,233–262,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A quiet operation which writes no name is a selection or a product cut. -/
theorem Retention.front_of_quiet {E D : Endpoint source} {p : Retention E D} {i : Instruction}
    (quiet : p.quietWithNames i) (none : i.writesSlot = none) : i.Front := by
  obtain ⟨q, _⟩ := quiet
  cases i <;> simp_all [Retention.quiet, Instruction.writesSlot, Instruction.Front]

/-- A pairing whose quiet positions are quiet in a second sense, read on the
positions of the new path, is a pairing in that sense. -/
theorem Retention.PairedPaths.mono_mem {α β : Type*} {R R' : α → β → Prop} {Q Q' : β → Prop}
    (pair : ∀ x y, R x y → R' x y) :
    ∀ {xs : List α} {ys : List β}, Retention.PairedPaths R Q xs ys → (∀ y ∈ ys, Q y → Q' y) →
      Retention.PairedPaths R' Q' xs ys
  | _, _, .nil, _ => .nil
  | _, _, .pair r rest, hq =>
      .pair (pair _ _ r) (Retention.PairedPaths.mono_mem pair rest fun y hy q => hq y (List.mem_cons_of_mem _ hy) q)
  | _, _, .quiet q rest, hq =>
      .quiet (hq _ List.mem_cons_self q)
        (Retention.PairedPaths.mono_mem pair rest fun y hy q => hq y (List.mem_cons_of_mem _ hy) q)

/-- The start `I` retests the chart `Z`: either it is `Z` itself, or after a
front run of selections and cuts the positions of `Z` are paired in order with
the following positions of `I` by their actual comparisons, with quiet
selections and cuts between the pairs. Its corrections keep the added inputs of
the anchors, and its first charts are compared at a chart of the front.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:41–48,233–262,383–401`. -/
def Segment.RetestsStagesFull {Z I V : Endpoint source} (B : Segment Z I V) : Prop :=
  (Z = I ∧ HEq B.retention (Retention.identity Z) ∧ B.clock = id) ∨
  ∃ skip : ℕ, (∀ y ∈ I.path.take skip, y.instruction.Front) ∧
    Retention.PairedPaths (B.retention.EmbeddedStepPlain B.clock) (fun y => y.instruction.Front)
      Z.path (I.path.drop skip) ∧
    B.CorrectionsKeepAdded ∧ B.retention.FrontWithin skip

/-- A retest with quiet selections between its pairs is one with quiet
selections and cuts. -/
theorem Segment.RetestsStagesSel.full {Z I V : Endpoint source} {B : Segment Z I V}
    (h : B.RetestsStagesSel) : B.RetestsStagesFull := by
  rcases h with same | ⟨skip, front, pairs, corrections, within⟩
  · exact .inl same
  · refine .inr ⟨skip, front, ?_, corrections, within⟩
    have h := pairs.map id id (R' := B.retention.EmbeddedStepPlain B.clock) (Q' := fun y => y.instruction.Front)
      (fun _ _ st => st) (fun y q => by simp only [id, q]; trivial)
    simpa only [List.map_id] using h

/-- A retest of the stages without quiet positions after its front run is one
with quiet selections and cuts. -/
theorem Segment.RetestsStagesPlain.full {Z I V : Endpoint source} {B : Segment Z I V}
    (h : B.RetestsStagesPlain) : B.RetestsStagesFull :=
  h.sel.full

/-- A start without quiet stores and without a correction of its own whose
pairing is closed at its stage, whose corrections keep the added inputs and
whose first charts are compared within its front run retests the stages of its
chart. -/
theorem Segment.retestsStagesFull_of_closed {Z I V : Endpoint source} {B : Segment Z I V}
    (here : B.retention.FrontStage B.clock)
    (pairs : Retention.ClosedPairs B.retention B.clock true true Z.path I.path)
    (quiet : B.retention.NoQuietStores) (corrections : B.CorrectionsKeepAdded)
    (plain : ∀ y ∈ I.path, y.instruction ≠ .adjust)
    (within : ∀ skip, (∀ y ∈ I.path.take skip, B.retention.quietWithNames y.instruction) →
      B.retention.FrontWithin skip) :
    B.RetestsStagesFull := by
  obtain ⟨skip, front', rest⟩ := pairs.front_split
  have front : ∀ y ∈ I.path.take skip, B.retention.quietWithNames y.instruction := fun y hy =>
    (front' y hy).resolve_right (plain y (List.mem_of_mem_take hy))
  have frontQ : ∀ y ∈ I.path.take skip, y.instruction.Front := fun y hy =>
    Retention.front_of_quiet (front y hy) (quiet y (List.mem_of_mem_take hy) (front y hy))
  refine .inr ⟨skip, frontQ, ?_, corrections, within skip front⟩
  exact rest.mono_mem (R' := B.retention.EmbeddedStepPlain B.clock) (Q' := fun y => y.instruction.Front)
    (fun _ _ st => st.embeddedStep here.1)
    (fun y hy q => Retention.front_of_quiet q (quiet y (List.mem_of_mem_drop hy) q))

#print axioms Retention.front_of_quiet
#print axioms Retention.PairedPaths.mono_mem
#print axioms Segment.RetestsStagesSel.full
#print axioms Segment.RetestsStagesPlain.full
#print axioms Segment.retestsStagesFull_of_closed

end Hilbert16.CleanRoom
