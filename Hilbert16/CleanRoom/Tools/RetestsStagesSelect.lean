import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # A retest of the stages with quiet selections between its pairs

A start which retests the stages of a chart may cut and select in its front
run, and may select its anchors again between two replayed operations: a
replayed correction selects before it corrects, and a selection of the anchors
commutes with the comparison. Its other quiet operations, the cuts, stand in
the front run. The retest of the stages is read in this form: after the front
run, the old operations are paired in order with replayed ones, with quiet
selections between them.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,383–401,654–656,785–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A pairing in order is a pairing in order with any quiet positions. -/
theorem Retention.PairedPaths.of_forall₂ {α β : Type*} {R : α → β → Prop} {Q : β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → Retention.PairedPaths R Q xs ys
  | _, _, .nil => .nil
  | _, _, .cons h rest => .pair h (Retention.PairedPaths.of_forall₂ rest)

/-- The quiet operations of a start after its front run are selections: its
cuts stand in the front run, and the old operations are paired in order with
the new ones after it, each pair through a closed stage comparison with the
same number of names. -/
def Retention.CutsInFront {X D : Endpoint source} (p : Retention X D) (s : ℕ → ℕ) : Prop :=
  ∃ skip : ℕ, (∀ y ∈ D.path.take skip, y.instruction.Front) ∧
    Retention.PairedPaths (p.StepPair s) (fun y => y.instruction = .select) X.path (D.path.drop skip)

/-- A pair through a closed stage comparison is an embedded step of a start on
its stage: the comparison along the admitted free regimes holds near the anchors. -/
theorem Retention.StepPair.embeddedStep {E D : Endpoint source} {p : Retention E D} {s : ℕ → ℕ}
    (same : p.SameStage s) {x : Position source (E.n+E.k)} {y : Position source (D.n+D.k)}
    (h : p.StepPair s x y) : p.EmbeddedStepPlain s x y := by
  obtain ⟨g, t, closed, _, ⟨gsame, ins, st, slots, absorb, clock, maps, _⟩, _⟩ := h
  refine ⟨g, t, gsame, ins, st, slots, absorb, clock, ?_, closed⟩
  have free : ∀ᶠ a in atTop, p.FreeAdmitted (D.anchors.point a) := by
    filter_upwards [same.2.1] with a ha
    unfold Retention.FreeAdmitted
    rw [ha]
    exact ((E.field.core.real_domain_product _).mp (E.anchors.admissible _)).2
  filter_upwards [maps D.anchors, free] with a hm hf
  exact hm hf

/-- The start `I` retests the chart `Z`: either it is `Z` itself, or after a
front run of selections and cuts the positions of `Z` are paired in order
with the following positions of `I` by their actual comparisons, with quiet
selections between the pairs. Its corrections keep the added inputs of the
anchors, and its first charts are compared at a chart of the front.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:41–48,233–262,383–401`. -/
def Segment.RetestsStagesSel {Z I V : Endpoint source} (B : Segment Z I V) : Prop :=
  (Z = I ∧ HEq B.retention (Retention.identity Z) ∧ B.clock = id) ∨
  ∃ skip : ℕ, (∀ y ∈ I.path.take skip, y.instruction.Front) ∧
    Retention.PairedPaths (B.retention.EmbeddedStepPlain B.clock) (fun y => y.instruction = .select)
      Z.path (I.path.drop skip) ∧
    B.CorrectionsKeepAdded ∧ B.retention.FrontWithin skip

/-- A retest of the stages without quiet positions after its front selections
is one with quiet selections. -/
theorem Segment.RetestsStagesPlain.sel {Z I V : Endpoint source} {B : Segment Z I V} (h : B.RetestsStagesPlain) :
    B.RetestsStagesSel := by
  rcases h with same | ⟨skip, front, whole, corrections, within⟩
  · exact .inl same
  · refine .inr ⟨skip, fun y hy => ?_, .of_forall₂ whole, corrections, within⟩
    rw [front y hy]
    trivial

/-- A start on the stage of its clock whose cuts stand in its front run, whose
corrections keep the added inputs and whose first charts are compared within
its front run retests the stages of its chart with quiet selections. -/
theorem Retention.CutsInFront.retestsStagesSel {Z I V : Endpoint source} {B : Segment Z I V}
    (same : B.retention.SameStage B.clock) {skip : ℕ}
    (front : ∀ y ∈ I.path.take skip, y.instruction.Front)
    (pairs : Retention.PairedPaths (B.retention.StepPair B.clock) (fun y => y.instruction = .select)
      Z.path (I.path.drop skip))
    (corrections : B.CorrectionsKeepAdded) (within : B.retention.FrontWithin skip) :
    B.RetestsStagesSel := by
  refine .inr ⟨skip, front, ?_, corrections, within⟩
  have h := pairs.map id id (R' := B.retention.EmbeddedStepPlain B.clock) (Q' := fun y => y.instruction = .select)
    (fun _ _ st => st.embeddedStep same) (fun _ q => q)
  simpa only [List.map_id] using h

#print axioms Retention.PairedPaths.of_forall₂
#print axioms Retention.StepPair.embeddedStep
#print axioms Segment.RetestsStagesPlain.sel
#print axioms Retention.CutsInFront.retestsStagesSel

end Hilbert16.CleanRoom
