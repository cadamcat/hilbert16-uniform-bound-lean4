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
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontCore
import Hilbert16.CleanRoom.Tools.ClosedFrontIdentity
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestsStagesFront
import Hilbert16.CleanRoom.Tools.RetestsStagesFull
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # The stages of a closed start whose quiet cuts stand in front

A closed start of the strict form whose quiet cuts stand in its front run
pairs the old operations in order with new ones: after its front run every
quiet new operation is quiet and no cut, and each pair passes through a
closed stage comparison of the same form, with the same number of names.
Without quiet stores the quiet operations after the front run are
selections, and the pairs are embedded steps of the start on its stage: the
start retests the stages of its chart with quiet selections between its pairs.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:41–48,233–262,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- One old operation paired with a new one through a closed stage comparison
whose quiet cuts stand in front, with the same number of names. -/
def StepPairFront {X D : Endpoint source} (p : Retention X D) (s : ℕ → ℕ)
    (x : Position source (X.n+X.k)) (y : Position source (D.n+D.k)) : Prop :=
  ∃ (g : Retention x.before y.before) (t : ℕ → ℕ), g.ClosedFront t ∧ g.FrontRoom ∧
    p.StepVia s x y g t ∧ x.before.d = y.before.d

/-- After its front run, a strict closed pairing with quiet cuts in front pairs
its operations through closed stage comparisons of the same form, with quiet
new operations between which are no cuts. -/
theorem ClosedPairsFront.stepPairs_late {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {last : Bool} :
    {xs : List (Position source (X.n+X.k))} → {ys : List (Position source (D.n+D.k))} →
    ClosedPairsFront p s false last xs ys →
      PairedPaths (p.StepPairFront s) (fun y => p.quietWithNames y.instruction ∧ ¬ y.instruction.IsCut) xs ys
  | _, _, .nil => .nil
  | _, _, .pair g t closed room _ _ step names rest =>
      .pair ⟨g, t, closed, room, step, names rfl⟩ (ClosedPairsFront.stepPairs_late rest)
  | _, _, .quiet extra _ inFront rest =>
      .quiet ⟨extra, fun cut => Bool.false_ne_true (inFront cut)⟩ (ClosedPairsFront.stepPairs_late rest)

/-- A strict closed pairing with quiet cuts in front, read from its front: a
front run of quiet new operations and corrections, then the pairing through
closed stage comparisons of the same form, with quiet new operations between
which are no cuts. -/
theorem ClosedPairsFront.front_split {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {last : Bool} :
    {xs : List (Position source (X.n+X.k))} → {ys : List (Position source (D.n+D.k))} →
    ClosedPairsFront p s true last xs ys →
      ∃ skip : ℕ, (∀ y ∈ ys.take skip, p.quietWithNames y.instruction ∨ y.instruction = .adjust) ∧
        PairedPaths (p.StepPairFront s) (fun y => p.quietWithNames y.instruction ∧ ¬ y.instruction.IsCut)
          xs (ys.drop skip)
  | _, _, .nil => ⟨0, by simp, .nil⟩
  | _, _, .pair g t closed room _ _ step names rest =>
      ⟨0, by simp, by simpa using
        (PairedPaths.pair ⟨g, t, closed, room, step, names rfl⟩ (ClosedPairsFront.stepPairs_late rest) :
          PairedPaths (p.StepPairFront s) (fun y => p.quietWithNames y.instruction ∧ ¬ y.instruction.IsCut) _ _)⟩
  | _, _, .quiet extra _ _ rest => by
      obtain ⟨skip, front, pairs⟩ := ClosedPairsFront.front_split rest
      refine ⟨skip + 1, fun y hy => ?_, by simpa using pairs⟩
      rw [List.take_succ_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact .inl extra
      · exact front y hy
  | _, _, .frontAdjust correction rest => by
      obtain ⟨skip, front, pairs⟩ := ClosedPairsFront.front_split rest
      refine ⟨skip + 1, fun y hy => ?_, by simpa using pairs⟩
      rw [List.take_succ_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact .inr correction
      · exact front y hy

/-- A pair through a closed stage comparison with quiet cuts in front is an
embedded step of a start on its stage. -/
theorem StepPairFront.embeddedStep {E D : Endpoint source} {p : Retention E D} {s : ℕ → ℕ}
    (same : p.SameStage s) {x : Position source (E.n+E.k)} {y : Position source (D.n+D.k)}
    (h : p.StepPairFront s x y) : p.EmbeddedStep s x y := by
  obtain ⟨g, t, closed, _, ⟨gsame, ins, st, slots, absorb, clock, maps, _⟩, _⟩ := h
  refine ⟨g, t, gsame, ins, st, slots, absorb, clock, ?_, closed⟩
  have free : ∀ᶠ a in atTop, p.FreeAdmitted (D.anchors.point a) := by
    filter_upwards [same.2.1] with a ha
    unfold Retention.FreeAdmitted
    rw [ha]
    exact ((E.field.core.real_domain_product _).mp (E.anchors.admissible _)).2
  filter_upwards [maps D.anchors, free] with a hm hf
  exact hm hf

/-- A quiet operation which writes no name and is no cut is a selection. -/
theorem select_of_quiet {E D : Endpoint source} {p : Retention E D} {i : Instruction}
    (quiet : p.quietWithNames i) (none : i.writesSlot = none) (notCut : ¬ i.IsCut) : i = .select := by
  have front := Retention.front_of_quiet quiet none
  cases i <;> first | rfl | exact (notCut trivial).elim | exact front.elim

/-- A strict closed start with quiet cuts in front and without quiet stores
pairs the operations of its chart, after a front run of selections, cuts and
corrections, with those of its end by embedded steps whose comparisons have
their quiet cuts in front, with quiet selections between the pairs. -/
theorem ClosedPairsFront.stages {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (here : p.FrontStage s) (pairs : ClosedPairsFront p s true true X.path D.path)
    (quiet : p.NoQuietStores) :
    ∃ skip : ℕ, (∀ y ∈ D.path.take skip, p.quietWithNames y.instruction ∨ y.instruction = .adjust) ∧
      (∀ y ∈ D.path.take skip, y.instruction.Front ∨ y.instruction = .adjust) ∧
      PairedPaths (p.EmbeddedStep s) (fun y => y.instruction = .select) X.path (D.path.drop skip) := by
  obtain ⟨skip, front, rest⟩ := pairs.front_split
  refine ⟨skip, front, fun y hy => (front y hy).imp (fun q => Retention.front_of_quiet q
    (quiet y (List.mem_of_mem_take hy) q)) id, ?_⟩
  exact rest.mono_mem (R' := p.EmbeddedStep s) (Q' := fun y => y.instruction = .select)
    (fun _ _ st => st.embeddedStep here.1)
    (fun y hy q => select_of_quiet q.1 (quiet y (List.mem_of_mem_drop hy) q.1) q.2)

#print axioms ClosedPairsFront.stepPairs_late
#print axioms ClosedPairsFront.front_split
#print axioms StepPairFront.embeddedStep
#print axioms select_of_quiet
#print axioms ClosedPairsFront.stages

/-- The unchanged comparison keeps the added inputs at every correction: it
adds none. -/
theorem identity_correctionsKeepAdded (X : Endpoint source) : (Retention.identity X).CorrectionsKeepAdded := by
  intro c _ a
  refine ⟨fun l _ _ h => absurd h (by omega), fun j _ _ hj => ?_⟩
  have hk : (X.atStep c).k = X.k := (X.atStep_counts c).2
  exact (hj ⟨j.val, hk ▸ j.isLt⟩ rfl).elim

#print axioms identity_correctionsKeepAdded

end Hilbert16.CleanRoom.Retention

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The start `I` retests the chart `Z` in the closed form: either it is `Z`
itself, or after a front run of selections and product cuts the positions of
`Z` are paired in order with the following positions of `I`, with quiet
selections between the pairs, each pair through a closed comparison whose
quiet cuts stand in front (`Retention.EmbeddedStep`). Its corrections keep the
added inputs of the anchors, and its first charts are compared at a chart of
the front. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:41–48,233–262,383–401`. -/
def Segment.RetestsStagesClosed {Z I V : Endpoint source} (B : Segment Z I V) : Prop :=
  (Z = I ∧ HEq B.retention (Retention.identity Z) ∧ B.clock = id) ∨
  ∃ skip : ℕ, (∀ y ∈ I.path.take skip, y.instruction.Front ∨ y.instruction = .adjust) ∧
    Retention.PairedPaths (B.retention.EmbeddedStep B.clock) (fun y => y.instruction = .select)
      Z.path (I.path.drop skip) ∧
    B.CorrectionsKeepAdded ∧ B.retention.FirstCompared

/-- A block whose start is a strict closed start with quiet cuts in front and
without quiet stores, and whose corrections keep the added inputs, retests the
stages of its chart in the closed form. -/
theorem Segment.retestsStagesClosed_of_closedFront {Z I V : Endpoint source} (B : Segment Z I V)
    (closed : B.retention.ClosedFront B.clock) (quiet : B.retention.NoQuietStores)
    (corrections : B.CorrectionsKeepAdded) : B.RetestsStagesClosed := by
  obtain ⟨here, pairs⟩ := closed.frontStage_pairs
  obtain ⟨skip, _, front, pp⟩ := pairs.stages here quiet
  obtain ⟨Q, g, hQ, hg, ins, _⟩ := here.2.2.2.2.1
  exact .inr ⟨skip, front, pp, corrections, Q, g, hQ, hg, ins⟩

/-- The corrections of a retest of the stages in the closed form keep the added
inputs. -/
theorem Segment.RetestsStagesClosed.corrections {Z I V : Endpoint source} {B : Segment Z I V}
    (h : B.RetestsStagesClosed) : B.CorrectionsKeepAdded := by
  rcases h with ⟨rfl, hid, _⟩ | ⟨_, _, _, corrections, _⟩
  · have hB : B.retention = Retention.identity Z := eq_of_heq hid
    unfold Segment.CorrectionsKeepAdded
    rw [hB]
    exact Retention.identity_correctionsKeepAdded Z
  · exact corrections

#print axioms Segment.retestsStagesClosed_of_closedFront
#print axioms Segment.RetestsStagesClosed.corrections

end Hilbert16.CleanRoom
