import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.MatchedThicknessSetup
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.StartRoomAlong
/-! # The coarse assertion on every admitted chart

The active flag additions and their reference records are chosen
first. For every later chart which replays this active chart on the
chosen clock, and every regular width comparable to the numerical
floor there, the bounds are fixed before the record accuracy and a
member exists at each accuracy. The universal quantifier over the
later charts is what a lift uses: its center is the zero section of
an ambient chart which has been built before the center recipe.
Source: `05-elimination.tex:233–239,636–673,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Two positive scales have comparable logarithms.
Source: `05-elimination.tex:593–605`. -/
def ComparableLogs (ρ δ : ℕ → ℝ) : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ a in atTop,
    c * |Real.log (δ a)| ≤ |Real.log (ρ a)| ∧ |Real.log (ρ a)| ≤ K * |Real.log (δ a)|

/-- The room of a chart contains power balls in every direction except the
original free inputs of `X`. Source: `05-elimination.tex:84–98,495–506`. -/
def StageWidth.hasRoom {J : Endpoint source} {q : ℕ} (w : StageWidth J) (free : Fin q → Fin J.k) : Prop :=
  ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
    (frozenSlice free J.anchors.point) J.field.core.realDomain

/-- One old position paired with one new position of a retest: the
comparison of the two charts before the operation has the insertion of the
retest, the operation is replayed, the old scalar names keep their positions
(a replayed store at the name of the old store), the clocks agree, the
actual input maps commute near the anchors, and the comparison before the
operation is a closed start of the strict form. -/
def Retention.EmbeddedStepPlain {E D : Endpoint source} (p : Retention E D) (sub : ℕ → ℕ)
    (old : Position source (E.n+E.k)) (new : Position source (D.n+D.k)) : Prop :=
  ∃ (g : Retention old.before new.before) (s : ℕ → ℕ), g.SameStage s ∧ p.sameInsertion g ∧
    g.step old.instruction new.instruction ∧
    (∀ i : Fin (old.before.d+1), ∃ j : Fin (E.d+1),
      j.val=i.val ∧ (p.slot j).val=(g.slot i).val) ∧
    (match old.instruction with
     | .absorb _ => ∃ j : Fin (E.d+1), j.val=old.before.d+1 ∧ (p.slot j).val=new.before.d+1
     | _ => True) ∧
    (∀ᶠ a in atTop, s (new.index a) = old.index (sub a)) ∧
    (∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D.anchors.point a),
      g.project (new.input x) = old.input (p.project x)) ∧
    g.Closed s

/-- The paired step of a retest of the stages: `Retention.EmbeddedStepPlain`
whose comparison before the operation is a closed start of the strict form
with its quiet cuts in the front run, at every pair. -/
def Retention.EmbeddedStep {E D : Endpoint source} (p : Retention E D) (sub : ℕ → ℕ)
    (old : Position source (E.n+E.k)) (new : Position source (D.n+D.k)) : Prop :=
  ∃ (g : Retention old.before new.before) (s : ℕ → ℕ), g.SameStage s ∧ p.sameInsertion g ∧
    g.step old.instruction new.instruction ∧
    (∀ i : Fin (old.before.d+1), ∃ j : Fin (E.d+1),
      j.val=i.val ∧ (p.slot j).val=(g.slot i).val) ∧
    (match old.instruction with
     | .absorb _ => ∃ j : Fin (E.d+1), j.val=old.before.d+1 ∧ (p.slot j).val=new.before.d+1
     | _ => True) ∧
    (∀ᶠ a in atTop, s (new.index a) = old.index (sub a)) ∧
    (∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D.anchors.point a),
      g.project (new.input x) = old.input (p.project x)) ∧
    g.ClosedFront s

/-- A paired step whose comparison has its quiet cuts in front is a paired step. -/
theorem Retention.EmbeddedStep.toPlain {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}
    {old : Position source (E.n+E.k)} {new : Position source (D.n+D.k)} (h : p.EmbeddedStep sub old new) :
    p.EmbeddedStepPlain sub old new := by
  obtain ⟨g, s, same, ins, st, slots, absorb, clock, maps, closed⟩ := h
  exact ⟨g, s, same, ins, st, slots, absorb, clock, maps, closed.toClosed⟩

/-- A correction of the start keeps the added inputs of its anchors: the
first block of ordinary inputs and the free inputs outside the old ones.
The additional passive inputs are held fixed in the comparisons, and a
correction corrects retained inputs only. Source: `04-calculus.tex:1131–1132`,
`05-elimination.tex:383–401,1009–1012`. -/
def Segment.CorrectionsKeepAdded {Z I V : Endpoint source} (B : Segment Z I V) : Prop :=
  B.retention.CorrectionsKeepAdded

/-- The first charts of a retest are compared at a chart which a front
run of selections and product cuts reaches from the first chart of the new
calculation within its first `skip` positions.
Source: `03-separation.tex:91–93`, `04-calculus.tex:1121–1125`. -/
def Retention.FrontWithin {X I : Endpoint source} (p : Retention X I) (skip : ℕ) : Prop :=
  ∃ (Q : Endpoint source) (g : Retention X.first Q), Q.FrontOf I ∧ Q.path.length ≤ skip ∧
    g.FrontMatch ∧ p.sameInsertion g

theorem Retention.FrontWithin.firstCompared {X I : Endpoint source} {p : Retention X I} {skip : ℕ}
    (h : p.FrontWithin skip) : p.FirstCompared := by
  obtain ⟨Q,g,front,_,cmp,ins⟩ := h
  exact ⟨Q,g,front,cmp,ins⟩

/-- The start `I` retests the chart `Z`: either it is `Z` itself, or,
after some quiet positions in front, the positions of `Z` are embedded in
order into the following positions of `I`. Each old position is paired
with the next new one by its actual comparison (`Retention.EmbeddedStepPlain`:
the same insertion, the replayed operation, the old scalar names, the clock
of the block and the actual input maps near the anchors). The positions in
front are selections, and the embedding ends with the last position of `I`:
a start has no operation after its retest. Its corrections keep the added
inputs of the anchors, and its first charts are compared at a chart of the
front. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:41–48,233–262,383–401`. -/
def Segment.RetestsStagesPlain {Z I V : Endpoint source} (B : Segment Z I V) : Prop :=
  (Z = I ∧ HEq B.retention (Retention.identity Z) ∧ B.clock = id) ∨
  ∃ skip : ℕ, (∀ y ∈ I.path.take skip, y.instruction = .select) ∧
    List.Forall₂ (B.retention.EmbeddedStepPlain B.clock) Z.path (I.path.drop skip) ∧ B.CorrectionsKeepAdded ∧
    B.retention.FrontWithin skip

/-- The start `I` retests the chart `Z`: either it is `Z` itself, or, after
some selections in front, the positions of `Z` are paired in order with the
following positions of `I`, each pair through a closed comparison whose quiet
cuts stand in front (`Retention.EmbeddedStep`). Its corrections keep the
added inputs of the anchors, and its first charts are compared at a chart of
the front. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:41–48,233–262,383–401`. -/
def Segment.RetestsStages {Z I V : Endpoint source} (B : Segment Z I V) : Prop :=
  (Z = I ∧ HEq B.retention (Retention.identity Z) ∧ B.clock = id) ∨
  ∃ skip : ℕ, (∀ y ∈ I.path.take skip, y.instruction = .select) ∧
    List.Forall₂ (B.retention.EmbeddedStep B.clock) Z.path (I.path.drop skip) ∧
    B.CorrectionsKeepAdded ∧ B.retention.FrontWithin skip

private theorem forall₂_concat {α β : Type*} {R : α → β → Prop} {x : α} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R (l₁ ++ [x]) l₂ → ∃ l₂' y, l₂ = l₂' ++ [y] ∧ R x y := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    simp only [List.nil_append] at h
    rcases h with _ | ⟨r, rest⟩
    cases rest
    exact ⟨[], _, rfl, r⟩
  | cons a l₁ ih =>
    intro l₂ h
    simp only [List.cons_append] at h
    rcases h with _ | ⟨_, rest⟩
    obtain ⟨l₂', y, rfl, r⟩ := ih rest
    exact ⟨_ :: l₂', y, rfl, r⟩

/-- A block which retests the stages of its chart ends its start with a
restriction whenever its chart ends with one: the last operation of the chart
is paired with the last of the start. -/
theorem Segment.RetestsStages.lastKind {Z I V : Endpoint source} {B : Segment Z I V}
    (h : B.RetestsStages) : B.retention.LastKind := by
  rcases h with ⟨rfl, _, _⟩ | ⟨skip, _, pairs, _, _⟩
  · intro l last
    exact ⟨l, last⟩
  · intro l last
    have hz : Z.path ≠ [] := by
      intro e
      simp [Endpoint.instructions, e] at last
    obtain ⟨xs, x, ex⟩ : ∃ xs x, Z.path = xs ++ [x] := ⟨_, _, (List.dropLast_append_getLast hz).symm⟩
    have hx : x.instruction = .restrict l := by
      rw [Endpoint.instructions, ex] at last
      simpa using last
    rw [ex] at pairs
    obtain ⟨ys, y, ey, g, _, _, _, st, _⟩ := forall₂_concat pairs
    obtain ⟨l', hl'⟩ := st.restrict_left hx
    refine ⟨l', ?_⟩
    have split : I.path = I.path.take skip ++ (ys ++ [y]) := by
      rw [← ey, List.take_append_drop]
    rw [Endpoint.instructions, split]
    simp [hl']

/-- A member may first store the unit of its width, when that unit is not
already a name: `front` such stores stand before its replay of the block, at
most one. Source: `05-elimination.tex:598–605`. -/
def Segment.WidthFront {X J E : Endpoint source} (C : Segment X J E) (w : StageWidth J) (front : ℕ) :
    Prop :=
  front = 0 ∨ (front = 1 ∧ (∀ i, w.unit ≠ .base i) ∧
    ∃ c, C.changes[0]? = some c ∧ c.instructions = [.absorb w.unit])

/-- The deferred-floor assertion for every admitted chart.
Source: `05-elimination.tex:636–673`.

Reading of the clauses (`05-elimination.tex:593–605,636–673`):
* "active flag additions and their reference records can be chosen
  without realizing the floor" (636–637): the block `B`, the references
  `refs`, the plan, and the clock, all before `J`. The block is a closed start
  of the strict form without quiet stores (`Retention.Closed`,
  `Retention.NoQuietStores`): its quiet cuts stand in the front run or directly
  before an old operation which opens and is not a selection, so it pairs the
  parents before the center sections. Along the clock, its start holds the
  inputs it adds at their values at every earlier stage after which every
  correction is late (`Retention.LateAddedAlong`; the front run may correct
  them, "completed active charts remain fixed", 654–656), and its start
  ends with a restriction whenever its chart does (`Retention.LastKind`).
  The clock runs through the end of the block, and along it the start reads
  the anchors of the end (`Endpoint.AnchorsKeptAlong`): "the active reference
  records are chosen at the completed hits" (388–401, 636–649).
  Its start has a power room in the
  floor along the clock, with the free inputs of `X` fixed and every other
  free input free (645–647, 84–98): the room of the active chart, read
  before any realization. Its retention has a power room at its start in the
  floor along the clock (`Retention.StartRoomAlong`): the free inputs of its end
  near the anchors on the clock lie in its free domain once their retained free
  inputs do (84–98).
* "completed active charts stay fixed" (654–656, 1009–1012): the block `B`
  may correct its anchors. Every correction of a block follows a selection
  (the re-anchoring at exact hits selects and then corrects), and a member
  replays the pair by one selection and one correction, so its changes are
  those of `B` one for one (`KeepsActive`); comparisons pass to
  subsequences (41–44).
* "for every eventual realization r" (637–638) and "a floor realization is a
  saturated extension, preserving active free inputs, and a positive width"
  (598–600): every `J` with `p.Admitted (clock ∘ v)` whose comparison is a
  weak closed start at its stage with quiet cuts in front
  (`Retention.ClosedThroughFront .. false`: the start pairs the operations of
  `I` with those of `J`, each pair through such a weak closed start), and
  every `w`, where
  - `Passive`: "its additional bounded coordinates are exogenous, not active
    recursion variables" (604–605): one centered passive block;
  - `SameStage`, `BackgroundSeries`, `primitive`: the retest of the
    primitive packets on an enlarged saturated flag (36–39), on a selected
    sequence of anchors, "eventual" (41–43); the flag extensions and their
    passive records, "all necessary flag extensions and passive records may
    be included" (236–239), enter through the comparison of the first charts
    and the passive block;
  - `MatchesAlongFree`: "preserving active free inputs", on every regime of
    the retained free inputs;
  - `EmbeddedFreeSteps`: the calculation of `I` replayed in order; the only
    further operations are stores with new names, selections and product
    cuts (`Retention.quietWithNames`), subsequences (41–43);
  - `ExtraStoresWidths`: every further store stores a width, its unit or the
    whole width of a regular width with a moderate unit (598–600);
  - `cuts`: every explicit cut admits the retained free inputs in the free
    room of `I`, so it restricts only the added coordinates ("preserving
    active free inputs", 598–605);
  - `hits`: "at the augmented reference input" (603);
  - `w.Regular`, `w.moderateUnit`: "a strict positive monomial times an
    optional bounded positive log-remainder unit" (599–600);
  - `ComparableLogs`: `log(1/r_A) ≍ log(1/δ_A)` (601–603), with `δ` read at
    the reference index of `I` on the chosen clock;
  - `hasRoom`: the power-sized neighborhood of the regular chart (645–647),
    asked of the realization; it narrows the charts, it does not widen them.
* "field tolerance M, derivative request k, record accuracy A" with bounds
  "fixed before A is requested" (638–656): `∀ M order, ∃ D, ∀ accuracy`; the
  prefix invariant (655–673) is `PrefixInvariant` within `Layout.Controlled D`
  inside `MeasuredMember`.
* "a positive width" (598–600) is a function on the realization: a member
  may first store the unit of its width, as a realization may store a width,
  when that unit is not already a name (`Segment.WidthFront`, at most one
  store), and its replay of the block then starts one position later.
* the records of a member are measured at its own start anchors as well
  (`Layout.RecordError` at `J.indexAt E C.earlier`, 678–679, 943–968): the
  block may correct its anchors, so its completed anchors read through the
  block need not be those of its start.

The further stores are narrowed to stores of widths: a store of any other
formula with a new name would give a chart which the source does not call a
realization. The only further store of the thickness case is the unit of
its width (`Retention.free_thickness_replay_start`). -/
def CoarseFamily (X : Endpoint source) (i : Fin (X.d+1)) (δ : NumericalWidth) : Prop :=
  Reached source fun I => Reached source fun V =>
    ∃ (B : Segment X I V) (r : ℕ) (refs : Fin r ↪ Fin (I.n+I.k)) (plan : List (PendingStep I.m I.k))
      (clock : ℕ → ℕ),
      B.retention.Passive ∧ B.retention.Closed B.clock ∧ B.retention.NoQuietStores ∧
      B.retention.LateAddedAlong clock ∧ B.retention.LastKind ∧ References B refs ∧
      (∃ v : ℕ → ℕ, StrictMono v ∧ clock = I.indexAt V B.earlier ∘ v ∧ I.AnchorsKeptAlong V B.earlier v) ∧
      (∃ pw : ℕ, 1 ≤ pw ∧ RoomIn (I.anchors.point ∘ clock) (δ.value ∘ B.clock ∘ clock) pw
        (frozenSlice B.retention.free (I.anchors.point ∘ clock)) I.field.core.realDomain) ∧
      B.retention.StartRoomAlong clock (δ.value ∘ B.clock ∘ clock) ∧
      ∀ (J : Endpoint source) (p : Retention I J) (v : ℕ → ℕ), StrictMono v → p.Admitted (clock ∘ v) →
        p.ClosedThroughFront (clock ∘ v) false →
        ∀ w : StageWidth J, w.Regular J → w.moderateUnit J →
          ComparableLogs (w.current J ∘ J.anchors.point) (δ.value ∘ B.clock ∘ clock ∘ v) →
          StageWidth.hasRoom w (fun j => p.free (B.retention.free j)) →
          ∀ M order : ℕ, ∃ D : PrefixData J, ∀ accuracy : ℕ, Reached source fun E =>
            ∃ (C : Segment X J E) (e : ℕ) (L : Layout C e r) (front : ℕ), C.WidthFront w front ∧
              MeasuredMember i B plan refs p (clock ∘ v) w M (max order 2) accuracy D C L
                (B.changes.length + front) ∧
              L.RecordError (C.hitScale (w.current J ∘ J.anchors.point))
                (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) accuracy ∧
              List.Forall₂ (Shape.extended p.node p.free) B.shape
                ((C.changes.take (B.changes.length + front)).filterMap Change.shape)

end Hilbert16.CleanRoom
