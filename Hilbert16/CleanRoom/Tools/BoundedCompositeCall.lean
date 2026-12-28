import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AlignedRealizationReplay
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.BlockStartRoom
import Hilbert16.CleanRoom.Tools.BlockStartRoomRoot
import Hilbert16.CleanRoom.Tools.BoundedCompositeReplay
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CutPairedReplay
import Hilbert16.CleanRoom.Tools.LaterStoredWidth
import Hilbert16.CleanRoom.Tools.LaterWidthComparison
import Hilbert16.CleanRoom.Tools.RaisedRetestedAdmission
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.StagedPairedReplay
import Hilbert16.CleanRoom.Tools.TraceAnyLift
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.WidthScale
/-! # The call of the smaller family from a member of the composed family

A member of the composed family replays the continuation of the composite
block on its realization. The end of that replay is a realization of the
smaller block's start, admitted on the clock of the smaller family and a weak
closed start in pairing form with quiet cuts in front. A width with a named
unit on the realization gives on that end the width with the same name, which
is exactly the old width at the readings, regular with a moderate unit. When
the continuation is aligned along the clock of the smaller family, the replay
keeps the realization's anchors at the readings, so this width keeps the logarithmic comparison of the old width with
the floor. Source: `05-elimination.tex:598–605,653–659,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 4000000 in
/-- The smaller family's call from a member of the composed family: the
realization of the smaller block's start at the end of the replayed
continuation, the replaying segment with its trace, and the width with the
same name, with its logarithmic comparison along the new clock. -/
theorem Segment.composite_call (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {X J I' : Endpoint source} (R₂ : Segment X J I')
    (closedR : R₂.retention.Closed (flag := .keep) R₂.clock) (noR : R₂.noRestriction)
    (paired : Instruction.SelectsBeforeCorrectionsUpToCuts (I'.instructions.drop J.path.length))
    {clockD : ℕ → ℕ} (hD : StrictMono clockD) (aligned : J.AnchorsKeptAlong I' R₂.earlier clockD)
    {flag : Retention.StoreFlag} {J₁ : Endpoint source} {p : Retention J J₁} {v : ℕ → ℕ} (hv : StrictMono v)
    (adm : p.Admitted ((J.indexAt I' R₂.earlier ∘ clockD) ∘ v))
    (closedP : p.ClosedThroughFront ((J.indexAt I' R₂.earlier ∘ clockD) ∘ v) false)
    (first : (R₂.retention.compose p).FirstCompared)
    (w : StageWidth J₁) (regular : w.Regular J₁) {i : Fin (J₁.d+1)} (named : w.unit = .base i)
    {σ : ℕ → ℝ} (comp : ComparableLogs (w.current J₁ ∘ J₁.anchors.point) σ) :
    Reached source fun K => ∃ (out : Retention I' K) (w' : ℕ → ℕ) (G : Segment X J₁ K) (g : J₁.Earlier K)
      (u : StageWidth K),
      StrictMono w' ∧ out.Admitted (clockD ∘ (v ∘ w')) ∧
      out.ClosedThroughFront (clockD ∘ (v ∘ w')) false ∧
      out.sameInsertion p ∧ out.KeepsAddedAt J₁ w' ∧ J₁.indexAt K g = w' ∧
      G.retention = R₂.retention.compose p ∧
      G.clock = R₂.clock ∘ ((J.indexAt I' R₂.earlier ∘ clockD) ∘ v) ∧
      G.changes.length = R₂.changes.length ∧ (∀ c ∈ G.changes, c.TraceReplayable) ∧
      (∀ c ∈ G.changes, c.KeepsAdded (J₁.n - J.n) p.free) ∧
      List.Forall₂ (RaisedReplay source (J₁.n - J.n) (J₁.d - J.d) p.free) R₂.changes G.changes ∧
      List.Forall₂ (Shape.extended p.node p.free) R₂.shape G.shape ∧
      (∃ js, p.StagedTrace (fun strict => p.ClosedThrough (J.indexAt I' R₂.earlier ∘ (clockD ∘ v)) strict) out
        (I'.instructions.drop J.path.length) js ∧ G.changes.flatMap Change.instructions = js) ∧
      (∀ᶠ a in atTop, J₁.inputAt K g (K.anchors.point a) = J₁.anchors.point (w' a)) ∧
      (∃ j, u.unit = .base j) ∧ u.Regular K ∧ u.moderateUnit K ∧
      (∃ hm : K.m = J₁.m, ∀ i, u.exponent i = w.exponent (Fin.cast hm i)) ∧
      EqOn (u.current K) (w.current J₁ ∘ J₁.inputAt K g) K.field.core.realDomain ∧
      ComparableLogs (u.current K ∘ K.anchors.point) (σ ∘ w') := by
  apply Reached.elim (R₂.lower_realization solved calculus arrays closedR noR paired hD hv adm closedP first)
  rintro K ⟨out, w', G, hw', admOut, closedOut, same, added, ⟨g, time⟩, ret, clock, len, reps, keeps, raised,
    shapes, js, trace, instr⟩
  obtain ⟨u, unitNamed, regU, modU, expU, eqU⟩ := g.named_unit_width w regular named
  have anchors : ∀ᶠ a in atTop, J₁.inputAt K g (K.anchors.point a) = J₁.anchors.point (w' a) :=
    trace.toTrace.keeps_anchors R₂.earlier (v := clockD ∘ v) (w := w')
      ((hv.comp hw').tendsto_atTop.eventually aligned) adm.passive admOut.passive same added
      (fun a => adm.hits a) (fun a => admOut.hits a) g
  exact K.reached _ ⟨out, w', G, g, u, hw', admOut, closedOut, same, added, time, ret, clock, len, reps, keeps,
    raised, shapes,
    ⟨js, trace, instr⟩, anchors, unitNamed, regU, modU, expU, eqU, StageWidth.comparable_at_later g eqU hw' anchors comp⟩

#print axioms Segment.composite_call

set_option backward.isDefEq.respectTransparency false in
/-- The power room of the call width on the realization of the smaller block's
start, read from the room of that block along its clock. -/
theorem Retention.Admitted.call_room {D₀ I' V K : Endpoint source} {B : Segment D₀ I' V} {clockD : ℕ → ℕ}
    {out : Retention I' K} {v : ℕ → ℕ} (adm : out.Admitted (clockD ∘ v)) (hv : StrictMono v)
    {ρ : ℕ → ℝ} (small : Tendsto ρ atTop (𝓝 0)) (pos : ∀ a, 0 < ρ a) {pw : ℕ} (one : 1 ≤ pw)
    (room : RoomIn (I'.anchors.point ∘ clockD) ρ pw (frozenSlice B.retention.free (I'.anchors.point ∘ clockD))
      I'.field.core.realDomain)
    {u : StageWidth K} (regular : u.Regular K)
    (comp : ComparableLogs (u.current K ∘ K.anchors.point) (ρ ∘ v)) :
    StageWidth.hasRoom u (fun j => out.free (B.retention.free j)) := by
  have along := room.along hv
  have ρv : Tendsto (ρ ∘ v) atTop (𝓝 0) := small.comp hv.tendsto_atTop
  have member := adm.room_of_block (q := B.retention) ρv one along
  obtain ⟨σpos, σsmall⟩ := regular.vanishes
  exact member.of_comparable ρv (Eventually.of_forall fun a => pos _) σsmall σpos comp

#print axioms Retention.Admitted.call_room

set_option backward.isDefEq.respectTransparency false in
/-- The power room of the call width on the realization of the smaller block's
start with only the original free inputs fixed, read from the room of that block
along its clock on the slice of the original free inputs of its start. -/
theorem Retention.Admitted.call_room_root {I' K : Endpoint source} {clockD : ℕ → ℕ}
    {out : Retention I' K} {v : ℕ → ℕ} (adm : out.Admitted (clockD ∘ v)) (hv : StrictMono v)
    {ρ : ℕ → ℝ} (small : Tendsto ρ atTop (𝓝 0)) (pos : ∀ a, 0 < ρ a) {pw : ℕ} (one : 1 ≤ pw)
    (room : RoomIn (I'.anchors.point ∘ clockD) ρ pw (frozenSlice I'.oldFree (I'.anchors.point ∘ clockD))
      I'.field.core.realDomain)
    {u : StageWidth K} (regular : u.Regular K)
    (comp : ComparableLogs (u.current K ∘ K.anchors.point) (ρ ∘ v)) :
    StageWidth.hasRoom u K.oldFree := by
  have along := room.along hv
  have ρv : Tendsto (ρ ∘ v) atTop (𝓝 0) := small.comp hv.tendsto_atTop
  have member := adm.room_of_block_root ρv one along
  obtain ⟨σpos, σsmall⟩ := regular.vanishes
  exact member.of_comparable ρv (Eventually.of_forall fun a => pos _) σsmall σpos comp

#print axioms Retention.Admitted.call_room_root

/-- The floor of the composed block on the clock of a member is eventually the
floor of the smaller family on its clock, when the composed block hits the
smaller block's hits through the fixed prefix. -/
theorem Segment.composite_floor {X J I' D₀ V : Endpoint source} (R : Segment X J I') (B : Segment D₀ I' V)
    (δ : NumericalWidth) {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (index : ∀ᶠ a in atTop, (R.extend B.suffix).index a = τ (B.index a))
    {vD : ℕ → ℕ} (hvD : StrictMono vD) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    ∀ᶠ a in atTop, (δ.value ∘ R.clock ∘ (J.indexAt I' R.earlier ∘ (I'.indexAt V B.earlier ∘ vD)) ∘ s) a =
      ((alongFloor δ τ hτ).value ∘ B.clock ∘ (I'.indexAt V B.earlier ∘ vD) ∘ s) a := by
  filter_upwards [(hvD.tendsto_atTop.comp hs).eventually index] with a ha
  rw [Segment.extend_index] at ha
  exact congrArg δ.value ha

#print axioms Segment.composite_floor

end Hilbert16.CleanRoom
