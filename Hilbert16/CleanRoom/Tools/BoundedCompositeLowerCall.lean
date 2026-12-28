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
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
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
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.BoundedCompositeBlock
import Hilbert16.CleanRoom.Tools.BoundedCompositeCall
import Hilbert16.CleanRoom.Tools.BoundedCompositeStartRoom
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CutPairedReplay
import Hilbert16.CleanRoom.Tools.RaisedRetestedAdmission
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.StagedPairedReplay
import Hilbert16.CleanRoom.Tools.TraceAnyLift
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.VisibleAboveWidth
/-! # The call of the smaller family from a member of the bounded composite

A realization of the start of the bounded composite block, admitted on its
clock, with a width whose unit is a name, replays the continuation of the
block; at the end of that replay the smaller family is admitted on its own
clock, with the width of the same name, comparable with the inherited floor
and with the room of the smaller block. So whatever the smaller family gives on
such a call holds there.
Source: `05-elimination.tex:598–605,653–659,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 4000000 in
/-- The call of the smaller family from a realization of the start of the
bounded composite block whose width has a named unit. -/
theorem bounded_composite_lower_call (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {X J I' D V' : Endpoint source} (R₂ : Segment X J I') (B : Segment D I' V')
    (closedR : R₂.retention.Closed (flag := .keep) R₂.clock) (noR : R₂.noRestriction)
    (paired : Instruction.SelectsBeforeCorrectionsUpToCuts (I'.instructions.drop J.path.length))
    {vB : ℕ → ℕ} (hvB : StrictMono vB)
    (alignedR : J.AnchorsKeptAlong I' R₂.earlier (I'.indexAt V' B.earlier ∘ vB))
    (δ : NumericalWidth) {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (index : ∀ᶠ a in atTop, (R₂.extend B.suffix).index a = τ (B.index a))
    {pwB : ℕ} (oneB : 1 ≤ pwB)
    (roomB : RoomIn (I'.anchors.point ∘ (I'.indexAt V' B.earlier ∘ vB))
      ((alongFloor δ τ hτ).value ∘ B.clock ∘ (I'.indexAt V' B.earlier ∘ vB)) pwB
      (frozenSlice I'.oldFree (I'.anchors.point ∘ (I'.indexAt V' B.earlier ∘ vB))) I'.field.core.realDomain)
    {flag : Retention.StoreFlag} {J₁ : Endpoint source} {p : Retention J J₁}
    {Q : ∀ K : Endpoint source, Retention I' K → (ℕ → ℕ) → StageWidth K → Prop}
    (lower : ∀ (K : Endpoint source) (out : Retention I' K) (v' : ℕ → ℕ), StrictMono v' →
      out.Admitted ((I'.indexAt V' B.earlier ∘ vB) ∘ v') →
      out.ClosedThroughFront ((I'.indexAt V' B.earlier ∘ vB) ∘ v') false → out.sameInsertion p → J₁.Earlier K →
      ∀ u : StageWidth K, u.Regular K → u.moderateUnit K →
        ComparableLogs (u.current K ∘ K.anchors.point)
          ((alongFloor δ τ hτ).value ∘ B.clock ∘ (I'.indexAt V' B.earlier ∘ vB) ∘ v') →
        StageWidth.hasRoom u K.oldFree → Q K out v' u)
    {v : ℕ → ℕ} (hv : StrictMono v)
    (adm : p.Admitted ((J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v))
    (closedP : p.ClosedThroughFront ((J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v) false)
    (first : (R₂.retention.compose p).FirstCompared)
    (w : StageWidth J₁) (regular : w.Regular J₁) {i : Fin (J₁.d+1)} (named : w.unit = .base i)
    (comp : ComparableLogs (w.current J₁ ∘ J₁.anchors.point)
      (δ.value ∘ (R₂.extend B.suffix).clock ∘ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ vB) ∘ v)) :
    Reached source fun K => ∃ (out : Retention I' K) (w' : ℕ → ℕ) (G : Segment X J₁ K) (g : J₁.Earlier K)
      (u : StageWidth K),
      StrictMono w' ∧ out.Admitted ((I'.indexAt V' B.earlier ∘ vB) ∘ (v ∘ w')) ∧
      out.ClosedThroughFront ((I'.indexAt V' B.earlier ∘ vB) ∘ (v ∘ w')) false ∧
      out.sameInsertion p ∧ out.KeepsAddedAt J₁ w' ∧ J₁.indexAt K g = w' ∧
      G.retention = R₂.retention.compose p ∧
      G.clock = R₂.clock ∘ ((J.indexAt I' R₂.earlier ∘ (I'.indexAt V' B.earlier ∘ vB)) ∘ v) ∧
      G.changes.length = R₂.changes.length ∧ (∀ c ∈ G.changes, c.TraceReplayable) ∧
      (∀ c ∈ G.changes, c.KeepsAdded (J₁.n - J.n) p.free) ∧
      List.Forall₂ (RaisedReplay source (J₁.n - J.n) (J₁.d - J.d) p.free) R₂.changes G.changes ∧
      List.Forall₂ (Shape.extended p.node p.free) R₂.shape G.shape ∧
      (∃ js, p.StagedTrace (fun strict => p.ClosedThrough (J.indexAt I' R₂.earlier ∘
        ((I'.indexAt V' B.earlier ∘ vB) ∘ v)) strict) out (I'.instructions.drop J.path.length) js ∧
        G.changes.flatMap Change.instructions = js) ∧
      (∀ᶠ a in atTop, J₁.inputAt K g (K.anchors.point a) = J₁.anchors.point (w' a)) ∧
      (∃ j, u.unit = .base j) ∧ u.Regular K ∧ u.moderateUnit K ∧
      (∃ hm : K.m = J₁.m, ∀ i, u.exponent i = w.exponent (Fin.cast hm i)) ∧
      EqOn (u.current K) (w.current J₁ ∘ J₁.inputAt K g) K.field.core.realDomain ∧
      Q K out (v ∘ w') u := by
  have hD : StrictMono (I'.indexAt V' B.earlier ∘ vB) := (Endpoint.indexAt_strictMono B.earlier).comp hvB
  rw [bounded_composite_clock B R₂ vB] at adm closedP comp
  apply Reached.elim (R₂.composite_call solved calculus arrays closedR noR paired hD alignedR hv adm closedP
    first w regular named comp)
  rintro K ⟨out, w', G, g, u, hw', admOut, closedOut, same, added, time, ret, clock, len, reps, keeps, raised,
    shapes, trace, anchors, unitNamed, regU, modU, expU, eqU, compU⟩
  have compU' : ComparableLogs (u.current K ∘ K.anchors.point)
      ((alongFloor δ τ hτ).value ∘ B.clock ∘ (I'.indexAt V' B.earlier ∘ vB) ∘ (v ∘ w')) := by
    refine compU.congr_right ?_
    filter_upwards [R₂.composite_floor B δ hτ index hvB (hv.comp hw').tendsto_atTop] with a ha
    exact ha.symm
  have small : Tendsto ((alongFloor δ τ hτ).value ∘ B.clock ∘ (I'.indexAt V' B.earlier ∘ vB)) atTop (𝓝 0) :=
    (alongFloor δ τ hτ).tends_zero.comp ((B.clock_strict.comp hD).tendsto_atTop)
  have roomU := admOut.call_room_root (hv.comp hw') small (fun a => (alongFloor δ τ hτ).positive _) oneB
    roomB regU compU'
  exact K.reached _ ⟨out, w', G, g, u, hw', admOut, closedOut, same, added, time, ret, clock, len, reps, keeps,
    raised, shapes, trace, anchors, unitNamed, regU, modU, expU, eqU,
    lower K out (v ∘ w') (hv.comp hw') admOut closedOut same g u regU modU compU' roomU⟩

#print axioms bounded_composite_lower_call

end Hilbert16.CleanRoom
