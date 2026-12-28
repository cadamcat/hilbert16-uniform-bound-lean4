import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AssignedReadings
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FinishSpan
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphSelection
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PairedEquationGerms
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PlacedCalls
import Hilbert16.CleanRoom.PositionSlice
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.SingleChange
import Hilbert16.CleanRoom.SplitUnknown
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedPassive
import Hilbert16.CleanRoom.Tools.Sel.AssignedPrefix
import Hilbert16.CleanRoom.Tools.Sel.AssignedSolve
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.IntervalSpan
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.MatchedRows
import Hilbert16.CleanRoom.Tools.Sel.MatchesThrough
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PairedPrefix
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.PrefixTests
import Hilbert16.CleanRoom.Tools.Sel.Relative
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SolvedExtension
import Hilbert16.CleanRoom.Tools.Sel.SpanMatch
import Hilbert16.CleanRoom.Tools.Sel.TrialGeometry
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TubeAt
/-! # A replacement whose last store is the scalar equation, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–281,319–332,439–493,528–573`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw t d l l' s B depth small used offset : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {c : Change J.m J.k} {target : Change E.m E.k}
  {bU : Space l} {bW : Space l'} {v : Space 1}
  {time slot time' τ : ℕ → ℕ}
  {V : Segment X I E} {dim : I.k = O.k} {proj : CommonInputs J I 1}
  {TW : Type} {MW KW dW : ℕ} {GW : FlagSignature MW KW}
  {YW : Fin (dW + 1) → RealPacketField TW GW (l' + 1) (Fin.append bW v)}
  {BW : PacketRegimeWitness (YW 0).core}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 4800000 in

theorem assignedPrefixSel.finish_span (calculus : Packages.FormulaPacketClosure source)
    (hc : C.changes[t]? = some c) (active : c.shape.isSome)
    (len : c.instructions.length = s + 1)
    (enough : 2 ≤ small) (fit : order + accuracy ≤ small)
    (ref : small + pw + 3 ≤ used) (ord : small + (B + 4) + 3 ≤ used)
    (lift : R.liftedThroughSel fr V dim time R.ambientReferenceTransverse pw order accuracy t)
    (paired : R.matchesThroughSel fr V O slot pw order accuracy offset t)
    (tests : R.testsThroughSel fr V O pw order accuracy offset t)
    (pre : R.inputsAtAnchorSel fr V (C.stage t) E R.ambientReferenceTransverse pw order accuracy)
    (HW : StageHistory source YW BW) (tail : E.Earlier HW.endpoint) (hk : I.k = KW)
    (kept : ∀ i ≤ (C.stage t).d, τ i = slot i) (lastSlot : τ d = dW)
    (span : R.intervalSpanSel fr V.earlier HW.endpoint τ pw order accuracy (C.boundary t) s (c.extraProfiles R.mode.baseValue))
    (sourceLast : D.instructions[C.boundary t + s]? =
      some (.solve bU v (fun _ => Fin.last d)))
    (expanded : HW.endpoint.instructions ++ [.solve bW v (fun _ => Fin.last dW)] =
      E.instructions ++ target.instructions)
    (size : target.instructions.length = s + 1)
    (nextActive : (target.cast V.sameFlag.symm V.sameFree.symm).shape.isSome)
    (shape : List.Forall₂ Shape.lifted c.shape.toList
      (target.cast V.sameFlag.symm V.sameFree.symm).shape.toList)
    (recorded : ∀ t, target.shape = some t → t.written)
    (valid : V.validChange V.changes.length (target.cast V.sameFlag.symm V.sameFree.symm))
    (current : let U := D.atStep (C.boundary t + s)
      ∃ (old : J.Earlier U) (after : U.Earlier D) (p : CommonInputs U HW.endpoint R.mode.fresh),
        R.assignedAtSel fr (V.earlier.trans tail) hk old after p proj time' τ
          pw B (readingBudget pw B used) depth)
    (width : ∀ {P : Endpoint source} (F : Segment X I P), R.continuationSel fr F E pw →
      ∀ γ unit, c.factor (C.stage t) γ unit →
      ∃ (p : CommonInputs (C.stage t) E R.mode.fresh) (ν : Space E.m) (mult : E.Expression),
        p.retains ∧ HEq ν γ ∧ (target.cast V.sameFlag.symm V.sameFree.symm).factor E ν mult ∧
        R.relativeSel fr F p R.ambientReferenceTransverse pw order accuracy
          ((C.stage t).history.value (.mul unit (.monomial γ))) ν mult) :
    R.assignedPrefixSel fr pw B order accuracy (t + 1) small := by
  let idx : Fin 1 → Fin (d + 1) := fun _ => Fin.last d
  obtain ⟨TU, MU, KU, GU, YU, BU, HU, reg, ok, sc, hsc, along, before, endEq⟩ :=
    D.each_solve _ _ sourceLast l 1 d bU v idx rfl
  have length : C.boundary (t + 1) = C.boundary t + s + 1 := by
    rw [C.boundary_succ hc, len, Nat.add_assoc]
  have endStage : (HU.implicit idx reg ok sc hsc along).endpoint = C.stage (t + 1) := by
    rw [Segment.stage, length]
    exact endEq.symm
  have after := C.stage_earlier (t + 1)
  rw [← endStage] at after
  dsimp only at current
  rw [before] at current
  obtain ⟨old, _, p, pair⟩ := current
  obtain ⟨σ, count, base, free, retained, rfl⟩ := HU.split_unknown HW p pair.row.2.2.1
  obtain ⟨ι, regW, okW, sw, strict, alongW, same, next, ordinary, transport, trials⟩ :=
    assignedAtSel.solve calculus HU HW (V.earlier.trans tail) idx reg ok sc hsc along
      after σ count base free retained hk enough le_rfl ref ord pair
  let Z := (HW.implicit (ι ∘ idx) regW okW sw strict alongW).endpoint
  have close := HW.implicit_earlier (ι ∘ idx) regW okW sw strict alongW
  have last := HW.implicit_instructions (ι ∘ idx) regW okW sw strict alongW
  have eq : ι ∘ idx = (fun _ => Fin.last dW) := by
    funext j
    exact Fin.ext ((same (idx j)).trans lastSlot)
  have read : Z.instructions = E.instructions ++ target.instructions := by
    rw [last, eq]
    exact expanded
  let S := Segment.oneChange (tail.trans close) target read
  let W := V.extend S
  have ordered := lift.2.2.2.1
  have start := lift.2.2.2.2.2.2.1
  have atEnd := next W ordered.1 ordered.2.1
  obtain ⟨trial, tube⟩ := trials W ordered.1 pw order accuracy le_rfl (by omega) (by omega)
  have slots : (D.atStep (C.boundary t + s)).d = d := by rw [before]; rfl
  have st : O.StableThrough HW.endpoint (fun j => Fin.cast dim (R.retention.free (fr j)))
      (R.ambientReferenceTransverse ∘ I.indexAt HW.endpoint (V.earlier.trans tail)) pw :=
    span.choose_spec.2.1 dim lift.2.2.2.2.2.2.2.1
  refine assignedPrefixSel.solved_change (bU := bU) (d := target) hc active lift paired tests pre
    fit S rfl nextActive shape recorded ((V.extend_validChange S le_rfl _).mpr valid) endStage atEnd
    (transport dim st) (start.trans tail) close last ?_ ?_ (ordinary accuracy (by omega))
    trial tube kept ?_ width
  · rw [length, Nat.add_sub_cancel]
    exact sourceLast
  · rw [length, Nat.add_sub_cancel]
    exact before
  · intro P F later now σ agree
    rw [size]
    exact span.match_solve hc len slots start close sourceLast last
      (fun i => same (idx i)) F later now σ agree

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.finish_span
