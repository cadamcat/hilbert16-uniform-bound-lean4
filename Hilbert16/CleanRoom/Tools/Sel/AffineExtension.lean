import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AffineExtension
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonOpening
import Hilbert16.CleanRoom.CorrectedInputs
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontComparison
import Hilbert16.CleanRoom.FrontPair
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PlacedCalls
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.PrefixProfiles
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StableStep
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.HistoryKeepsSlices
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.AssignedAffine
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedPrefix
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.FrontComparison
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.MatchedRows
import Hilbert16.CleanRoom.Tools.Sel.MatchesThrough
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PairedPrefix
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.PrefixExtension
import Hilbert16.CleanRoom.Tools.Sel.PrefixTests
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.TrialGeometry
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.Retest.PrefixSupport
/-! # The assigned comparisons across an affine change, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:254–269,319–332`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace LiftRequest

variable {T : Type} {m k n e r order accuracy pw t offset budget B depth : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O U U' Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {slot time : ℕ → ℕ} {dim : I.k = O.k}
  {old : J.Earlier U} {after : U.Earlier D} {old' : J.Earlier U'} {after' : U'.Earlier D}
  {p : CommonInputs U E R.mode.fresh} {p' : CommonInputs U' Z R.mode.fresh}
  {proj : CommonInputs J I 1}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 3200000 in

theorem assignedPrefixSel.affine_extension
    (c : Space U.n) (A : Space U.n ≃L[ℝ] Space U.n)
    (hc : C.changes[t]? = some (.affine U.b c A))
    (before : U = C.stage t) (afterEq : U' = C.stage (t + 1))
    (lift : R.liftedThroughSel fr V dim time R.ambientReferenceTransverse pw order accuracy t)
    (paired : R.matchesThroughSel fr V O slot pw order accuracy offset t)
    (tests : R.testsThroughSel fr V O pw order accuracy offset t)
    (prev : R.assignedAtSel fr V.earlier V.sameFree old after p proj time slot pw B (budget + 1) depth)
    (fit : order + accuracy ≤ budget)
    (S : Segment E E Z) (c' : Space E.n) (A' : Space E.n ≃L[ℝ] Space E.n)
    (retained : RetainedAffine p.ordinary U.b c A E.b c' A')
    (step : S.changes = [.affine E.b c' A']) (kept : E.AnchorsKept Z S.earlier)
    (next : R.assignedAtSel fr (V.extend S).earlier (V.extend S).sameFree old' after'
      p' proj time slot pw B budget depth) :
    R.assignedPrefixSel fr pw B order accuracy (t + 1) budget := by
  let W := V.extend S
  let j := V.changes.length
  have changes : W.changes = V.changes ++ [.affine E.b c' A'] := by
    rw [Segment.extend_changes, step, List.map_singleton, Change.cast_affine]
  have sub : W.changes.take j = V.changes := by rw [changes, List.take_left]
  have length : W.changes.length = j + 1 := by rw [changes, List.length_append, List.length_singleton]
  have selected : W.changes[j]? = some (.affine E.b c' A') := by
    rw [changes, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have index : W.structuralIndex j = V.shape.length :=
    (V.structuralIndex_prefix sub le_rfl).1.trans V.structuralIndex_last
  have size : W.shape.length = V.shape.length + 1 := by
    rw [← W.structuralIndex_last, length, W.structuralIndex_succ selected rfl, index]
  have noSolve (a) (mem : D.instructions[C.boundary (t + 1) - 1]? = some a) : ¬ a.solves := by
    have length := C.boundary_succ hc
    change C.boundary (t + 1) = C.boundary t + 1 at length
    rw [length, Nat.add_sub_cancel] at mem
    have read := C.instruction_inside hc le_rfl (by omega : C.boundary t < C.boundary (t + 1))
    rw [Nat.sub_self] at read
    obtain rfl : a = .affine U.b c A := Option.some.inj (mem.symm.trans read)
    exact fun h => h
  have matched_sel : R.matchesThroughSel fr W O slot pw order accuracy offset (t + 1) := by
    refine paired.no_stores S.earlier sub length ?_ hc ?_ rfl selected ?_
    · rw [size, paired.1, C.structuralIndex_succ hc rfl, Nat.add_assoc]
    · simp [Change.instructions, Instruction.writesSlot, Instruction.solves]
    · simp [Change.instructions, Instruction.writesSlot]
  have tested : R.testsThroughSel fr W O pw order accuracy offset (t + 1) :=
    tests.no_solve S.earlier sub hc (fun _ _ h => h.2) noSolve selected rfl (index.trans paired.1)
      (by simp [Change.instructions, Instruction.solves])
  refine assignedPrefixSel.of_stage (dim := dim) afterEq ?_ matched_sel tested next
  obtain ⟨reads, stored, valid, ordered, pairs, init, start, stable, _, room, slices⟩ := lift
  have pre := prev.row.boundary (V := V) ordered.1 ordered.2.1
  have post := next.row.boundary (V := W) ordered.1 ordered.2.1
  refine ⟨reads.extend S, stored.extend S, V.extend_valid S valid ?_,
    ordered.append hc S ?_ ?_, pairs.next hc rfl S size (by omega : j < W.changes.length) index ?_,
    init, start.trans S.earlier, ?_, next.equation, room.extend S (S.uncut_of_single step fun h => h),
    S.earlier.cutsKeepSlices_uncut slices (S.uncut_of_single step fun h => h)⟩
  · intro l d hd
    rw [step] at hd
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hd)
    trivial
  · rw [step, List.map_singleton, Change.cast_affine]
    refine List.Forall₂.cons ?_ .nil
    refine ⟨p.ordinary, ?_, retained⟩
    intro i
    rw [prev.row.2.2.1 i, p.count, Nat.add_sub_cancel_left]
  · intro thick
    rw [step, List.map_singleton, Change.cast_affine]
    exact .cons (CommonInputs.replayed_affine prev.row.2.2.1 thick
      (prev.equation.first thick prev.row.1.tendsto_atTop) retained) .nil
  · have beginEq : W.stage j = E := (V.extend_stage S le_rfl).trans V.stage_last
    have endEq : W.stage (j + 1) = Z := by rw [← length, W.stage_last]
    change R.pairedAtSel fr W O _ _ _ _ _ _
    unfold pairedAtSel
    rw [beginEq, endEq, ← before, ← afterEq]
    exact ⟨⟨_, selected, rfl⟩, start, start.trans S.earlier,
      pre.inputs (fit.trans (Nat.le_succ _)), post.inputs fit, fun _ _ _ _ _ _ eq =>
        False.elim (noSolve _ eq trivial)⟩
  · have path : Z.instructions = E.instructions ++ [.affine E.b c' A'] := by
      rw [← S.expands, step]
      rfl
    have positive := prev.row.2.2.2.2.2.2.1.mono fun _ hi => hi.1
    rw [Segment.hitScale, Endpoint.indexAt_trans V.earlier S.earlier]
    intro U first last same
    exact stable.extend_kept kept (Endpoint.one_step_length path).le positive first last same

end LiftRequest

end Hilbert16.CleanRoom

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.affine_extension
