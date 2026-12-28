import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AssignedReadings
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.BlockFinish
import Hilbert16.CleanRoom.BlockPositions
import Hilbert16.CleanRoom.BlockShape
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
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
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.SingleChange
import Hilbert16.CleanRoom.SplitUnknown
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StableStep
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
import Hilbert16.CleanRoom.Tools.Sel.BlockList
import Hilbert16.CleanRoom.Tools.Sel.BlockMatch
import Hilbert16.CleanRoom.Tools.Sel.BlockStores
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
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
import Hilbert16.CleanRoom.Tools.Sel.TrialGeometry
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TubeAt
import Hilbert16.Retest.PrefixSupport
/-! # The solve at the end of a block of stores, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,319–332,439–493,528–573`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw t d l q s B depth small used offset : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {c : Space l} {v : Space q}
  {fs : ∀ i : Fin s, PacketFormula (d + i.val + 1) (l + q) J.m J.k}
  {idx : Fin q → Fin (d + s + 1)} {time slot time' τ : ℕ → ℕ}
  {V : Segment X I E} {dim : I.k = O.k} {proj : CommonInputs J I 1}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 4800000 in

theorem assignedPrefixSel.block_finish (calculus : Packages.FormulaPacketClosure source)
    (hc : C.changes[t]? = some (.block d c v fs idx))
    (enough : 2 ≤ small) (fit : order + accuracy ≤ small)
    (ref : small + pw + 3 ≤ used) (ord : small + (B + 4) + 3 ≤ used)
    (lift : R.liftedThroughSel fr V dim time R.ambientReferenceTransverse pw order accuracy t)
    (paired : R.matchesThroughSel fr V O slot pw order accuracy offset t)
    (tests : R.testsThroughSel fr V O pw order accuracy offset t)
    (pre : R.inputsAtAnchorSel fr V (C.stage t) E R.ambientReferenceTransverse pw order accuracy)
    {Y₀ : Fin (E.d + 1) → RealPacketField E.Tag E.F (E.n + q) (Fin.append E.b v)}
    {B₀ : PacketRegimeWitness (Y₀ 0).core} (H₀ : StageHistory source Y₀ B₀)
    (enter : E.Earlier H₀.endpoint)
    (first : H₀.endpoint.instructions = E.instructions ++ [.passive v])
    (stable : O.StableThrough H₀.endpoint (fun j => Fin.cast dim (R.retention.free (fr j)))
      (R.ambientReferenceTransverse ∘ I.indexAt H₀.endpoint (V.earlier.trans enter)) pw)
    {YW : Fin (E.d + s + 1) → RealPacketField E.Tag E.F (E.n + q) (Fin.append E.b v)}
    {BW : PacketRegimeWitness (YW 0).core} (HW : StageHistory source YW BW)
    (tail : H₀.endpoint.Earlier HW.endpoint)
    (kept : ∀ i ≤ (C.stage t).d, τ i = slot i)
    (stores : R.blockStoresSel fr (V.earlier.trans enter) HW.endpoint τ pw order accuracy (C.boundary t + 1) s [])
    (current : let U := D.atStep (C.boundary t + 1 + s)
      ∃ (old : J.Earlier U) (after : U.Earlier D) (p : CommonInputs U HW.endpoint R.mode.fresh),
        R.assignedAtSel fr ((V.earlier.trans enter).trans tail) V.sameFree old after p proj time' τ
          pw B (readingBudget pw B used) depth) :
    R.assignedPrefixSel fr pw B order accuracy (t + 1) small := by
  obtain ⟨TU, MU, KU, GU, YU, BU, HU, reg, ok, sc, hsc, along, before, endEq⟩ :=
    D.each_solve _ _ (Segment.block_last hc) l q (d + s) c v idx rfl
  have endStage : (HU.implicit idx reg ok sc hsc along).endpoint = C.stage (t + 1) := by
    rw [Segment.stage, Segment.block_length hc]
    exact endEq.symm
  have after := C.stage_earlier (t + 1)
  rw [← endStage] at after
  dsimp only at current
  rw [before] at current
  obtain ⟨old, _, p, pair⟩ := current
  obtain ⟨σ, count, base, free, retained, rfl⟩ := HU.split_unknown HW p pair.row.2.2.1
  obtain ⟨ι, regW, okW, sw, strict, alongW, same, next, ordinary, transport, trials⟩ :=
    assignedAtSel.solve calculus HU HW ((V.earlier.trans enter).trans tail) idx reg ok sc hsc along
      after σ count base free retained V.sameFree enough le_rfl ref ord pair
  let Z := (HW.implicit (ι ∘ idx) regW okW sw strict alongW).endpoint
  have close := HW.implicit_earlier (ι ∘ idx) regW okW sw strict alongW
  have last := HW.implicit_instructions (ι ∘ idx) regW okW sw strict alongW
  have full : ∃ gs : ∀ i : Fin s, PacketFormula (E.d + i.val + 1) (E.n + q) E.m E.k,
      HW.endpoint.instructions = H₀.endpoint.instructions ++ List.ofFn fun i => Instruction.absorb (gs i) :=
    stores.instructions
  obtain ⟨gs, recover⟩ := full
  let target : Change E.m E.k := .block E.d E.b v gs (ι ∘ idx)
  have expanded : Z.instructions = E.instructions ++ target.instructions := by
    rw [last, recover, first]
    simp only [target, Change.instructions, Replacement.system, List.append_assoc, List.cons_append, List.nil_append]
  let S := Segment.oneChange ((enter.trans tail).trans close) target expanded
  let W := V.extend S
  have ordered := lift.2.2.2.1
  have start := lift.2.2.2.2.2.2.1.trans enter
  have atEnd := next W ordered.1 ordered.2.1
  obtain ⟨trial, tube⟩ := trials W ordered.1 pw order accuracy le_rfl (by omega) (by omega)
  have active : (target.cast V.sameFlag.symm V.sameFree.symm).shape.isSome := by
    unfold target
    rw [Change.block_cast_shape]
    rfl
  have size : (D.atStep (C.boundary t + 1 + s)).d = d + s := by rw [before]; rfl
  have st : O.StableThrough HW.endpoint (fun j => Fin.cast dim (R.retention.free (fr j)))
      (R.ambientReferenceTransverse ∘ I.indexAt HW.endpoint ((V.earlier.trans enter).trans tail)) pw :=
    stores.choose_spec.2.2.1 dim stable
  refine assignedPrefixSel.solved_change (bU := c) (d := target) hc rfl lift paired tests pre fit S rfl active
    (Change.block_lifted (fs := gs) (idx := ι ∘ idx) V.sameFlag.symm V.sameFree.symm)
    (by intro t h; cases h; trivial) (W.validChange_of_structural _ _
      (Change.Structural.cast _ _ (c := target) trivial)) endStage atEnd
    (transport dim st) (start.trans tail) close last ?_ ?_ (ordinary accuracy (by omega))
    trial tube kept ?_ ?_
  · rw [Segment.block_length hc, Nat.add_sub_cancel]
    exact Segment.block_last hc
  · rw [Segment.block_length hc, Nat.add_sub_cancel]
    exact before
  · intro P F later now σ agree
    unfold target
    rw [Change.block_size]
    exact stores.match_solve hc size start close (Endpoint.one_step_length first) (by
      rw [first, ← show E.instructions.length = E.path.length from List.length_map _,
        List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl) last
      (fun i => same (idx i)) F later now σ agree
  · intro P F _ γ unit factor
    exact False.elim factor.2

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.block_finish
