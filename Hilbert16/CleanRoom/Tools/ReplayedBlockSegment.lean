import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedRegularStart
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CutPairedReplay
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.ReplayBlockAnchors
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.TraceChangeLift
import Hilbert16.FlagSequences.ExponentTransport
/-! # A block replayed on an admitted chart as a segment of the original chart

Let a block of the original chart run between two stages and keep its
anchors, with every correction after a selection. An admitted chart of
its first stage replays it operation by operation. Read through the
composite comparison, the replay is a segment of the original chart on
the admitted chart. Its coordinate changes keep the inputs added by the
admitted comparison and, at the shifted positions, every input the block
itself keeps. The anchors of the admitted chart are kept, the old names
keep their slots, and the literal factors are the zero extensions of
those of the block.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,383–401,636–685`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A block replayed on an admitted chart of its first stage is a
segment of the original chart, given the start of the composite
comparison. -/
theorem Segment.replay_block_segment [flag : Retention.StoreFlag] {X W W' J : Endpoint source} (Q : Segment X W W')
    (replayable : ∀ c ∈ Q.changes, c.Replayable) {v : ℕ → ℕ} (aligned : W.AnchorsKeptAlong W' Q.earlier v)
    (paired : Instruction.SelectsBeforeCorrectionsUpToCuts (W'.instructions.drop W.path.length))
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    (p : Retention W J) (hv : StrictMono v) (adm : p.Admitted (W.indexAt W' Q.earlier ∘ v))
    (initial : (Q.retention.compose p).Starts (Q.clock ∘ (W.indexAt W' Q.earlier ∘ v))) :
    Reached source fun K => ∃ (G : Segment X J K) (out : Retention W' K) (u : ℕ → ℕ),
      G.retention = Q.retention.compose p ∧ G.clock = Q.clock ∘ (W.indexAt W' Q.earlier ∘ v) ∧
      G.changes.length = Q.changes.length ∧ (∀ c ∈ G.changes, c.Structural) ∧
      (∀ c ∈ G.changes, c.Replayable) ∧ G.shape.length = Q.shape.length ∧
      List.Forall₂ Shape.Replayed Q.shape G.shape ∧
      (∀ a < J.n - W.n, ∀ sh ∈ G.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
      (∀ a, (∀ sh ∈ Q.shape, sh.keeps (.ordinary a) (.ordinary a)) →
        ∀ sh ∈ G.shape, sh.keeps (.ordinary (J.n - W.n + a)) (.ordinary (J.n - W.n + a))) ∧
      J.AnchorsKept K G.earlier ∧ StrictMono u ∧ out.Admitted (v ∘ u) ∧ out.sameInsertion p ∧
      out.KeepsAddedAt J u ∧ J.indexAt K G.earlier = u ∧
      (∀ j : Fin (W.d+1), (out.slot (Fin.castLE (Nat.succ_le_succ Q.earlier.d_le) j)).val = (p.slot j).val) ∧
      G.literalFactors = ((W'.instructions.drop W.path.length).flatMap (Instruction.literalExponents W.m)).map
        (Hilbert16.FlagSequences.extendScaleCoefficient p.node) ∧
      p.ClosesTo out (W.indexAt W' Q.earlier ∘ v) (v ∘ u) ∧
      ∃ js, p.Trace out (W'.instructions.drop W.path.length) js := by
  apply Reached.elim (Retention.Admitted.replay_block_kept Q.earlier hv aligned adm calculus arrays paired)
  rintro K ⟨out,u,hu,admOut,ins,keepOut,closedOut,g,time,kept,js,trace⟩
  have trace₀ := trace
  have flat : W'.instructions.drop W.path.length = Q.changes.flatMap Change.instructions := by
    rw [← Q.expands,show W.path.length = W.instructions.length by simp [Endpoint.instructions],
      List.drop_left]
  have lits := trace.literals (rfl : W.m = W.m) (rfl : J.m = J.m) p.node HEq.rfl
  have names (j : Fin (W.d+1)) :
      (out.slot (Fin.castLE (Nat.succ_le_succ Q.earlier.d_le) j)).val = (p.slot j).val := by
    have own : p.NameAt j.val (p.slot j).val := fun x hx => by rw [Fin.ext hx]
    exact trace.nameAt (Nat.lt_succ_iff.mp j.isLt) own _ rfl
  rw [flat] at trace
  obtain ⟨cs,eq,struct,reps,shapes,length,keep,move,replayed⟩ :=
    Change.replay_traced_list Q.changes replayable trace (rfl : J.n-W.n = J.n-W.n) rfl rfl
  obtain ⟨hK,_,hm,hk⟩ := trace.instructions
  let G : Segment X J K := {
    retention := Q.retention.compose p
    clock := Q.clock ∘ (W.indexAt W' Q.earlier ∘ v)
    initial := initial
    earlier := g
    sameFlag := hm.symm
    sameFree := hk.symm
    changes := cs
    expands := by rw [eq,hK] }
  refine K.reached _ ⟨G,out,u,rfl,rfl,length,struct,reps,shapes.symm,replayed,keep,move,kept,hu,admOut,ins,keepOut,time,
    names,?_,closedOut,js,trace₀⟩
  change (cs.flatMap Change.instructions).flatMap (Instruction.literalExponents J.m) = _
  rw [eq,lits]

#print axioms Segment.replay_block_segment

end Hilbert16.CleanRoom
