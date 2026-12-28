import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.StagedPairedReplay
import Hilbert16.CleanRoom.Tools.StagedTraceReceipts
import Hilbert16.CleanRoom.Tools.TraceMaps
import Hilbert16.CleanRoom.Tools.TraceReplayedSegment
/-! # The replayed member with its paired steps

A staged replay pairs every operation of the old continuation with the
operation of the new one at the same position, through the running comparison
of the two charts at that position, which has the insertion of the final
comparison; before an operation other than a correction it is closed through
its stage. The replayed member of a closed block keeps these pairs, so the
stores of the member are read against the stores of the block.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–118,233–289`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Retention.StagedTrace

variable {flag : StoreFlag} {Cond : Bool → Prop}

/-- The running comparison at every position of a staged replay without
restrictions compares the two charts there and pairs the two operations; it is
at its stage before an operation other than a correction. -/
theorem step_at {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'}
    {is js : List Instruction} (tr : p.StagedTrace Cond r is js) (hr : r.Passive)
    (noR : ∀ i ∈ is, ∀ l, i ≠ .restrict l) :
    ∀ (t : ℕ) (x y : Instruction), is[t]? = some x → js[t]? = some y →
      ∃ (U W : Endpoint source) (g : Retention U W), U = E'.atStep (E.path.length + t) ∧
        W = D'.atStep (D.path.length + t) ∧ r.sameInsertion g ∧ g.step x y ∧ (x.Staged → g.StagedAt Cond) := by
  revert hr noR
  induction tr with
  | nil p =>
    intro _ _ t x y hx
    simp at hx
  | @cons E D E₁ D₁ E' D' p q r i j is js actual passive record staged rest ih =>
    intro hr noR t x y hx hy
    obtain ⟨o₂,n₂⟩ := rest.toTrace.earlier
    cases t with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hx hy
      subst hx hy
      refine ⟨E,D,p,?_,?_,Retention.sameInsertion_trans (rest.insertion hr) record.2.2.1,record.1,staged⟩
      · exact ((actual.earlier.trans o₂).atStep_length).symm
      · exact ((record.2.1.earlier.trans n₂).atStep_length).symm
    | succ t =>
      simp only [List.getElem?_cons_succ] at hx hy
      obtain ⟨U,W,g,hU,hW,ins,step,st⟩ :=
        ih hr (fun i hi => noR i (List.mem_cons_of_mem _ hi)) t x y hx hy
      have lenE : E₁.path.length = E.path.length + 1 := by
        have := congrArg List.length actual.instructions
        simpa [Endpoint.instructions] using this
      have lenD : D₁.path.length = D.path.length + 1 := by
        have := congrArg List.length record.2.1.instructions
        simpa [Endpoint.instructions] using this
      refine ⟨U,W,g,?_,?_,ins,step,st⟩
      · rw [hU,lenE]
        congr 1
        omega
      · rw [hW,lenD]
        congr 1
        omega
  | selected _ _ _ _ _ _ _ _ =>
    intro _ noR
    exact absurd rfl (noR _ List.mem_cons_self _)

end Retention.StagedTrace

set_option maxHeartbeats 2000000 in
/-- `Segment.replayed_member` with the paired operations: at every position of
the replayed continuation the running comparison pairs the operation of the
block with that of the member, with the node map of the realization, and is
closed through its stage before an operation other than a correction. -/
theorem Segment.replayed_member_staged (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {X I V J : Endpoint source} (B : Segment X I V) (closed : B.retention.Closed B.clock)
    (paired : Instruction.SelectsBeforeCorrections (V.instructions.drop I.path.length))
    (noRestrict : ∀ c ∈ B.changes, ∀ i ∈ c.instructions, ∀ l, i ≠ .restrict l)
    {p : Retention I J} {v : ℕ → ℕ} (hv : StrictMono v) (h : p.Admitted (I.indexAt V B.earlier ∘ v))
    (through : p.ClosedThrough (I.indexAt V B.earlier ∘ v) true) (count : I.d = J.d) (w : StageWidth J)
    (valid : ∀ i c, B.changes[i]? = some c → B.validChange i c) :
    Reached source fun K => ∃ (C : Segment X J K) (out : Retention V K) (u : ℕ → ℕ),
      StrictMono u ∧ out.Admitted (v ∘ u) ∧ out.sameInsertion p ∧ out.KeepsAddedAt J u ∧
      C.retention = B.retention.compose p ∧ C.clock = B.clock ∘ (I.indexAt V B.earlier ∘ v) ∧
      J.indexAt K C.earlier = u ∧
      KeepsActive B [] p (I.indexAt V B.earlier ∘ v) w C ∧
      List.Forall₂ (fun c d => LiftedRetestedChange source (K.n - V.n) c d ∧
        LiftedResidual (K.n - V.n) p.free c d ∧ LiftedPromotion p.free c d) B.changes C.changes ∧
      (∀ j : Fin (I.d+1),
        (out.slot (Fin.castLE (Nat.succ_le_succ B.earlier.d_le) j)).val = (p.slot j).val) ∧
      out.AlongFree (fun x => p.project (J.inputAt K C.earlier x) = I.inputAt V B.earlier (out.project x)) ∧
      (∀ i c, C.changes[i]? = some c → C.validChange i c) ∧
      ∀ (t : ℕ) (x y : Instruction), (V.instructions.drop I.path.length)[t]? = some x →
        (K.instructions.drop J.path.length)[t]? = some y →
        ∃ (U W : Endpoint source) (g : Retention U W), U = V.atStep (I.path.length + t) ∧
          W = K.atStep (J.path.length + t) ∧ HEq g.node p.node ∧ g.step x y ∧
          (x.Staged → ∃ s, g.ClosedThrough s true) := by
  apply Reached.elim (Retention.Admitted.replay_paired_staged B.earlier hv h calculus arrays paired)
  rintro K ⟨out, u, hu, adm, ins, added, ⟨g, time⟩, _, js, str⟩
  have tr := str.toTrace
  have start : (B.retention.compose p).Starts (B.clock ∘ (I.indexAt V B.earlier ∘ v)) :=
    (Retention.Closed.compose_closed solved closed through.closed).starts
  obtain ⟨C, ret, clk, earlier, lifted⟩ := Retention.Trace.replayed_segment B tr noRestrict count g start
  have length : C.changes.length = B.changes.length := lifted.length_eq.symm
  have names : ∀ j : Fin (I.d+1),
      (out.slot (Fin.castLE (Nat.succ_le_succ B.earlier.d_le) j)).val = (p.slot j).val := by
    intro j
    obtain ⟨y, hy, hs⟩ := tr.slots j
    have : y = Fin.castLE (Nat.succ_le_succ B.earlier.d_le) j := Fin.ext hy
    rw [← this]
    exact hs
  have widths : out.BoundaryWidthsWith B C (fun _ g => g.EdgeBackgrounds) :=
    str.boundaryWidths solved B C adm.passive noRestrict tr.instructions.1
      (lifted.imp fun _ _ h => h.1) ⟨true, through⟩
  have validC := Retention.BoundaryWidthsWith.lifted_admission widths p ins ret lifted valid calculus
  have noR : ∀ i ∈ V.instructions.drop I.path.length, ∀ l, i ≠ .restrict l := by
    intro i hi l
    rw [← B.expands, ← show I.instructions.length = I.path.length from List.length_map _, List.drop_left] at hi
    obtain ⟨c, hc, hic⟩ := List.mem_flatMap.mp hi
    exact noRestrict c hc i hic l
  have hjs : js = K.instructions.drop J.path.length := by
    rw [tr.instructions.1, ← show J.instructions.length = J.path.length from List.length_map _, List.drop_left]
  have positions : ∀ (t : ℕ) (x y : Instruction), (V.instructions.drop I.path.length)[t]? = some x →
      (K.instructions.drop J.path.length)[t]? = some y →
      ∃ (U W : Endpoint source) (g : Retention U W), U = V.atStep (I.path.length + t) ∧
        W = K.atStep (J.path.length + t) ∧ HEq g.node p.node ∧ g.step x y ∧
        (x.Staged → ∃ s, g.ClosedThrough s true) := by
    intro t x y hx hy
    rw [← hjs] at hy
    obtain ⟨U,W,g',hU,hW,ins',step,st⟩ := str.step_at adm.passive noR t x y hx hy
    exact ⟨U,W,g',hU,hW,ins'.1.trans ins.1.symm,step,fun hs => (st hs).2.2 true through⟩
  refine K.reached _ ⟨C, out, u, hu, adm, ins, added, ret, clk, earlier ▸ time,
    Segment.keepsActive_of_replay length clk ret out (v ∘ u) adm.starts ins.1.symm ins.2.1.symm names, lifted,
    names, by rw [earlier]; exact tr.maps B.earlier g, validC, positions⟩

#print axioms Retention.StagedTrace.step_at
#print axioms Segment.replayed_member_staged

end Hilbert16.CleanRoom
