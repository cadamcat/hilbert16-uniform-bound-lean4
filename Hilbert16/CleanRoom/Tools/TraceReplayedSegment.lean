import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.BlockRoom
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.ReplayBlockAnchors
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.ReplayedRegularBlock
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.StagedPairedReplay
import Hilbert16.CleanRoom.Tools.StagedTraceReceipts
import Hilbert16.CleanRoom.Tools.TraceChangeLift
import Hilbert16.CleanRoom.Tools.TraceMaps
import Hilbert16.PackageProofs.OrdinaryPromotion.ExponentTransport
/-! # A block replayed along a trace, one change for each change

A trace replays operation by operation, each replayed operation the same
literal operation on the enlarged flag, with a store for each store. Without a
restriction among the replayed operations it is a list of lifted instructions
on the fixed enlarged flag, and the completed changes of a block replayed along
it regroup into changes of the same kinds: the replay of the block is a
calculation on the replaying chart with one change for each change of the
block, of every kind.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,636–659,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Retention.Trace

/-- A trace without restrictions, from charts with the same scalar names, is a
list of lifted instructions on the fixed enlarged flag. -/
theorem lifted {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'}
    {is js : List Instruction} (tr : p.Trace r is js) :
    (∀ i ∈ is, ∀ l, i ≠ .restrict l) → E.d = D.d →
      List.Forall₂ (LiftedInstruction source (D.n - E.n) D.m D.k) is js := by
  induction tr with
  | nil => intro _ _; exact .nil
  | @cons E D E₁ D₁ E' D' p q r i j is js actual passive record rest ih =>
    intro noR count
    have size : D₁.n - E₁.n = D.n - E.n := record.2.2.1.2.2.2.symm
    have counts := record.2.1.counts
    have count' : E₁.d = D₁.d := by
      by_cases hab : ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f
      · obtain ⟨d,N,M,K,f,hf⟩ := hab
        have st := record.1
        rw [hf] at st
        obtain ⟨_,_,_,_,hj⟩ := Retention.step_absorb_map st
        rw [actual.names_absorb hf, record.2.1.names_absorb hj, count]
      · have hi : ∀ (d N M K : ℕ) (f : PacketFormula d N M K), i ≠ .absorb f :=
          fun d N M K f h => hab ⟨d,N,M,K,f,h⟩
        have hj : ∀ (d N M K : ℕ) (f : PacketFormula d N M K), j ≠ .absorb f := by
          intro d N M K f h
          obtain ⟨_,_,_,_,f',h'⟩ := Retention.step_absorb_of_new record.1 h
          exact hi _ _ _ _ f' h'
        rw [actual.names_other hi, record.2.1.names_other hj, count]
    have tail := ih (fun x hx => noR x (List.mem_cons_of_mem _ hx)) count'
    rw [size, counts.1, counts.2] at tail
    exact .cons ⟨E, D, E₁, D₁, p, passive, rfl, rfl, rfl, record.1, actual, record.2.1, count⟩ tail
  | selected _ _ _ _ _ _ _ _ =>
    intro noR _
    exact (noR _ (List.mem_cons.mpr (Or.inl rfl)) _ rfl).elim

/-- The completed changes of a block replayed along a trace from a comparison of
its start are changes of the replaying chart, one for each change of the block,
with the same literal operations. -/
theorem replayed_segment {X I V J K : Endpoint source} (B : Segment X I V) {q : Retention I J}
    {out : Retention V K} {js : List Instruction}
    (tr : q.Trace out (V.instructions.drop I.path.length) js)
    (noRestrict : ∀ c ∈ B.changes, ∀ i ∈ c.instructions, ∀ l, i ≠ .restrict l)
    (count : I.d = J.d) (later : J.Earlier K) {u : ℕ → ℕ}
    (start : (B.retention.compose q).Starts (B.clock ∘ u)) :
    ∃ C : Segment X J K, C.retention = B.retention.compose q ∧ C.clock = B.clock ∘ u ∧
      C.earlier = later ∧
      List.Forall₂ (fun c d => LiftedRetestedChange source (K.n - V.n) c d ∧
        LiftedResidual (K.n - V.n) q.free c d ∧ LiftedPromotion q.free c d) B.changes C.changes := by
  have drop : V.instructions.drop I.path.length = B.changes.flatMap Change.instructions := by
    rw [← B.expands, show I.path.length = I.instructions.length from (List.length_map _).symm,
      List.drop_left]
  rw [drop] at tr
  obtain ⟨hK, _, hm, hk⟩ := tr.instructions
  have size := tr.size
  have matched := tr.lifted (by
      intro i hi l
      obtain ⟨c, hc, hic⟩ := List.mem_flatMap.mp hi
      exact noRestrict c hc i hic l) count
  rw [← size] at matched
  obtain ⟨cs, build, paired⟩ := Change.replay_retested_list q.free B.changes js matched
  have expands : J.instructions ++ cs.flatMap Change.instructions = K.instructions := by
    rw [build, hK]
  exact ⟨{ retention := B.retention.compose q
           clock := B.clock ∘ u
           initial := start
           earlier := later
           sameFlag := hm.symm
           sameFree := hk.symm
           changes := cs
           expands := expands }, rfl, rfl, rfl, paired⟩

end Retention.Trace

/-- A member which replays the completed active block, one change for each
change, and adds nothing after it, keeps the active part: its start is the
realization of the start of the block, its end is the end of the replay, and
no pending coordinate change remains. -/
theorem Segment.keepsActive_of_replay {X I V J E : Endpoint source} {B : Segment X I V}
    {C : Segment X J E} {p : Retention I J} {s : ℕ → ℕ} {w : StageWidth J}
    (length : C.changes.length = B.changes.length) (clock : C.clock = B.clock ∘ s)
    (retention : C.retention = B.retention.compose p)
    (g : Retention V E) (sub : ℕ → ℕ) (start : g.Starts sub) (gn : HEq g.node p.node)
    (gf : HEq g.free p.free)
    (names : ∀ j : Fin (I.d+1),
      (g.slot (Fin.castLE (Nat.succ_le_succ B.earlier.d_le) j)).val = (p.slot j).val) :
    KeepsActive B [] p s w C := by
  refine ⟨clock, fun i => by rw [retention]; rfl, fun i => by rw [retention]; rfl,
    fun i => by rw [retention]; rfl, fun i => by rw [retention]; rfl, ?_⟩
  apply E.reached
  refine ⟨C.earlier, Or.inl rfl, g, sub, start, gn, gf, names, ?_, B.changes.length,
    Segment.QuietPrelude.refl (le_of_eq length.symm), ?_, Or.inl ?_⟩
  · rw [← length]
    exact C.stage_last.symm
  · rw [← length, List.drop_length]
    exact .nil
  · rw [← length, List.drop_length]
    rfl

/-- Every scalar name of the old chart keeps its position through a trace. -/
theorem Retention.Trace.slots {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'}
    {is js : List Instruction} (tr : p.Trace r is js) :
    ∀ x : Fin (E.d+1), ∃ y : Fin (E'.d+1), y.val = x.val ∧ (r.slot y).val = (p.slot x).val := by
  induction tr with
  | nil => intro x; exact ⟨x, rfl, rfl⟩
  | cons _ _ record _ ih =>
    intro x
    obtain ⟨y, hy, hs⟩ := record.2.2.2.2.1 x
    obtain ⟨z, hz, hzs⟩ := ih y
    exact ⟨z, hz.trans hy, hzs.trans hs⟩
  | selected _ _ _ _ slots _ _ ih =>
    intro x
    obtain ⟨z, hz, hzs⟩ := ih x
    exact ⟨z, hz, hzs.trans (slots x)⟩

set_option maxHeartbeats 2000000 in
/-- A closed block whose corrections follow selections, replayed on an
admitted strict closed realization of its start: the replay is a member with
one change for each change of the block, of every kind, which keeps the active
part. -/
theorem Segment.replayed_member (solved : SolvedRoomCofinal source)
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
      (∀ i c, C.changes[i]? = some c → C.validChange i c) := by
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
  refine K.reached _ ⟨C, out, u, hu, adm, ins, added, ret, clk, earlier ▸ time,
    Segment.keepsActive_of_replay length clk ret out (v ∘ u) adm.starts ins.1.symm ins.2.1.symm names, lifted,
    names, by rw [earlier]; exact tr.maps B.earlier g, validC⟩

#print axioms Retention.Trace.lifted
#print axioms Retention.Trace.replayed_segment
#print axioms Segment.keepsActive_of_replay
#print axioms Retention.Trace.slots
#print axioms Segment.replayed_member

end Hilbert16.CleanRoom
