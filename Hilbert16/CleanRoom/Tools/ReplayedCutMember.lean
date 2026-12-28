import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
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
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CopiedStartRoom
import Hilbert16.CleanRoom.Tools.LiftedMemberJacobian
import Hilbert16.CleanRoom.Tools.LiftedMemberLayout
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.ReplayedMemberCut
import Hilbert16.CleanRoom.Tools.ReplayedMemberRecords
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.StartedReplayCut
import Hilbert16.CleanRoom.Tools.TraceReplayedSegment
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The replayed member after its final cut

A closed block whose corrections follow selections and
which stores its records, replayed on an admitted strict closed realization of
its start which adds one ordinary input, and followed by a final selection and
product cut of the end of the replay: the result is a member which keeps the
active part, hits the physical chart exactly through the block and the end
comparison, and carries the layout of the block with the added input as its
exogenous input and the records of the block placed by the realization.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:84–98,233–269,636–673,935–937`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A selection and a product cut, read on the flag of another chart, need no
admission. -/
theorem Segment.validChange_cast_select_narrow {X I E : Endpoint source} (C : Segment X I E) (j : ℕ)
    {m' k' : ℕ} (hm : m' = I.m) (hk : k' = I.k) (c' : Change m' k')
    (h : c' = .select ∨ ∃ (n' : ℕ) (O : Set (Space n')) (F : Set (Space k')), c' = .narrow O F) :
    C.validChange j (Change.cast hm hk c') := by
  subst hm
  subst hk
  rcases h with rfl | ⟨n',O,F,rfl⟩ <;> exact True.intro

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The replayed member of a closed block on an admitted strict closed
realization of its start, followed by its final cut. -/
theorem Segment.replayed_cut_member (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {X I V J : Endpoint source} (B : Segment X I V) {r : ℕ} (L : Layout B 0 r) (hits : B.Hits)
    (stores : B.StoresRecords) (closed : B.retention.Closed B.clock)
    (paired : Instruction.SelectsBeforeCorrections (V.instructions.drop I.path.length))
    (noRestrict : ∀ c ∈ B.changes, ∀ i ∈ c.instructions, ∀ l, i ≠ .restrict l)
    {p : Retention I J} {v : ℕ → ℕ} (hv : StrictMono v) (h : p.Admitted (I.indexAt V B.earlier ∘ v))
    (through : p.ClosedThrough (I.indexAt V B.earlier ∘ v) true) (count : I.d = J.d)
    (valid : ∀ i c, B.changes[i]? = some c → B.validChange i c)
    (hJ : J.n = I.n + 1) (hJk : J.k = I.k) (w : StageWidth J) :
    Reached source fun E => ∃ (K : Endpoint source) (C : Segment X J K) (out : Retention V K)
      (S : Segment V K E) (M : Layout (C.extend S.suffix) 1 r) (u t : ℕ → ℕ),
      StrictMono u ∧ out.Admitted (v ∘ u) ∧ out.sameInsertion p ∧ out.KeepsAddedAt J u ∧
      C.retention = B.retention.compose p ∧ C.clock = B.clock ∘ (I.indexAt V B.earlier ∘ v) ∧
      J.indexAt K C.earlier = u ∧
      List.Forall₂ (LiftedReplay source (K.n - V.n) p.free) B.changes C.changes ∧
      S.retention = out ∧ S.clock = v ∘ u ∧ S.Hits ∧ E.n = K.n ∧ E.k = K.k ∧ StrictMono t ∧
      S.index = (v ∘ u) ∘ t ∧ (∃ (O : Set (Space K.n)) (F : Set (Space K.k)), S.changes = [.select, .narrow O F]) ∧
      KeepsActive B [] p (I.indexAt V B.earlier ∘ v) w (C.extend S.suffix) ∧
      (C.extend S.suffix).Hits ∧ (C.extend S.suffix).index = B.index ∘ S.index ∧
      (∀ x ∈ E.field.core.realDomain, (C.extend S.suffix).input x = B.input (S.input x)) ∧
      (∀ i, M.records i = p.position (L.records i)) ∧ (∀ i, (M.exogenous i).val = 0) ∧
      (∀ j c, (C.extend S.suffix).changes[j]? = some c → (C.extend S.suffix).validChange j c) ∧
      (∀ {ρ : ℕ → ℝ} {loss : ℕ}, (∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1) →
        L.JacobianBound id L.anchor ρ loss → M.JacobianBound id M.anchor (ρ ∘ S.index) loss) := by
  apply Reached.elim (Segment.replayed_member solved calculus arrays B closed paired noRestrict hv h
    through count w valid)
  rintro K ⟨C,out,u,hu,adm,ins,added,ret,clk,time,keeps,lifted,names,maps,validC⟩
  have size : J.n - I.n = K.n - V.n := ins.2.2.2
  have leK : V.n ≤ K.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding out.ordinary
  have hK : K.n = V.n + 1 := by omega
  have hKk : K.k = V.k := by
    have := C.sameFree
    have := B.sameFree
    omega
  have length : C.changes.length = B.changes.length := lifted.length_eq.symm
  -- the comparison of the two ends reads the old names of the member
  have nodes (i : Fin X.m) : (C.retention.node i).val = (out.node (B.oldNode i)).val := by
    rw [ret]
    exact embedding_val_at_cast B.sameFlag C.sameFlag ins.1 (B.retention.node i) (B.oldNode i) rfl
  have frees (i : Fin X.k) : (C.retention.free i).val = (out.free (B.oldFree i)).val := by
    rw [ret]
    exact embedding_val_at_cast B.sameFree C.sameFree ins.2.1 (B.retention.free i) (B.oldFree i) rfl
  have slots (j : Fin (X.d+1)) :
      (C.retention.slot j).val = (out.slot (B.outputSlot j hits.slots)).val := by
    rw [ret]
    exact (names (B.retention.slot j)).symm
  have clock : ∀ᶠ a in atTop, C.index a = B.index ((v ∘ u) a) := by
    refine Eventually.of_forall fun a => ?_
    change C.clock (J.indexAt K C.earlier a) = B.clock (I.indexAt V B.earlier (v (u a)))
    rw [clk,time]
    rfl
  have compare : out.AlongFree (fun x => C.input x = B.input (out.project x)) := by
    intro W
    filter_upwards [maps W] with a ha hf
    filter_upwards [ha hf] with x hx
    change C.retention.project (J.inputAt K C.earlier x) =
      B.retention.project (I.inputAt V B.earlier (out.project x))
    rw [ret,Retention.compose_project,Function.comp_apply,hx]
  obtain ⟨t,ht,O,F,cut,keep,S,Sret,Sclock,Shits,Sstart,Sindex,Schanges,fullHits,fullClock,fullMap,_,_⟩ :=
    Segment.replay_hits_with_cut_compared B hits C out (v ∘ u) adm.toReplays.cutReplays nodes frees slots
      clock compare (fun _ => True) (fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => trivial)
  have quiet (c) (hc : c ∈ S.suffix.changes) : c.shape = none ∧ c ≠ .adjust := by
    change c ∈ S.changes at hc
    rw [Schanges] at hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨rfl,by simp⟩
    · exact ⟨rfl,by simp⟩
  have keeps' := keeps.extend_quiet length S.suffix (S.suffix.quietPrelude_of_quiet quiet)
  have records₀ := Segment.replayed_bounded_records L stores h.passive size
    (lifted.imp fun _ _ h => ⟨h.1,h.2.1⟩) C ⟨[],by rw [List.append_nil]⟩
  have records₁ := Segment.replayed_bounded_records L stores h.passive size
    (lifted.imp fun _ _ h => ⟨h.1,h.2.1⟩) (C.extend S.suffix) ⟨_,Segment.extend_changes _ _⟩
  let M₀ : Layout C 1 r := L.liftedMember out hJ hJk hK hKk h.passive adm.passive ins ret lifted records₀
  let M : Layout (C.extend S.suffix) 1 r := M₀.extendQuiet S.suffix rfl rfl (fun c hc => (quiet c hc).1)
    (fun i j eq => records₁ i j eq)
  have readS (x : Space (K.n + K.k)) : S.input x = fun l => x (out.position l) := by
    unfold Segment.input
    rw [Sret,Sstart,id_eq,out.project_eq]
    funext l
    exact coordinateSelector_apply _ _ _
  have jacobian : ∀ {ρ : ℕ → ℝ} {loss : ℕ}, (∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1) →
      L.JacobianBound id L.anchor ρ loss → M.JacobianBound id M.anchor (ρ ∘ S.index) loss := by
    intro ρ loss unit bound
    refine Layout.lifted_jacobian L M (fun l => out.position l) ?_ ?_ Shits.strict
      (fun a => congrFun fullClock a) ?_ fullHits hits ?_ unit bound
    · intro j
      exact liftedPerm_ordinary L.perm out.positionEmbedding (by omega) (Fin.castAdd K.k ⟨0, by omega⟩)
        (adm.passive.zero_not_mem_embedding hK) j
    · intro j
      exact liftedPerm_free L.perm out.positionEmbedding (by omega) (Fin.castAdd K.k ⟨0, by omega⟩)
        (adm.passive.zero_not_mem_embedding hK) j
    · intro x hx
      rw [fullMap x hx,readS]
    · refine Eventually.of_forall fun a => ?_
      rw [← readS,Shits.exact_hit]
  have validM : ∀ j c, (C.extend S.suffix).changes[j]? = some c → (C.extend S.suffix).validChange j c := by
    intro j c hc
    by_cases lt : j < C.changes.length
    · rw [Segment.extend_getElem? C S.suffix lt] at hc
      exact (Segment.extend_validChange C S.suffix lt.le c).mpr (validC j c hc)
    · obtain ⟨i,rfl⟩ : ∃ i, j = C.changes.length + i := ⟨j - C.changes.length,by omega⟩
      rw [Segment.extend_getElem?_tail C S.suffix i] at hc
      obtain ⟨c',hc',rfl⟩ := Option.map_eq_some_iff.mp hc
      have mem : c' ∈ S.changes := List.mem_of_getElem? hc'
      rw [Schanges] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      exact (C.extend S.suffix).validChange_cast_select_narrow _ _ _ c'
        (mem.imp id fun h => ⟨K.n,O,F,h⟩)
  exact (K.selectedCut ht cut keep).endpoint.reached _ ⟨K,C,out,S,M,u,t,hu,adm,ins,added,ret,clk,time,lifted,Sret,Sclock,Shits,rfl,rfl,ht,Sindex,
    ⟨O,F,Schanges⟩,keeps',fullHits,fullClock,fullMap,fun _ => rfl,fun _ => rfl,validM,jacobian⟩

#print axioms Segment.replayed_cut_member

end Hilbert16.CleanRoom
