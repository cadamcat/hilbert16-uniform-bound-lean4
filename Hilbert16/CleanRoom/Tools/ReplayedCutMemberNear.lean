import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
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
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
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
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AnchorFreeNear
import Hilbert16.CleanRoom.Tools.BlockStartRoom
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CopiedStartRoom
import Hilbert16.CleanRoom.Tools.FirstChartRoom
import Hilbert16.CleanRoom.Tools.LiftedMemberJacobian
import Hilbert16.CleanRoom.Tools.LiftedMemberLayout
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.PassiveResidualSquare
import Hilbert16.CleanRoom.Tools.PlanRealization
import Hilbert16.CleanRoom.Tools.PromotionFinalRoom
import Hilbert16.CleanRoom.Tools.ReplayedCutMember
import Hilbert16.CleanRoom.Tools.ReplayedMemberCharges
import Hilbert16.CleanRoom.Tools.ReplayedMemberCut
import Hilbert16.CleanRoom.Tools.ReplayedMemberCutNear
import Hilbert16.CleanRoom.Tools.ReplayedMemberRecords
import Hilbert16.CleanRoom.Tools.ReplayedMemberStaged
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.StagedPairedReplay
import Hilbert16.CleanRoom.Tools.StartedReplayCut
import Hilbert16.CleanRoom.Tools.UnitAtComparison
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The replayed member after its final cut, read on the block

The member which replays a block on a realization of its start which adds one
ordinary input, followed by its final cut, reads the block exactly on its whole
room: its square is the square of the block with an identity block for the
added input, its output is the output of the block, and its start reads the
start of the block through the realization. Near its anchors its room contains
every point of the room of the replay whose retained free inputs are admitted,
so it has the power room of the block with only the free inputs of the start of
the block fixed.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:84–98,233–269,636–673,935–937`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- An admitted realization of the end of a block has the power room of the
block, with only the free inputs of the block start fixed, given by any
placement of those free inputs which carries the original free inputs; its
points there have admitted retained free inputs. -/
theorem Retention.Admitted.room_of_block_free {Z I J : Endpoint source} (free : Fin Z.k → Fin I.k)
    (original : ∀ i, free (Z.oldFree i) = I.oldFree i)
    {p : Retention I J} {s : ℕ → ℕ} (adm : p.Admitted s) {ρ : ℕ → ℝ}
    (small : Tendsto ρ atTop (𝓝 0)) {pw : ℕ} (one : 1 ≤ pw)
    (block : RoomIn (I.anchors.point ∘ s) ρ pw (frozenSlice free (I.anchors.point ∘ s))
      I.field.core.realDomain) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in atTop,
      ∀ x ∈ region J.anchors.point ρ pw (frozenSlice (fun j => p.free (free j)) J.anchors.point) c a,
        x ∈ J.field.core.realDomain ∧ p.FreeAdmitted x := by
  obtain ⟨ε, hε, near⟩ := p.room_near_anchors rfl J.first_k adm.cuts
  obtain ⟨c, hc, ev⟩ := block
  have h : J.first.Earlier J := J.first_earlier
  obtain ⟨hk', close⟩ := h.anchor_free_near
  obtain ⟨_, same⟩ := h.oldFree
  have closeAll : ∀ᶠ a in atTop, ∀ l : Fin J.k,
      |J.first.anchors.point (J.first.indexAt J h a) (Fin.natAdd J.first.n (Fin.cast hk'.symm l)) -
        J.anchors.point a (Fin.natAdd J.n l)| < 1/2 := by
    rw [eventually_all]
    intro l
    filter_upwards [Metric.tendsto_nhds.mp (close l) (1/2) (by norm_num)] with a ha
    rwa [Real.dist_eq, sub_zero] at ha
  have radius : Tendsto (fun a => c * ρ a ^ pw) atTop (𝓝 0) := by
    have h1 := (small.pow pw).const_mul c
    rwa [zero_pow (by omega : pw ≠ 0), mul_zero] at h1
  have fs : J.FirstSlice := J.firstSlice
  unfold Endpoint.FirstSlice at fs
  have slice := (Endpoint.indexAt_strictMono h).tendsto_atTop.eventually fs
  refine ⟨c, hc, ?_⟩
  filter_upwards [near, ev, closeAll, slice,
    radius.eventually (gt_mem_nhds (lt_min hε (by norm_num : (0 : ℝ) < 1/2)))]
    with a hnear hev hclose hslice hrad x hx
  obtain ⟨dx, frozen⟩ := hx
  have dx' : dist x (J.anchors.point a) < c * ρ a ^ pw := mem_ball.mp dx
  have tiny : dist x (J.anchors.point a) < min ε (1/2) := dx'.trans hrad
  have hit := adm.toReplays.hits a
  have admitted : p.FreeAdmitted x := by
    unfold Retention.FreeAdmitted
    let z : Space (I.n + I.k) :=
      Fin.append (I.field.ordinaryInput (p.project (J.anchors.point a))) (I.field.freeInput (p.project x))
    have zin : z ∈ region (I.anchors.point ∘ s) ρ pw (frozenSlice free (I.anchors.point ∘ s)) c a := by
      refine ⟨?_, ?_⟩
      · change z ∈ ball (I.anchors.point (s a)) (c * ρ a ^ pw)
        rw [← hit, mem_ball, dist_pi_lt_iff (lt_of_le_of_lt dist_nonneg dx')]
        intro l
        refine Fin.addCases (fun o => ?_) (fun f => ?_) l
        · simp only [z, Fin.append_left, RealPacketField.ordinaryInput, dist_self]
          exact lt_of_le_of_lt dist_nonneg dx'
        · simp only [z, Fin.append_right, RealPacketField.freeInput, Retention.project]
          exact (dist_le_pi_dist x (J.anchors.point a) _).trans_lt dx'
      · intro j
        change z (Fin.natAdd I.n (free j)) = I.anchors.point (s a) (Fin.natAdd I.n (free j))
        rw [← hit]
        simp only [z, Fin.append_right, RealPacketField.freeInput, Retention.project]
        exact frozen j
    have inFree := ((I.field.core.real_domain_product z).mp (hev zin)).2
    have eqz : (fun j => z (Fin.natAdd I.n j)) = I.field.freeInput (p.project x) := by
      funext j
      simp only [z, Fin.append_right]
    rwa [eqz] at inFree
  refine ⟨hnear x (tiny.trans_le (min_le_left _ _)) ?_ admitted, admitted⟩
  · apply hslice
    · rw [dist_pi_lt_iff one_pos]
      intro j
      rw [Real.dist_eq]
      have e1 : |x (Fin.natAdd J.n (Fin.cast J.first_k j)) -
          J.anchors.point a (Fin.natAdd J.n (Fin.cast J.first_k j))| < 1/2 := by
        have d := dist_le_pi_dist x (J.anchors.point a) (Fin.natAdd J.n (Fin.cast J.first_k j))
        rw [Real.dist_eq] at d
        exact d.trans_lt (tiny.trans_le (min_le_right _ _))
      have e2 := hclose (Fin.cast J.first_k j)
      have cc : Fin.cast hk'.symm (Fin.cast J.first_k j) = j := Fin.ext rfl
      rw [cc, abs_sub_comm] at e2
      have tri := abs_sub_le (x (Fin.natAdd J.n (Fin.cast J.first_k j)))
        (J.anchors.point a (Fin.natAdd J.n (Fin.cast J.first_k j)))
        (J.first.anchors.point (J.first.indexAt J h a) (Fin.natAdd J.first.n j))
      change |x (Fin.natAdd J.n (Fin.cast J.first_k j)) -
        J.first.anchors.point (J.first.indexAt J h a) (Fin.natAdd J.first.n j)| < 1
      linarith
    · intro i
      have castOld : Fin.cast J.first_k (J.first.oldFree i) = J.oldFree i := same i
      have oj : J.oldFree i = p.free (free (Z.oldFree i)) := by rw [original i, p.oldFree i]
      change x (Fin.natAdd J.n (Fin.cast J.first_k (J.first.oldFree i))) =
        J.first.anchors.point (J.first.indexAt J h a) (Fin.natAdd J.first.n (J.first.oldFree i))
      rw [castOld, h.anchor_original_free a i, oj]
      exact frozen (Z.oldFree i)


set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The replayed member of a closed block on an admitted strict closed
realization of its start, followed by its final cut: its square is the square
of the block with an identity block for the added input and its output is the
output of the block, both on its whole room and along the clock of the cut; its
start reads the start of the block through the realization on its whole room;
and near its anchors its room contains every point of the room of the replay
whose retained free inputs are admitted. -/
theorem Segment.replayed_cut_member_near (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {X I V J : Endpoint source} (B : Segment X I V) {r : ℕ} (L : Layout B 0 r) (hits : B.Hits)
    (stores : B.StoresRecords) (closed : B.retention.Closed B.clock)
    (paired : Instruction.SelectsBeforeCorrections (V.instructions.drop I.path.length))
    (noRestrict : ∀ c ∈ B.changes, ∀ i ∈ c.instructions, ∀ l, i ≠ .restrict l)
    {p : Retention I J} {v : ℕ → ℕ} (hv : StrictMono v) (h : p.Admitted (I.indexAt V B.earlier ∘ v))
    (through : p.ClosedThrough (I.indexAt V B.earlier ∘ v) true) (count : I.d = J.d)
    (valid : ∀ i c, B.changes[i]? = some c → B.validChange i c)
    (hJ : J.n = I.n + 1) (hJk : J.k = I.k) (w : StageWidth J)
    {ω : ℕ → ℝ} (ωsmall : Tendsto ω atTop (𝓝 0)) {pw : ℕ} (one : 1 ≤ pw)
    (blockRoom : RoomIn (V.anchors.point ∘ v) ω pw (frozenSlice B.oldFree (V.anchors.point ∘ v))
      V.field.core.realDomain) :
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
        L.JacobianBound id L.anchor ρ loss → M.JacobianBound id M.anchor (ρ ∘ S.index) loss) ∧
      (∀ a, ∀ z ∈ M.domain a, M.square a z =
        Fin.append (L.square (S.index a) (Elimination.sourceBlock z)) (Elimination.unknownBlock z)) ∧
      (∀ a, ∀ z ∈ M.domain a, M.output a z = L.output (S.index a) (Elimination.sourceBlock z)) ∧
      (∀ᶠ a in atTop, Elimination.sourceBlock (M.anchor a) = L.anchor (S.index a)) ∧
      (∀ a z, out.project (S.atStart (M.assemble a z)) = L.assemble (S.index a) (Elimination.sourceBlock z)) ∧
      J.indexAt E (C.extend S.suffix).earlier = u ∘ t ∧
      RoomIn E.anchors.point ((C.extend S.suffix).hitScale ω) pw
        (frozenSlice (C.extend S.suffix).oldFree E.anchors.point) E.field.core.realDomain ∧
      M.ExogenousAnchorsKept ∧
      (∀ {ρ η : ℕ → ℝ}, B.chargesAtHits ρ →
        (∀ a, B.hitScale ρ (S.index a) = (C.extend S.suffix).hitScale η a) →
        (C.extend S.suffix).chargesAtHits η) ∧
      (∀ (j : Fin (X.d+1)) (hj : X.d ≤ E.d), V.UnitAt (B.outputSlot j hits.slots) →
        E.UnitAt ((C.extend S.suffix).outputSlot j hj)) ∧
      (∀ᶠ a in atTop, p.project ((C.extend S.suffix).atStart (E.anchors.point a)) =
        I.inputAt V B.earlier (V.anchors.point (S.index a))) := by
  apply Reached.elim (Segment.replayed_member_staged solved calculus arrays B closed paired noRestrict hv h
    through count w valid)
  rintro K ⟨C,out,u,hu,adm,ins,added,ret,clk,time,keeps,lifted,names,maps,validC,positions⟩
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
  obtain ⟨t,ht,O,F,cut,keep,S,Sret,Sclock,Shits,Sstart,Sindex,Schanges,fullHits,fullClock,fullMap,startAll,ε,hε,
      nearRoom⟩ :=
    Segment.replay_hits_with_cut_compared_near B hits C out (v ∘ u) adm.toReplays.cutReplays nodes frees slots
      clock compare (fun x => p.project (J.inputAt K C.earlier x) = I.inputAt V B.earlier (out.project x)) maps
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
  have ordM : ∀ j : Fin X.n, M.perm (Fin.castAdd X.k (Fin.castAdd 1 j)) =
      (fun l => out.position l) (L.perm (Fin.castAdd X.k j)) := fun j =>
    liftedPerm_ordinary L.perm out.positionEmbedding (by omega) (Fin.castAdd K.k ⟨0, by omega⟩)
      (adm.passive.zero_not_mem_embedding hK) j
  have freeM : ∀ j : Fin X.k, M.perm (Fin.natAdd (X.n + 1) j) =
      (fun l => out.position l) (L.perm (Fin.natAdd X.n j)) := fun j =>
    liftedPerm_free L.perm out.positionEmbedding (by omega) (Fin.castAdd K.k ⟨0, by omega⟩)
      (adm.passive.zero_not_mem_embedding hK) j
  have assembled (a : ℕ) (z : Space (X.n + 1)) :=
    Layout.lifted_assemble L M (fun l => out.position l) ordM freeM (congrFun fullClock a) z
  have compareE : ∀ x ∈ (K.selectedCut ht cut keep).endpoint.field.core.realDomain,
      (C.extend S.suffix).input x = B.input (fun l => x (out.position l)) := fun x hx => by
    rw [fullMap x hx, readS]
  have physEq (a : ℕ) (w : Space X.n) : L.physical a w = L.square a w := by
    funext j
    have index : (Fin.castAdd 0 j : Fin (X.n + 0)) = j := Fin.ext rfl
    change _ = Fin.append (L.physical a w) (Elimination.unknownBlock (n := X.n) (p := 0) w) j
    rw [← index]
    exact (Fin.append_left _ _ _).symm
  have projected (a : ℕ) (z : Space (X.n + 1)) :
      out.project (S.atStart (M.assemble a z)) = L.assemble (S.index a) (Elimination.sourceBlock z) := by
    rw [Sstart, id_eq, out.project_eq]
    funext l
    rw [coordinateSelector_apply]
    exact congrFun (assembled a z) l
  have squareEq : ∀ a, ∀ z ∈ M.domain a, M.square a z =
      Fin.append (L.square (S.index a) (Elimination.sourceBlock z)) (Elimination.unknownBlock z) := by
    intro a z inside
    rw [Layout.square, Layout.physical, compareE _ inside, assembled a z, ← physEq]
    rfl
  have sufStart : S.suffix.atStart = id := Sstart
  have outputEq : ∀ a, ∀ z ∈ M.domain a, M.output a z = L.output (S.index a) (Elimination.sourceBlock z) := by
    intro a z inside
    funext j
    have st : p.project (J.inputAt K C.earlier (M.assemble a z)) =
        I.inputAt V B.earlier (out.project (M.assemble a z)) := by
      have h := startAll (M.assemble a z) inside
      simp only [Sstart, id_eq] at h
      exact h
    have proj := projected a z
    rw [Sstart, id_eq] at proj
    show (C.extend S.suffix).atStart (M.assemble a z) (M.records j) = _
    rw [Segment.extend_atStart, Function.comp_apply, sufStart, id_eq]
    show C.atStart (M.assemble a z) (p.position (L.records j)) =
      I.inputAt V B.earlier (L.assemble (S.index a) (Elimination.sourceBlock z)) (L.records j)
    rw [← proj, ← st, p.project_eq]
    exact (coordinateSelector_apply _ _ _).symm
  have points : ∀ᶠ a in atTop, (fun l => (K.selectedCut ht cut keep).endpoint.anchors.point a (out.position l)) =
      V.anchors.point (S.index a) := by
    refine Eventually.of_forall fun a => ?_
    rw [← readS, Shits.exact_hit]
  have anchorEq : ∀ᶠ a in atTop, Elimination.sourceBlock (M.anchor a) = L.anchor (S.index a) := by
    filter_upwards [points] with a anchors
    funext j
    have read := congrFun anchors (L.perm (Fin.castAdd X.k j))
    have hj := ordM j
    simp only [Elimination.sourceBlock, Layout.anchor] at read ⊢
    rw [hj]
    exact read
  have originalB : ∀ i, B.oldFree (X.oldFree i) = V.oldFree i := by
    intro i
    obtain ⟨_, same⟩ := B.earlier.oldFree
    apply Fin.ext
    show (B.retention.free (X.oldFree i)).val = (V.oldFree i).val
    rw [B.retention.oldFree i, ← same i]
    rfl
  obtain ⟨cK, hcK, roomK⟩ := Retention.Admitted.room_of_block_free B.oldFree originalB adm
    (ωsmall.comp hu.tendsto_atTop) one (blockRoom.reindex hu.tendsto_atTop)
  have indexE : J.indexAt (K.selectedCut ht cut keep).endpoint (C.extend S.suffix).earlier = u ∘ t := by
    rw [Endpoint.indexAt_trans C.earlier S.suffix.earlier, time, (K.readingSegment_maps ht cut keep).2]
  have roomE : RoomIn (K.selectedCut ht cut keep).endpoint.anchors.point ((C.extend S.suffix).hitScale ω) pw
      (frozenSlice (C.extend S.suffix).oldFree (K.selectedCut ht cut keep).endpoint.anchors.point)
      (K.selectedCut ht cut keep).endpoint.field.core.realDomain := by
    refine ⟨cK, hcK, ?_⟩
    have scaleE : (C.extend S.suffix).hitScale ω = ω ∘ (u ∘ t) := by
      unfold Segment.hitScale
      rw [indexE]
    have radius : Tendsto (fun a => cK * ((C.extend S.suffix).hitScale ω) a ^ pw) atTop (𝓝 0) := by
      rw [scaleE]
      have h1 := ((ωsmall.comp (hu.comp ht).tendsto_atTop).pow pw).const_mul cK
      rwa [zero_pow (by omega : pw ≠ 0), mul_zero] at h1
    filter_upwards [ht.tendsto_atTop.eventually roomK, nearRoom, radius.eventually (gt_mem_nhds hε)]
      with a hK hcut hrad y hy
    obtain ⟨dy, frozenY⟩ := hy
    have anchorE : (K.selectedCut ht cut keep).endpoint.anchors.point a = K.anchors.point (t a) := rfl
    rw [scaleE] at dy hrad
    have inK : y ∈ region K.anchors.point (ω ∘ u) pw
        (frozenSlice (fun j => out.free (B.oldFree j)) K.anchors.point) cK (t a) := by
      refine ⟨dy, ?_⟩
      intro j
      have idx : (Fin.natAdd K.n (out.free (B.oldFree j)) : Fin (K.n + K.k)) =
          Fin.natAdd (K.selectedCut ht cut keep).endpoint.n ((C.extend S.suffix).oldFree j) :=
        Fin.ext (by simp only [Fin.val_natAdd]; exact congrArg (K.n + ·) (frees j).symm)
      change y (Fin.natAdd K.n (out.free (B.oldFree j))) =
        K.anchors.point (t a) (Fin.natAdd K.n (out.free (B.oldFree j)))
      rw [idx]
      exact frozenY j
    obtain ⟨yK, yFree⟩ := hK y inK
    have dyK : dist y (K.anchors.point (t a)) < ε := (mem_ball.mp dy).trans hrad
    exact hcut y yK dyK yFree
  have chargesM : ∀ {ρ η : ℕ → ℝ}, B.chargesAtHits ρ →
      (∀ a, B.hitScale ρ (S.index a) = (C.extend S.suffix).hitScale η a) →
      (C.extend S.suffix).chargesAtHits η := fun charged width =>
    Segment.replayed_charges B C S p (by rw [Sret]; exact ins) Shits lifted positions ⟨O,F,Schanges⟩ charged width
  have unitE : ∀ (j : Fin (X.d+1)) (hj : X.d ≤ (K.selectedCut ht cut keep).endpoint.d),
      V.UnitAt (B.outputSlot j hits.slots) →
      (K.selectedCut ht cut keep).endpoint.UnitAt ((C.extend S.suffix).outputSlot j hj) := by
    intro j hj unitV
    have unitK := Endpoint.UnitAt.of_sameStage calculus adm.stage unitV
    have unitCut := K.selectedCut_unit calculus ht cut keep _ unitK
    have eq : (C.extend S.suffix).outputSlot j hj = out.slot (B.outputSlot j hits.slots) := by
      apply Fin.ext
      exact slots j
    rw [eq]
    exact unitCut
  have correctedE : ∀ᶠ a in atTop,
      p.project ((C.extend S.suffix).atStart ((K.selectedCut ht cut keep).endpoint.anchors.point a)) =
        I.inputAt V B.earlier (V.anchors.point (S.index a)) := by
    filter_upwards [points] with a pa
    have h := startAll _ ((K.selectedCut ht cut keep).endpoint.anchors.admissible a)
    simp only [Sstart, id_eq] at h
    rw [Segment.extend_atStart, Function.comp_apply, sufStart, id_eq]
    show p.project (J.inputAt K C.earlier _) = _
    rw [h]
    congr 1
    rw [out.project_eq]
    funext l
    rw [coordinateSelector_apply]
    exact congrFun pa l
  have exoKept : M.ExogenousAnchorsKept := by
    refine Eventually.of_forall fun a j => ?_
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have hp : M.perm (Fin.castAdd X.k (Fin.natAdd X.n (0 : Fin 1))) =
        (Fin.castAdd K.k (⟨0, by omega⟩ : Fin K.n) : Fin (K.n + K.k)) :=
      liftedPerm_exogenous L.perm out.positionEmbedding (by omega) (Fin.castAdd K.k ⟨0, by omega⟩)
        (adm.passive.zero_not_mem_embedding hK)
    have notOrd : (⟨0, by omega⟩ : Fin K.n) ∉ range out.ordinary := by
      rintro ⟨y, hy⟩
      exact adm.passive.zero_not_mem hK
        ⟨Fin.castAdd V.k y, by simp only [Retention.position, Fin.addCases_left, hy]⟩
    rw [M.unchanged _ ((K.selectedCut ht cut keep).endpoint.anchors.admissible a) 0, hp, indexE]
    exact (added (t a)).2.1 ⟨0, by omega⟩ ⟨0, by omega⟩ rfl notOrd
  exact (K.selectedCut ht cut keep).endpoint.reached _ ⟨K,C,out,S,M,u,t,hu,adm,ins,added,ret,clk,time,lifted,Sret,Sclock,Shits,rfl,rfl,ht,Sindex,
    ⟨O,F,Schanges⟩,keeps',fullHits,fullClock,fullMap,fun _ => rfl,fun _ => rfl,validM,jacobian,squareEq,outputEq,
    anchorEq,projected,indexE,roomE,exoKept,chargesM,unitE,correctedE⟩

#print axioms Retention.Admitted.room_of_block_free
#print axioms Segment.replayed_cut_member_near

end Hilbert16.CleanRoom
