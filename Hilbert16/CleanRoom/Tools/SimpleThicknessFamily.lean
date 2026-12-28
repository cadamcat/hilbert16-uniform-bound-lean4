import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AdmittedLocalMember
import Hilbert16.CleanRoom.Tools.AdmittedReplay
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AlignedThicknessCommitment
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.BlockRoom
import Hilbert16.CleanRoom.Tools.BoundedCompositeBlock
import Hilbert16.CleanRoom.Tools.BoundedCompositeFamily
import Hilbert16.CleanRoom.Tools.CenterRecordAtInitial
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.CompositeMembersAcross
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.FrontStoreAllow
import Hilbert16.CleanRoom.Tools.FrontStoreAnchor
import Hilbert16.CleanRoom.Tools.IdentityLateCorrections
import Hilbert16.CleanRoom.Tools.PreparedThicknessData
import Hilbert16.CleanRoom.Tools.PreparedThicknessReadings
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RecursionGeneralCoarse
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestKeepsSlices
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RetestsStagesFront
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.SelectedLeadingFamily
import Hilbert16.CleanRoom.Tools.SingleThicknessAssembly
import Hilbert16.CleanRoom.Tools.SlicesOfCuts
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.WidthScale
/-! # The first-order exit of the coarse family

At order one the regular coordinate `w` of the normalized expression is
the normalized expression itself. When the leading monomial is visible
and `w` is negligible, `w` is replaced by `r^J u` with `J` selected from
the field tolerance. The block is fixed once; on every admitted chart it
is replayed operation by operation and the single exact member is built
on the replay, with no new active record and an inverse cost independent
of the record accuracy.
Source: `05-elimination.tex:593–605,636–685,710–733`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- A width whose logarithm is comparable to that of the floor is below
every power of the floor, after raising it to a fixed power. -/
theorem _root_.Hilbert16.CleanRoom.ComparableLogs.pow_le_floor {ρ δ : ℕ → ℝ} (h : ComparableLogs ρ δ)
    (hρ : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1) (hδ : ∀ a, 0 < δ a) (hδ1 : ∀ᶠ a in atTop, δ a < 1)
    (K : ℕ) : ∃ N : ℕ, ∀ᶠ a in atTop, ρ a ^ N ≤ δ a ^ K := by
  obtain ⟨c,_,hc,_,ev⟩ := h
  refine ⟨⌈(K : ℝ) / c⌉₊,?_⟩
  filter_upwards [ev,hρ,hδ1] with a ⟨low,_⟩ ⟨pos,le1⟩ lt1
  have lδ : Real.log (δ a) < 0 := Real.log_neg (hδ a) lt1
  have lρ : Real.log (ρ a) ≤ 0 := Real.log_nonpos pos.le le1
  rw [abs_of_nonpos lρ,abs_of_neg lδ,mul_neg] at low
  have hN : (K : ℝ) / c ≤ (⌈(K : ℝ) / c⌉₊ : ℝ) := Nat.le_ceil _
  have hK : (K : ℝ) ≤ c * (⌈(K : ℝ) / c⌉₊ : ℝ) := by
    rw [div_le_iff₀ hc] at hN
    linarith
  have h1 : (⌈(K : ℝ) / c⌉₊ : ℝ) * Real.log (ρ a) ≤ (⌈(K : ℝ) / c⌉₊ : ℝ) * (c * Real.log (δ a)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h2 : (c * (⌈(K : ℝ) / c⌉₊ : ℝ)) * Real.log (δ a) ≤ (K : ℝ) * Real.log (δ a) :=
    mul_le_mul_of_nonpos_right hK lδ.le
  have key : (⌈(K : ℝ) / c⌉₊ : ℝ) * Real.log (ρ a) ≤ (K : ℝ) * Real.log (δ a) := by
    have e : (⌈(K : ℝ) / c⌉₊ : ℝ) * (c * Real.log (δ a)) = (c * (⌈(K : ℝ) / c⌉₊ : ℝ)) * Real.log (δ a) := by
      ring
    linarith
  rw [← Real.log_le_log_iff (pow_pos pos _) (pow_pos (hδ a) _),Real.log_pow,Real.log_pow]
  exact key

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first-order exit in the coarse mode: the regular order-one block
is the active choice, and on every admitted chart with a comparable
regular width and room its replay receives a measured member at every
accuracy. -/
private theorem simple_thickness_families (origin : RootCertificate P A)
    (arrays : PureSelectedGraphArrays origin.prepared) :
    SimpleThicknessWith origin (fun X i δ => CoarseFamily X i δ ∧
      (X.history.chain.cutsKeepSlices → CoarseFamilyAcross X i δ)) := by
  intro given X i δ act
  obtain ⟨Tag,M,K,N,d,G,c,Y,A,H,B,L,prepared,replayable,roomy⟩ :=
    prepare_single_thickness_listed origin given X i δ act
  let W := H.endpoint
  have block := prepared.1.1
  obtain ⟨plain,_,regular,l,dim,_,_,_,tiny⟩ := block
  obtain ⟨_,_,_,_,nz',hs,visible,_,_⟩ := prepared.1
  have refs : References B L.records := by
    intro j
    have original : j ∈ range B.retention.position := by
      rw [plain.1]
      exact ⟨j,Retention.identity_position X j⟩
    constructor
    · rintro ⟨v,_⟩
      exact Fin.elim0 v
    · exact fun h => (h original).elim
  have flat : W.instructions.drop X.path.length = B.changes.flatMap Change.instructions := by
    rw [← B.expands,show X.path.length = X.instructions.length by simp [Endpoint.instructions],List.drop_left]
  have roomyW : ∀ j ∈ W.instructions.drop X.path.length, j.KeepsRoom := by
    rw [flat]
    exact roomy
  have noAdjust : ∀ c ∈ W.instructions.drop X.path.length, c ≠ .adjust := by
    intro c hc bad
    have keeps := roomyW c hc
    rw [bad] at keeps
    exact keeps
  have index : B.index = X.indexAt W B.earlier := plain.index
  let baseClock := X.indexAt W B.earlier
  have realize (J : Endpoint origin.prepared) (p : Retention X J) (v : ℕ → ℕ) (hv : StrictMono v)
      (admitted : p.Admitted (baseClock ∘ v)) (w : StageWidth J) (reg : w.Regular J)
      (moderate : w.moderateUnit J)
      (comparable : ComparableLogs (w.current J ∘ J.anchors.point) (δ.value ∘ B.clock ∘ baseClock ∘ v))
      (pw : ℕ) (hpw : 1 ≤ pw)
      (roomJ : RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
        (frozenSlice p.free J.anchors.point) J.field.core.realDomain) (M order : ℕ) :
      ∃ (D : PrefixData J) (π : ℕ), ∀ accuracy : ℕ, Reached origin.prepared fun E =>
        ∃ (C : Segment X J E) (e : ℕ) (Lm : Layout C e 0),
          MeasuredMember i B [.thickness] L.records p (baseClock ∘ v) w M (max order 2) accuracy D C Lm ∧
          List.Forall₂ (Shape.extended p.node p.free) B.shape ((C.changes.take B.changes.length).filterMap Change.shape) ∧
          (X.history.chain.cutsKeepSlices → J.history.chain.cutsKeepSlices →
            Lm.RoomAcrossAdded (C.hitScale (w.current J ∘ J.anchors.point)) π ∧
            RoomIn E.anchors.point (fun _ => 1) 0 (frozenSlice E.oldFree E.anchors.point)
              E.field.core.realDomain) := by
    obtain ⟨Tag',M',K',N',d',G',c',Y',A',H',g,u,hu,gadm,_,ins,_,⟨earlier,_⟩,js,trace⟩ :=
      Retention.Admitted.replay B.earlier hv admitted given.1 arrays noAdjust
    have clock : baseClock ∘ v = B.index ∘ v := congrArg (fun t => t ∘ v) index.symm
    let ρ := w.current J ∘ J.anchors.point
    obtain ⟨positiveWidth,lim⟩ := reg.vanishes
    have units : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1 :=
      positiveWidth.and (lim.eventually (ge_mem_nhds one_pos))
    have floorAt : δ.value ∘ B.clock ∘ baseClock ∘ v = fun a => δ.value (B.index (v a)) := by
      funext a
      simp only [Function.comp_apply, plain.2, id_eq, baseClock, index]
    rw [floorAt] at comparable
    have below : ∀ᶠ a in atTop, δ.value (B.index (v a)) < 1 :=
      (δ.tends_zero.comp (hs.comp hv).tendsto_atTop).eventually (gt_mem_nhds one_pos)
    have lower (nz₀ : ¬ (X.slots i).core.tree.array.IsZero) : ∃ N : ℕ,
        ∀ᶠ a in atTop, w.current J (J.anchors.point a) ^ N ≤ X.leadingSize i nz₀ ((baseClock ∘ v) a) := by
      obtain ⟨Kv,_,bound⟩ := visible
      obtain ⟨N,power⟩ := comparable.pow_le_floor units (fun a => δ.positive _) below Kv
      refine ⟨N,?_⟩
      filter_upwards [power,hv.tendsto_atTop.eventually bound] with a ha hb
      change δ.value (B.index (v a)) ^ Kv ≤ |X.leadingSize i nz' (B.index (v a))| at hb
      have pos : 0 < X.leadingSize i nz₀ (B.index (v a)) := Real.exp_pos _
      rw [abs_of_pos pos] at hb
      rw [clock]
      exact ha.trans hb
    obtain ⟨K₀,floorBelow⟩ := comparable.floor_pow_le units (fun a => δ.positive _) below
    have small (l' : ℕ) (dim' : W.n = l'+1) (M' : ℕ) : ∀ᶠ a in atTop,
        |W.anchors.point (v a) (Fin.castAdd W.k (Fin.cast dim'.symm (Fin.last l')))| ≤
          w.current J (J.anchors.point a) ^ M' := by
      have eq : l' = l := Nat.succ.inj (dim'.symm.trans dim)
      subst l'
      filter_upwards [floorBelow,hv.tendsto_atTop.eventually (tiny (K₀*M'))] with a ha hb
      change ‖W.anchors.point (v a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))‖ ≤
        δ.value (B.index (v a)) ^ (K₀*M') at hb
      change δ.value (B.index (v a)) ^ K₀ ≤ w.current J (J.anchors.point a) at ha
      rw [Real.norm_eq_abs,pow_mul] at hb
      exact hb.trans (pow_le_pow_left₀ (pow_pos (δ.positive _) _).le ha M')
    obtain ⟨D,π,members⟩ := admitted_single_thickness_local_member given.1 B L i δ prepared replayable roomyW
      p (baseClock ∘ v) v admitted hv clock earlier g (v ∘ u) gadm ins trace w reg moderate lower small pw hpw roomJ M order
    refine ⟨D,π,fun accuracy => ?_⟩
    apply Reached.elim (members accuracy)
    rintro E ⟨C,e,Lm,member,first,_,_,root⟩
    exact E.reached _ ⟨C,e,Lm,member,first,root⟩
  have passive : B.retention.Passive := by
    rw [plain.1]
    exact ⟨fun i => by simp [Retention.identity],fun j hj => (hj ⟨j,rfl⟩).elim⟩
  have closed : B.retention.Closed B.clock := by rw [plain.1,plain.2]; exact .unchanged X
  have quiet := (B.retestsStages_identity plain.1 plain.2).noQuietStores
  have late : B.retention.LateAddedAlong baseClock := by rw [plain.1]; exact Retention.identity_lateAddedAlong X _
  have last : B.retention.LastKind := by rw [plain.1]; exact Retention.identity_lastKind X
  have kept : X.AnchorsKeptAlong W B.earlier id :=
    (show X.AnchorsKept W B.earlier from Segment.Plain.referenceAligned plain regular.1).along tendsto_id
  have startRoom : B.retention.StartRoomAlong baseClock (δ.value ∘ B.clock ∘ baseClock) := by
    rw [plain.1]
    exact Retention.identity_startRoomAlong X _ _
  constructor
  · apply X.reached
    apply W.reached
    refine ⟨B,0,L.records,[.thickness],baseClock,passive,closed,quiet,late,last,refs,
      ⟨id,strictMono_id,rfl,kept⟩,⟨1,le_rfl,?_⟩,startRoom,?_⟩
    · rw [plain.1]
      exact X.room_frozen_all _ (fun j => ⟨j,rfl⟩) (Endpoint.indexAt_strictMono _)
        (fun _ => (δ.positive _).le) (fun _ => δ.small _)
    · intro J p v hv admitted _ w reg moderate comparable room M order
      obtain ⟨pw,hpw,roomJ⟩ := room
      rw [plain.1] at roomJ
      obtain ⟨D,_,members⟩ := realize J p v hv admitted w reg moderate comparable pw hpw roomJ M order
      refine ⟨D,fun accuracy => ?_⟩
      apply Reached.elim (members accuracy)
      rintro E ⟨C,e,Lm,member,first,_⟩
      exact E.reached _ ⟨C,e,Lm,0,Or.inl rfl,member,
        member.record_error_at_initial prepared.1.1.anchorsKept admitted.starts,first⟩
  · intro cutsX
    apply X.reached
    apply W.reached
    have blockRoom := X.room_frozen_root cutsX (Endpoint.indexAt_strictMono B.earlier)
      (ρ := δ.value ∘ B.clock ∘ baseClock) (fun _ => (δ.positive _).le) (fun _ => δ.small _)
    refine ⟨B,0,L.records,[.thickness],baseClock,
      ⟨passive,closed,quiet,late,last,⟨id,strictMono_id,rfl,kept⟩,⟨1,le_rfl,blockRoom⟩,startRoom⟩,refs,?_⟩
    intro J p v hv admitted paired _ w reg moderate comparable room M order
    have cutsJ := paired.closed.toClosed.cutsKeepSlices cutsX
    obtain ⟨pw,hpw,rootRoom⟩ := room
    have roomJ : RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
        (frozenSlice p.free J.anchors.point) J.field.core.realDomain :=
      rootRoom.slice_mono (fun _ x hx j => by simpa only [p.oldFree j] using hx (X.oldFree j))
    obtain ⟨D,π,members⟩ := realize J p v hv admitted w reg moderate comparable pw hpw roomJ M order
    refine ⟨D,π,fun accuracy => ?_⟩
    apply Reached.elim (members accuracy)
    rintro E ⟨C,e,Lm,member,first,root⟩
    obtain ⟨memberRoom, fixedRoom⟩ := root cutsX cutsJ
    have records := Lm.recordsAcrossAdded_empty
      ((Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually (reg.vanishes.1.mono fun _ h => h.le))
      π accuracy
    exact E.reached _ ⟨C,e,Lm,0,Or.inl rfl,member,
      member.record_error_at_initial prepared.1.1.anchorsKept admitted.starts,first,
      memberRoom,records,fixedRoom⟩

/-- The order-one coarse family on the full retained slice. -/
theorem simple_thickness_family (origin : RootCertificate P A)
    (arrays : PureSelectedGraphArrays origin.prepared) :
    SimpleThicknessWith origin (fun X i δ => CoarseFamily X i δ) :=
  fun given X i δ act => (simple_thickness_families origin arrays given X i δ act).1

/-- The order-one coarse family across the added free inputs. -/
theorem simple_thickness_family_across (origin : RootCertificate P A)
    (arrays : PureSelectedGraphArrays origin.prepared) :
    SimpleThicknessWith origin (fun X i δ => X.history.chain.cutsKeepSlices → CoarseFamilyAcross X i δ) :=
  fun given X i δ act => (simple_thickness_families origin arrays given X i δ act).2

#print axioms ComparableLogs.pow_le_floor
#print axioms simple_thickness_family
#print axioms simple_thickness_family_across

end Hilbert16.CleanRoom.InductionCases
