import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FloorPowers
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.BlockStartRoom
import Hilbert16.CleanRoom.Tools.BlockStartRoomRoot
import Hilbert16.CleanRoom.Tools.BoundedCompositeBlock
import Hilbert16.CleanRoom.Tools.BoundedCompositeFamily
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontCore
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedGroupedRequest
import Hilbert16.CleanRoom.Tools.ClosedIncrementalRetention
import Hilbert16.CleanRoom.Tools.ClosedMemberStartRoom
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ClosedPhysicalMemberReplay
import Hilbert16.CleanRoom.Tools.ClosedPhysicalMemberWidth
import Hilbert16.CleanRoom.Tools.ClosedSectionParents
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedTables
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.CompositeMembersAcross
import Hilbert16.CleanRoom.Tools.FrontStoreAllow
import Hilbert16.CleanRoom.Tools.FrontStoreAnchor
import Hilbert16.CleanRoom.Tools.MeasuredCenterStart
import Hilbert16.CleanRoom.Tools.MeasuredMemberNear
import Hilbert16.CleanRoom.Tools.MemberSectionParents
import Hilbert16.CleanRoom.Tools.MemberStartRoom
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.NamedReplaySuffix
import Hilbert16.CleanRoom.Tools.OpeningUnits
import Hilbert16.CleanRoom.Tools.OutputNear
import Hilbert16.CleanRoom.Tools.PermittedRealization
import Hilbert16.CleanRoom.Tools.PermittedRealizedAdvance
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionClosedMember
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionFinalConditioning
import Hilbert16.CleanRoom.Tools.PromotionFinalFamilyAssembly
import Hilbert16.CleanRoom.Tools.PromotionFinalNumericalSensitivity
import Hilbert16.CleanRoom.Tools.PromotionFinalNumericalValue
import Hilbert16.CleanRoom.Tools.PromotionFinalResidual
import Hilbert16.CleanRoom.Tools.PromotionFinalRetainedRanges
import Hilbert16.CleanRoom.Tools.PromotionGroupedSelectedLayout
import Hilbert16.CleanRoom.Tools.PromotionPassiveFibers
import Hilbert16.CleanRoom.Tools.PromotionPhysicalFamily
import Hilbert16.CleanRoom.Tools.PromotionPhysicalFloor
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLowerPlan
import Hilbert16.CleanRoom.Tools.PromotionPhysicalMemberReplay
import Hilbert16.CleanRoom.Tools.PromotionPhysicalPoints
import Hilbert16.CleanRoom.Tools.PromotionResidualCount
import Hilbert16.CleanRoom.Tools.PromotionSectionRowLibrary
import Hilbert16.CleanRoom.Tools.PromotionSelectedAdmission
import Hilbert16.CleanRoom.Tools.PromotionSelectedPowerComparison
import Hilbert16.CleanRoom.Tools.RealizationSelectTail
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RelativeNearInsertion
import Hilbert16.CleanRoom.Tools.RelativeNearPermittedAlong
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.SectionParentsCompose
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.StartRoomWith
import Hilbert16.CleanRoom.Tools.UnboundedClosedMember
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The closed calibrated members of the visible promotion

The block of the coarse family of the center retests its stages on a strict
closed start without quiet stores, so the parent before the center section is
paired with an actual physical parent. Its zero section fixes the physical
numerical floor and the restricted lower floor, which is permitted along the
clock of the coarse family and is realized by a strict closed start whose chart
ends with selections after its last restriction whenever the block start does.
The realization is a member chart of the coarse family: its room with only the
free inputs of the block start fixed is the room of the block, read through
the unit slice of its first chart. The member chosen after the fixed powers is
replayed on the physical parent, and its lift request starts on the strict
closed comparison of the parents.
Source: `05-elimination.tex:233–245,383–401,636–673,836–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A closed comparison through its stages at either strength is a weak one. -/
theorem ClosedThrough.weaken {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
    {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
    (h : p.ClosedThrough s strict) : p.ClosedThrough s false :=
  ⟨h.1, ClosedPairs.weaken h.2.1, fun e => Bool.noConfusion e⟩

/-- A closed comparison through its stages with quiet cuts in front, at either
strength, is a weak one. -/
theorem ClosedThroughFront.weaken {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
    {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
    (h : p.ClosedThroughFront s strict) : p.ClosedThroughFront s false :=
  ⟨h.1, ClosedPairsFront.weaken h.2.1, fun e => Bool.noConfusion e⟩

end Hilbert16.CleanRoom.Retention

namespace Hilbert16.CleanRoom.InductionCases.PromotionCall
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination LiftRequest
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (Q : PromotionCall origin)

private theorem selected_dimensions' {X Y : Endpoint origin.prepared} {s : ℕ → ℕ} (h : X.SelectedFields Y s) :
    X.n = Y.n ∧ X.k = Y.k ∧ X.m = Y.m ∧ X.d = Y.d ∧ X.frame = Y.frame := by
  obtain ⟨_,_,rfl,_,_,_⟩ := h
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem signature_of_frame' {a b a' b' : ℕ} {F : FlagSignature a b} {G : FlagSignature a' b'}
    (h : (⟨a,b,F⟩ : Σ a b : ℕ, FlagSignature a b) = ⟨a',b',G⟩) : HEq F G := by
  cases h
  rfl

private theorem frame_of_heq' {a b a' b' : ℕ} {F : FlagSignature a b} {G : FlagSignature a' b'}
    (ha : a = a') (hb : b = b') (same : HEq F G) :
    (⟨a,b,F⟩ : Σ a b : ℕ, FlagSignature a b) = ⟨a',b',G⟩ := by
  subst a' b'
  rw [eq_of_heq same]

private theorem embedding_zero_heq' {a b : ℕ} (size : a=b) {f : Fin 1 ↪ Fin a} {g : Fin 1 ↪ Fin b}
    (same : HEq f g) : HEq (f 0) (g 0) := by
  subst b
  rw [eq_of_heq same]

private theorem promotion_index_heq' {l l' m m' k k' : ℕ} (hl : l=l') (hm : m=m') (hk : k=k')
    {p : Promotion l m k} {q : Promotion l' m' k'} (same : HEq p q) : HEq p.residual.index q.residual.index := by
  subst l' m' k'
  rw [eq_of_heq same]

private theorem promotion_sign_eq' {l l' m m' k k' : ℕ} (hl : l=l') (hm : m=m') (hk : k=k')
    {p : Promotion l m k} {q : Promotion l' m' k'} (same : HEq p q) : p.sign=q.sign := by
  subst l' m' k'
  rw [eq_of_heq same]

private theorem physical_promotion_heq' {G : Endpoint origin.prepared} {R : FloorPlan G} (h : FloorPlan.ChainShape R)
    (pos : 0 < G.n) {a b : ℕ} (same : a=b) (da : a+1 = R.extension.ordinaryCount)
    (db : b+1 = R.extension.ordinaryCount) (sg : Bool) :
    HEq (h.physicalPromotion pos da sg) (h.physicalPromotion pos db sg) := by
  subst b
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 16000000 in
/-- A closed block on a strict closed start without quiet stores, which pairs
its parents before the center sections, also after any closed retest of its
end, which has the power room and the start room of its floor along its clock,
and whose members at the order of the center are measured with the record
accuracy at their own start anchors, supplies the closed calibrated visible
member along the hits of the block, for members given as measured centers with
powers fixed before the record accuracy: the permitted physical numerical floor is realized on a strict closed
start, and the member chosen after the fixed powers is replayed over the closed
comparison of the parents. The members are bounded near their anchors, and
each is given the replay of the block on its realization and the floor of its
width at half the center floor. -/
theorem closed_member_of_family_center
    (arrays : PureSelectedGraphArrays origin.prepared)
    (library : RelativePrimitiveNearLibrary origin.prepared)
    (retest : ∀ (I J : Endpoint origin.prepared) (g : Retention I.first J), RetestAlong I J g)
    (solved : SolvedRoomCofinal origin.prepared)
    {I V : Endpoint origin.prepared} (B : Segment Q.Z I V) {r : ℕ} {refs : Fin r ↪ Fin (I.n+I.k)}
    {plan : List (PendingStep I.m I.k)} {v₀ : ℕ → ℕ} (hv₀ : StrictMono v₀)
    (closed : B.retention.Closed B.clock) (quiet : B.retention.NoQuietStores)
    (parents : B.retention.SectionParents B.clock)
    (compose : ∀ (J : Endpoint origin.prepared) (p : Retention I J) {c : ℕ → ℕ}, p.ClosedThrough c true →
      (Instruction.SelectTail I.instructions → Instruction.SelectTail J.instructions) →
      (B.retention.compose p).SectionParents (B.clock ∘ c))
    {kH : ℕ} {held : Fin kH → Fin I.k} (orig : Fin k → Fin kH)
    (covers : ∀ i, held (orig i) = I.oldFree i) {pwB : ℕ} (oneB : 1 ≤ pwB)
    (blockRoom : RoomIn (I.anchors.point ∘ (I.indexAt V B.earlier ∘ v₀))
      (Q.θ.value ∘ B.clock ∘ (I.indexAt V B.earlier ∘ v₀)) pwB
      (frozenSlice held (I.anchors.point ∘ (I.indexAt V B.earlier ∘ v₀))) I.field.core.realDomain)
    (blockStart : B.retention.StartRoomAlong (I.indexAt V B.earlier ∘ v₀)
      (Q.θ.value ∘ B.clock ∘ (I.indexAt V B.earlier ∘ v₀)))
    (members : ∀ (J : Endpoint origin.prepared) (p : Retention I J) (v : ℕ → ℕ), StrictMono v →
      p.Admitted ((I.indexAt V B.earlier ∘ v₀) ∘ v) → p.ClosedThrough ((I.indexAt V B.earlier ∘ v₀) ∘ v) true →
      p.ClosedThroughFront ((I.indexAt V B.earlier ∘ v₀) ∘ v) true →
      (∃ u : ℕ → ℕ, p.ClosedAdvance V J.first ((I.indexAt V B.earlier ∘ v₀) ∘ v) (v₀ ∘ v) u) →
      ∀ w : StageWidth J, w.Regular J → w.moderateUnit J →
        ComparableLogs (w.current J ∘ J.anchors.point) (Q.θ.value ∘ B.clock ∘ (I.indexAt V B.earlier ∘ v₀) ∘ v) →
        (∀ᶠ a in atTop, Q.θ.value (B.clock ((I.indexAt V B.earlier ∘ v₀) (v a))) / 2 ≤
          w.current J (J.anchors.point a)) →
        StageWidth.hasRoom w (fun j => p.free (held j)) →
        ∃ powers : Powers, ∀ accuracy : ℕ, Reached origin.prepared fun E =>
          ∃ (C : Segment Q.Z J E) (e : ℕ) (L : Layout C e r) (start : ℕ),
            MeasuredCenterStart Q.j B plan refs p ((I.indexAt V B.earlier ∘ v₀) ∘ v) w (2*Q.multiple) (max 3 2)
              accuracy powers C L start) :
    ClosedUnboundedMember Q.X Q.i Q.r Q.Z Q.j Q.multiple Q.clock Q.w B.index := by
  have positive : 0 < Q.r := by have := Q.large; omega
  have θsmall : Tendsto Q.θ.value atTop (𝓝 0) := by
    obtain ⟨_,_,_,_,_,lim,_⟩ := Q.center.1
    have h := lim.abs
    rw [abs_zero] at h
    exact h.congr fun i => (Q.transverse.1 i).symm
  obtain ⟨sg,pre,hpre,sign⟩ := Q.signed_floor_selection (B.clock ∘ I.indexAt V B.earlier ∘ v₀)
  let reference := I.indexAt V B.earlier ∘ v₀ ∘ pre
  have href : StrictMono reference := (Endpoint.indexAt_strictMono B.earlier).comp (hv₀.comp hpre)
  obtain ⟨H₀,v,G,D,sd,g,axis,hv,⟨a,ha,eq⟩,time,fields,_,_,_,height,_,_,parent⟩ :=
    Q.center.1.closed_physical_reference positive B.retention closed.strictMono
      parents reference href
  have physical : ∀ i, |G.anchors.point i sd.transverseIndex| = Q.θ.value (B.clock (v i)) :=
    fun i => (congrArg abs (height i)).trans (Q.transverse.1 _).symm
  have fixedSign (i : ℕ) : Q.w (B.clock (v i)) = lateralSign sg * Q.θ.value (B.clock (v i)) := by
    rw [congrFun eq i]
    exact sign (a i)
  have ancestor : ∃ (U K : Endpoint origin.prepared) (before : K.Earlier I) (sec : SectionOf U K)
      (tail : List Instruction), I.instructions = K.instructions ++ tail ∧
      (∀ i ∈ tail, i = .select) ∧ U.SameCalculatedFields G ∧ U.Earlier G := by
    obtain ⟨U,K,before,sec,R,tail,steps,only,same,_⟩ := parent
    exact ⟨U,K,before,sec,tail,steps,only,same,R.earlier⟩
  obtain ⟨S,_,close⟩ :=
    FloorPlan.physically_based_lower_plan_with_comparison B Q.θ v sd fields hv physical library retest Q.available.1
  let ψ := pre ∘ a ∘ S.physical.extension.subsequence ∘ S.time
  have hψ : StrictMono ψ := hpre.comp (ha.comp (S.physical.extension.strictMono.comp S.strict))
  have along : ∀ i, S.lower.extension.subsequence i = I.indexAt V B.earlier (v₀ (ψ i)) := by
    intro i
    rw [S.clock]
    exact congrFun eq (S.physical.extension.subsequence (S.time i))
  have perm : S.lower.Permitted B [] := by
    apply S.lower.permitted_along_near_of_library B [] (v₀ ∘ ψ) (hv₀.comp hψ) along _ library
      S.row.forget S.realizes.1
    intro center mem
    simp at mem
  obtain ⟨Tag,Y,W,H,p,t,z,ht,hz,clockRel,node,free,ord,adm,through,throughF,tailJ,primitiveRows,points,_,regular,
    width,_,J₀,u₀,g₀,first₀,ins₀,data₀,corrected₀⟩ := perm.realized_named Q.available.1 arrays S.realizes.1
  have zEq : z = v₀ ∘ ψ ∘ t := funext fun i =>
    (Endpoint.indexAt_strictMono B.earlier).injective ((clockRel i).symm.trans (along (t i)))
  subst zEq
  let J := H.endpoint
  let vm := ψ ∘ t
  have hvm : StrictMono vm := hψ.comp ht
  have advance : ∃ u : ℕ → ℕ, p.ClosedAdvance V J.first ((I.indexAt V B.earlier ∘ v₀) ∘ vm) (v₀ ∘ vm) u := by
    subst first₀
    exact ⟨u₀, Endpoint.Earlier.replay_named_suffix_closed B.earlier p Q.available.1 arrays hz rfl data₀ g₀ ins₀
      corrected₀⟩
  have sclock : S.lower.extension.subsequence ∘ t = I.indexAt V B.earlier ∘ v₀ ∘ vm :=
    funext fun i => along (t i)
  have log : S.lower.width.logRemainder J := by
    cases e : S.lower.remainder with
    | none => exact Or.inl (by simp [FloorPlan.width,e])
    | some cv => exact Or.inr ⟨cv.1,cv.2,by simp [FloorPlan.width,e]⟩
  have unit : S.lower.width.moderateUnit J := by
    unfold Width.moderateUnit
    rcases log with e | ⟨c,u,e⟩
    · rw [e]; exact OpeningCharge.constant_admitted _ _ _
    · rw [e]; exact OpeningCharge.log_admitted _ _ _ c u
  have comparable : ComparableLogs (S.lower.width.current J ∘ J.anchors.point)
      (Q.θ.value ∘ B.clock ∘ (I.indexAt V B.earlier ∘ v₀) ∘ vm) := by
    obtain ⟨_, c, K, hc, hK, ev⟩ := S.realizes
    refine ⟨c, K, hc, hK, ?_⟩
    filter_upwards [width, ht.tendsto_atTop.eventually ev] with i hw hev
    change c * |Real.log (Q.θ.value (B.clock (I.indexAt V B.earlier (v₀ (ψ (t i))))))| ≤
        |Real.log (S.lower.width.current J (W.point i))| ∧
      |Real.log (S.lower.width.current J (W.point i))| ≤
        K * |Real.log (Q.θ.value (B.clock (I.indexAt V B.earlier (v₀ (ψ (t i))))))|
    rw [hw, ← along (t i)]
    exact hev
  have blockAlong : RoomIn (I.anchors.point ∘ (I.indexAt V B.earlier ∘ v₀ ∘ vm))
      (Q.θ.value ∘ B.clock ∘ (I.indexAt V B.earlier ∘ v₀ ∘ vm)) pwB
      (frozenSlice held (I.anchors.point ∘ (I.indexAt V B.earlier ∘ v₀ ∘ vm)))
      I.field.core.realDomain :=
    blockRoom.along hvm
  have ρsmall : Tendsto (Q.θ.value ∘ B.clock ∘ (I.indexAt V B.earlier ∘ v₀ ∘ vm)) atTop (𝓝 0) :=
    θsmall.comp (closed.strictMono.comp ((Endpoint.indexAt_strictMono B.earlier).comp
      (hv₀.comp hvm))).tendsto_atTop
  have admitted : p.Admitted (I.indexAt V B.earlier ∘ v₀ ∘ vm) := adm
  have memberBlock := admitted.room_of_block_held held orig covers ρsmall oneB blockAlong
  have σsmall : Tendsto (S.lower.width.current J ∘ J.anchors.point) atTop (𝓝 0) :=
    (S.realizes.1.comp ht.tendsto_atTop).congr' (width.mono fun i h => h.symm)
  have σpos : ∀ᶠ i in atTop, 0 < (S.lower.width.current J ∘ J.anchors.point) i := by
    filter_upwards [width] with i hi
    change 0 < S.lower.width.current J (W.point i)
    rw [hi]
    exact S.lower.positive _
  have room : StageWidth.hasRoom (J := J) S.lower.width (fun j => p.free (held j)) :=
    memberBlock.of_comparable ρsmall (Eventually.of_forall fun i => Q.θ.positive _) σsmall σpos comparable
  obtain ⟨K,N,hK,hN,powers⟩ := S.realizes.powers
  have half : ∀ᶠ a in atTop, Q.θ.value (B.clock ((I.indexAt V B.earlier ∘ v₀) (vm a))) / 2 ≤
      S.lower.width.current J (J.anchors.point a) := by
    filter_upwards [width, ht.tendsto_atTop.eventually close] with a hw hc
    change Q.θ.value (B.clock (I.indexAt V B.earlier (v₀ (ψ (t a))))) / 2 ≤ S.lower.width.current J (W.point a)
    rw [hw]
    rw [Real.dist_eq, abs_le, along (t a)] at hc
    linarith [hc.1]
  obtain ⟨cpow,choose⟩ := members J p vm hvm admitted (through true) (throughF true) advance S.lower.width regular unit
    comparable half room
  -- the room of the realization, read from the block before the precision is chosen
  have startClock : StrictMono (I.indexAt V B.earlier ∘ v₀) := (Endpoint.indexAt_strictMono B.earlier).comp hv₀
  have startSmall : Tendsto (Q.θ.value ∘ B.clock ∘ (I.indexAt V B.earlier ∘ v₀)) atTop (𝓝 0) :=
    θsmall.comp (closed.strictMono.comp startClock).tendsto_atTop
  obtain ⟨cR,pR,hcR,roomR⟩ := Retention.Admitted.startRoom_of_block (clock := I.indexAt V B.earlier ∘ v₀) (v := vm)
    admitted hvm (fun _ => (Q.θ.positive _).le) startSmall blockStart
  let prec := max (selectedPrecision cpow K)
    (promotionThreshold (cpow.weakenWidth (2*K)) 2 + 2*pR + 2)
  have hP : selectedPrecision cpow K ≤ prec := le_max_left _ _
  have hroom : promotionThreshold (cpow.weakenWidth (2*K)) 2 + 2*pR + 2 ≤ prec :=
    le_max_right _ _
  have beyond : promotionThreshold (cpow.weakenWidth (2*K)) 2 + (2*pR+1) + 1 <
      2*prec := by omega
  have target : 2*pR+1 ≤ prec := by omega
  apply Reached.elim (choose (2*N*prec))
  intro E hE
  obtain ⟨C,e,L,_,measure⟩ := hE
  obtain ⟨ok,keeps,_,_,extra,_,hitsC,_,_,_,_⟩ := id measure
  have one : e = 1 := L.exogenous_one_of_residual p S.lower S.lowerOne rfl rfl extra
  subst e
  have pthrough := through true
  have pclosed : p.Closed (I.indexAt V B.earlier ∘ v₀ ∘ vm) := pthrough.closed
  have count : I.d = J.d := pthrough.2.2 rfl
  have pquiet : p.NoQuietStores := p.noQuietStores_of_count count
  have cret : C.retention = B.retention.compose p := keeps.retention_eq
  have cclock : C.clock = B.clock ∘ (I.indexAt V B.earlier ∘ v₀ ∘ vm) := keeps.1
  have cClosed : C.retention.Closed C.clock := by
    rw [cret, cclock]
    exact Retention.Closed.compose_closed solved closed pclosed
  have cQuiet : C.retention.NoQuietStores := by
    rw [cret]
    exact Retention.NoQuietStores.compose quiet pquiet pclosed
  have cParents : C.retention.SectionParents C.clock := by
    rw [cret, cclock]
    exact compose J p pthrough tailJ
  obtain ⟨M⟩ : Nonempty (Q.PhysicalMemberReplay C (fun g => g.ClosedQuietStart)) :=
    Q.closed_member_replay C cClosed cQuiet cParents hitsC
  obtain ⟨L',ready,_,records,exogenous,anchor,square,domain,output⟩ := M.grouped_layout L ok
  have clock' : C.clock = B.clock ∘ S.lower.extension.subsequence ∘ t := by
    rw [cclock, ← sclock]
  have pclosed' : p.Closed (S.lower.extension.subsequence ∘ t) := by
    rw [sclock]
    exact pclosed
  obtain ⟨w,physicalWidth,reg,moderate,form,rows,exactValue,_⟩ :=
    ProjectedPhysicalMemberWith.closed_physical_width S H M Q.center.1 sd hv fields height ancestor p t ht
      node points pclosed' pquiet tailJ primitiveRows clock'
  obtain ⟨w',selectedWidth,_⟩ := Width.regular_on_selected_fields regular M.lowerFields
    ((Endpoint.indexAt_strictMono C.earlier).comp M.strictA)
  have shape := selected_dimensions' (origin := origin) M.lowerFields
  have oldShape := selected_dimensions' (origin := origin) fields
  have jm : M.lower.m = S.lower.extension.scaleCount := shape.2.2.1.symm
  have jk : M.lower.k = S.lower.extension.freeCount := shape.2.1.symm
  have jn : M.lower.n = S.lower.extension.ordinaryCount := shape.1.symm
  have jd : M.lower.d = I.d := shape.2.2.2.1.symm
  have frame : M.ambient.frame = ⟨S.physical.extension.scaleCount,S.physical.extension.freeCount,S.physical.extension.signature⟩ := by
    rw [M.zeroSection.2.2.2.1.frame_eq,← shape.2.2.2.2]
    exact frame_of_heq' S.scaleCount S.freeCount S.signature
  have hm := congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.1) frame
  have hk := congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.2.1) frame
  have hn : M.ambient.n = S.physical.extension.ordinaryCount :=
    M.zeroSection.1.trans ((congrArg (· + 1) jn).trans S.ordinaryCount)
  have hd : M.ambient.d = G.d := M.zeroSection.2.2.1.trans (jd.trans (oldShape.2.2.2.1.trans sd.2.2.1.symm))
  have gn : G.n = I.n+1 := sd.1.trans (congrArg (· + 1) oldShape.1.symm)
  have gk : I.k = G.k := oldShape.2.1.trans sd.2.1.symm
  have pos : 0 < G.n := by omega
  obtain ⟨ret,retNode,retFree,retOrd,retPass,fibers,nodeEq,freeEq⟩ :=
    closed_incremental_physical_retention S M p pclosed pquiet tailJ admitted.toReplays.primitive
      (heq_of_eq node) (heq_of_eq free) hn ancestor
  obtain ⟨nodes,frees⟩ := selected_retained_ranges M sd fields p ret nodeEq freeEq M.ambientNodes M.ambientFree keeps
  obtain ⟨chain⟩ := S.chain
  have dim : M.lower.n+1 = S.physical.extension.ordinaryCount := (congrArg (· + 1) jn).trans S.ordinaryCount
  obtain ⟨promotion,ξ,z,prescribed,direct,feedback,promotionWidth,chainData,sensitivity⟩ :=
    FloorPlan.ChainShape.physical_sensitivity chain pos dim sg Q.available.1 ret retNode retFree retOrd retPass fibers
      hm hk hn hd (signature_of_frame' frame) M.zeroSection.zero_parent_base rows w physicalWidth reg
  have pEq := prescribed.trans (physical_promotion_heq' (origin := origin) chain pos jn dim S.ordinaryCount sg)
  have res := FloorPlan.physical_residual_layout S chain L p pos gn gk rfl rfl (heq_of_eq ord) (heq_of_eq free) sg extra
  have exo := embedding_zero_heq' (congrArg₂ Nat.add shape.1.symm shape.2.1.symm) exogenous
  have residual := exo.trans (res.trans ((promotion_index_heq' jn hm hk pEq).symm))
  have signEq : promotion.sign = sg := promotion_sign_eq' jn hm hk pEq
  have finalSign := selected_reference_sign S M t sg clock' fixedSign
  obtain ⟨R,mode,ref,physicalR,form',closedR,quietR,restricted,retainR,indexR⟩ := closed_request_of_chain S M L' promotion ret
    nodes frees w w' physicalWidth selectedWidth reg moderate form promotionWidth residual ξ z direct feedback
    chainData sensitivity hm hk hn hd jm jk jn jd exactValue (by rwa [signEq])
  have comparison := selected_reference_powers S M t ht width clock' K N powers
  have roomRet : R.retention.StartRoomWith (Q.θ.value ∘ C.index ∘ M.a) cR pR := by
    rw [retainR]
    exact M.retain_startRoomWith B p (clock := I.indexAt V B.earlier ∘ v₀) (v := vm) admitted startClock hvm cclock
      (fun i => by rw [cret]; rfl) Q.θ hcR roomR
  have floorEq : ∀ t, (Q.θ.value ∘ C.index ∘ M.a) (R.referenceIndex t) = M.referenceFloor.value t := by
    intro t
    rw [indexR]
    rfl
  exact closed_member_of_grouped_request_center M L L' p cpow K N prec hP S.lower.width w'
    selectedWidth
    measure ready records exogenous anchor square domain output R closedR quietR mode ref physicalR
    form' comparison restricted hcR roomRet (fun _ => (Q.θ.positive _).le) floorEq beyond target
    ⟨v₀ ∘ vm ∘ J.indexAt E C.earlier ∘ M.a,
      hv₀.comp (hvm.comp ((Endpoint.indexAt_strictMono C.earlier).comp M.strictA)), by
        rw [M.centerClock]
        funext a
        change C.clock (J.indexAt E C.earlier (M.a a)) =
          B.clock (I.indexAt V B.earlier (v₀ (vm (J.indexAt E C.earlier (M.a a)))))
        exact congrFun cclock (J.indexAt E C.earlier (M.a a))⟩

#print axioms closed_member_of_family_center

set_option backward.isDefEq.respectTransparency false in
/-- A closed block on a strict closed start without quiet stores, which pairs
its parents before the center sections, also after any closed retest of its
end, which has the power room and the start room of its floor along its clock,
and whose members at the order of the center are measured and bounded near
their anchors, supplies the closed calibrated visible member along the hits of
the block. -/
theorem closed_member_of_family_near
    (arrays : PureSelectedGraphArrays origin.prepared)
    (library : RelativePrimitiveNearLibrary origin.prepared)
    (retest : ∀ (I J : Endpoint origin.prepared) (g : Retention I.first J), RetestAlong I J g)
    (solved : SolvedRoomCofinal origin.prepared)
    {I V : Endpoint origin.prepared} (B : Segment Q.Z I V) {r : ℕ} {refs : Fin r ↪ Fin (I.n+I.k)}
    {plan : List (PendingStep I.m I.k)} {v₀ : ℕ → ℕ} (hv₀ : StrictMono v₀)
    (closed : B.retention.Closed B.clock) (quiet : B.retention.NoQuietStores)
    (parents : B.retention.SectionParents B.clock)
    (compose : ∀ (J : Endpoint origin.prepared) (p : Retention I J) {c : ℕ → ℕ}, p.ClosedThrough c true →
      (Instruction.SelectTail I.instructions → Instruction.SelectTail J.instructions) →
      (B.retention.compose p).SectionParents (B.clock ∘ c))
    {kH : ℕ} {held : Fin kH → Fin I.k} (orig : Fin k → Fin kH)
    (covers : ∀ i, held (orig i) = I.oldFree i) {pwB : ℕ} (oneB : 1 ≤ pwB)
    (blockRoom : RoomIn (I.anchors.point ∘ (I.indexAt V B.earlier ∘ v₀))
      (Q.θ.value ∘ B.clock ∘ (I.indexAt V B.earlier ∘ v₀)) pwB
      (frozenSlice held (I.anchors.point ∘ (I.indexAt V B.earlier ∘ v₀))) I.field.core.realDomain)
    (blockStart : B.retention.StartRoomAlong (I.indexAt V B.earlier ∘ v₀)
      (Q.θ.value ∘ B.clock ∘ (I.indexAt V B.earlier ∘ v₀)))
    (members : ∀ (J : Endpoint origin.prepared) (p : Retention I J) (v : ℕ → ℕ), StrictMono v →
      p.Admitted ((I.indexAt V B.earlier ∘ v₀) ∘ v) → p.ClosedThrough ((I.indexAt V B.earlier ∘ v₀) ∘ v) true →
      p.ClosedThroughFront ((I.indexAt V B.earlier ∘ v₀) ∘ v) true →
      (∃ u : ℕ → ℕ, p.ClosedAdvance V J.first ((I.indexAt V B.earlier ∘ v₀) ∘ v) (v₀ ∘ v) u) →
      ∀ w : StageWidth J, w.Regular J → w.moderateUnit J →
        ComparableLogs (w.current J ∘ J.anchors.point) (Q.θ.value ∘ B.clock ∘ (I.indexAt V B.earlier ∘ v₀) ∘ v) →
        (∀ᶠ a in atTop, Q.θ.value (B.clock ((I.indexAt V B.earlier ∘ v₀) (v a))) / 2 ≤
          w.current J (J.anchors.point a)) →
        StageWidth.hasRoom w (fun j => p.free (held j)) →
        ∃ D : PrefixData J, ∀ accuracy : ℕ, Reached origin.prepared fun E =>
          ∃ (C : Segment Q.Z J E) (e : ℕ) (L : Layout C e r) (start : ℕ),
            MeasuredMemberNear Q.j B plan refs p ((I.indexAt V B.earlier ∘ v₀) ∘ v) w (2*Q.multiple) (max 3 2)
              accuracy D C L start) :
    ClosedUnboundedMember Q.X Q.i Q.r Q.Z Q.j Q.multiple Q.clock Q.w B.index :=
  Q.closed_member_of_family_center arrays library retest solved B (refs := refs) (plan := plan) hv₀ closed quiet
    parents compose orig covers oneB blockRoom blockStart fun J p v hv adm through throughF adv w reg unit cmp half room => by
      obtain ⟨D, h⟩ := members J p v hv adm through throughF adv w reg unit cmp half room
      have pos : ∀ᶠ a in atTop, 0 < w.current J (J.anchors.point a) := by
        filter_upwards [half] with a ha
        exact lt_of_lt_of_le (half_pos (Q.θ.positive _)) ha
      exact ⟨D.powers D.shape.length, fun acc => (h acc).elim fun E ⟨C, e, L, st, meas⟩ => E.reached _ ⟨C, e, L, st,
        meas.centerStart (((Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually pos).mono
          fun _ ha => ha.le)⟩⟩

#print axioms closed_member_of_family_near

set_option backward.isDefEq.respectTransparency false in
/-- A closed block on a strict closed start without quiet stores, which pairs
its parents before the center sections, also after any closed retest of its
end, which keeps its anchors and has the power room and the start room of its
floor along its clock, and whose members at the order of the center are
measured, supplies the closed calibrated visible member along the hits of the
block. -/
theorem closed_member_of_family
    (arrays : PureSelectedGraphArrays origin.prepared)
    (library : RelativePrimitiveNearLibrary origin.prepared)
    (retest : ∀ (I J : Endpoint origin.prepared) (g : Retention I.first J), RetestAlong I J g)
    (solved : SolvedRoomCofinal origin.prepared)
    {I V : Endpoint origin.prepared} (B : Segment Q.Z I V) {r : ℕ} {refs : Fin r ↪ Fin (I.n+I.k)}
    {plan : List (PendingStep I.m I.k)} {v₀ : ℕ → ℕ} (hv₀ : StrictMono v₀)
    (closed : B.retention.Closed B.clock) (quiet : B.retention.NoQuietStores)
    (parents : B.retention.SectionParents B.clock)
    (compose : ∀ (J : Endpoint origin.prepared) (p : Retention I J) {c : ℕ → ℕ}, p.ClosedThrough c true →
      (Instruction.SelectTail I.instructions → Instruction.SelectTail J.instructions) →
      (B.retention.compose p).SectionParents (B.clock ∘ c))
    {kH : ℕ} {held : Fin kH → Fin I.k} (orig : Fin k → Fin kH)
    (covers : ∀ i, held (orig i) = I.oldFree i) {pwB : ℕ} (oneB : 1 ≤ pwB)
    (blockRoom : RoomIn (I.anchors.point ∘ (I.indexAt V B.earlier ∘ v₀))
      (Q.θ.value ∘ B.clock ∘ (I.indexAt V B.earlier ∘ v₀)) pwB
      (frozenSlice held (I.anchors.point ∘ (I.indexAt V B.earlier ∘ v₀))) I.field.core.realDomain)
    (blockStart : B.retention.StartRoomAlong (I.indexAt V B.earlier ∘ v₀)
      (Q.θ.value ∘ B.clock ∘ (I.indexAt V B.earlier ∘ v₀)))
    (members : ∀ (J : Endpoint origin.prepared) (p : Retention I J) (v : ℕ → ℕ), StrictMono v →
      p.Admitted ((I.indexAt V B.earlier ∘ v₀) ∘ v) → p.ClosedThroughFront ((I.indexAt V B.earlier ∘ v₀) ∘ v) false →
      p.Anchored → ∀ w : StageWidth J, w.Regular J → w.moderateUnit J →
        ComparableLogs (w.current J ∘ J.anchors.point) (Q.θ.value ∘ B.clock ∘ (I.indexAt V B.earlier ∘ v₀) ∘ v) →
        StageWidth.hasRoom w (fun j => p.free (held j)) →
        ∃ D : PrefixData J, ∀ accuracy : ℕ, Reached origin.prepared fun E =>
          ∃ (C : Segment Q.Z J E) (e : ℕ) (L : Layout C e r) (start : ℕ),
            MeasuredMember Q.j B plan refs p ((I.indexAt V B.earlier ∘ v₀) ∘ v) w (2*Q.multiple) (max 3 2)
              accuracy D C L start ∧
            L.RecordError (C.hitScale (w.current J ∘ J.anchors.point))
              (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) accuracy) :
    ClosedUnboundedMember Q.X Q.i Q.r Q.Z Q.j Q.multiple Q.clock Q.w B.index :=
  Q.closed_member_of_family_near arrays library retest solved B (refs := refs) (plan := plan) hv₀ closed quiet parents
    compose orig covers oneB blockRoom blockStart fun J p v hv adm through throughF _ w reg unit cmp _ room => by
      obtain ⟨D, h⟩ := members J p v hv adm throughF.weaken through.anchored w reg unit cmp room
      exact ⟨D, fun acc => (h acc).elim fun E ⟨C, e, L, st, meas, err⟩ => E.reached _ ⟨C, e, L, st, meas.near_of_start err⟩⟩

#print axioms closed_member_of_family

/-- The coarse family of the center, the permitted physical numerical floor
realized on a strict closed start, and the actual selected replay over the
closed comparison of the parents supply the closed calibrated visible member. -/
theorem closed_member_of_coarse_family (coarse : CoarseFamily Q.Z Q.j Q.θ)
    (arrays : PureSelectedGraphArrays origin.prepared)
    (library : RelativePrimitiveNearLibrary origin.prepared)
    (retest : ∀ (I J : Endpoint origin.prepared) (g : Retention I.first J), RetestAlong I J g)
    (solved : SolvedRoomCofinal origin.prepared) :
    ClosedVisibleMember Q.X Q.i Q.r Q.Z Q.j Q.multiple Q.clock Q.w := by
  apply Reached.elim coarse
  intro I hI
  apply Reached.elim hI
  intro V hV
  obtain ⟨B,r,refs,plan,clock,_,closed,quiet,_,_,_,⟨v₀,hv₀,clockEq,_⟩,⟨pwB,oneB,blockRoom⟩,blockStart,
    members⟩ := hV
  subst clockEq
  refine (Q.closed_member_of_family arrays library retest solved B (refs := refs) (plan := plan) hv₀ closed
    quiet (closed.sectionParents quiet)
    (fun J p _ through tailJ =>
      Retention.SectionParents.compose solved (closed.sectionParents quiet) closed quiet p through tailJ)
    Q.Z.oldFree B.retention.oldFree oneB blockRoom blockStart ?_).toVisible
  intro J p v hv adm through _ w reg unit cmp room
  obtain ⟨D, h⟩ := members J p v hv adm through w reg unit cmp room (2*Q.multiple) 3
  exact ⟨D, fun acc => (h acc).elim fun E ⟨C, e, L, _, _, meas, err, _⟩ => E.reached _ ⟨C, e, L, _, meas, err⟩⟩

#print axioms closed_member_of_coarse_family

/-- The promoted visible reader uses the coarse member on the slice that
holds only the original free inputs. -/
theorem closed_member_of_coarse_family_across (coarse : CoarseFamilyAcross Q.Z Q.j Q.θ)
    (arrays : PureSelectedGraphArrays origin.prepared)
    (library : RelativePrimitiveNearLibrary origin.prepared)
    (retest : ∀ (I J : Endpoint origin.prepared) (g : Retention I.first J), RetestAlong I J g)
    (solved : SolvedRoomCofinal origin.prepared) :
    ClosedVisibleMember Q.X Q.i Q.r Q.Z Q.j Q.multiple Q.clock Q.w := by
  apply Reached.elim coarse
  intro I hI
  apply Reached.elim hI
  intro V hV
  obtain ⟨B,r,refs,plan,clock,⟨_,closed,quiet,_,_,⟨v₀,hv₀,clockEq,_⟩,
    ⟨pwB,oneB,blockRoom⟩,blockStart⟩,_,members⟩ := hV
  subst clockEq
  refine (Q.closed_member_of_family arrays library retest solved B (refs := refs) (plan := plan) hv₀ closed
    quiet (closed.sectionParents quiet)
    (fun J p _ through tailJ =>
      Retention.SectionParents.compose solved (closed.sectionParents quiet) closed quiet p through tailJ)
    id (fun _ => rfl) oneB blockRoom blockStart ?_).toVisible
  intro J p v hv adm through anchored w reg unit cmp room
  have rootRoom : StageWidth.hasRoom w J.oldFree := by
    rw [show (fun i => p.free (I.oldFree i)) = J.oldFree from funext p.oldFree] at room
    exact room
  obtain ⟨D,_,h⟩ := members J p v hv adm (through.raise (flag := .allow)) anchored w reg unit cmp rootRoom
    (2*Q.multiple) 3
  exact ⟨D, fun acc => (h acc).elim fun E ⟨C,e,L,st,_,meas,err,_,_,_,_⟩ => E.reached _ ⟨C,e,L,_,meas,err⟩⟩

#print axioms closed_member_of_coarse_family_across

end Hilbert16.CleanRoom.InductionCases.PromotionCall

namespace Hilbert16.CleanRoom.InductionCases
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}

/-- The closed calibrated members of the visible promotion, from the selected
graph arrays, the relative primitive library, the finite retests and the
cofinal solved rooms. Source: `05-elimination.tex:636–673,836–869,984–1015`. -/
theorem closed_visible_members (arrays : PureSelectedGraphArrays origin.prepared)
    (library : RelativePrimitiveNearLibrary origin.prepared)
    (retest : ∀ (I J : Endpoint origin.prepared) (g : Retention I.first J), RetestAlong I J g)
    (solved : SolvedRoomCofinal origin.prepared) : ClosedVisibleMembers origin := by
  intro given X i r δ high act Z j l s w θ center _ coarse trans
  let Q : PromotionCall origin := ⟨X,i,r,.visible δ,given,high,act,Z,j,l,s,w,θ,center,trans⟩
  exact Q.closed_member_of_coarse_family coarse arrays library retest solved

#print axioms closed_visible_members

end Hilbert16.CleanRoom.InductionCases
