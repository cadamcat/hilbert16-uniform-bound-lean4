import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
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
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AlignedBlockMember
import Hilbert16.CleanRoom.Tools.BlockStartRoom
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedGroupedRequest
import Hilbert16.CleanRoom.Tools.ClosedIncrementalRetention
import Hilbert16.CleanRoom.Tools.ClosedMemberStartRoom
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ClosedPhysicalMemberReplay
import Hilbert16.CleanRoom.Tools.ClosedPhysicalMemberWidth
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedTables
import Hilbert16.CleanRoom.Tools.ClosedVisibleMembersAssembly
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.LiftedMemberLayoutAt
import Hilbert16.CleanRoom.Tools.MeasuredCenterNear
import Hilbert16.CleanRoom.Tools.MeasuredCenterStart
import Hilbert16.CleanRoom.Tools.MemberSectionParents
import Hilbert16.CleanRoom.Tools.MemberStartRoom
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.NamedReplaySuffix
import Hilbert16.CleanRoom.Tools.OpeningUnits
import Hilbert16.CleanRoom.Tools.OutputNear
import Hilbert16.CleanRoom.Tools.PaddedEndpoint
import Hilbert16.CleanRoom.Tools.PermittedRealization
import Hilbert16.CleanRoom.Tools.PhysicalSelectedCenter
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionFinalConditioning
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
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RelativeNearInsertion
import Hilbert16.CleanRoom.Tools.RelativeNearPermittedAlong
import Hilbert16.CleanRoom.Tools.ReplayedMeasuredCenterAt
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.StartRoomRoomIn
import Hilbert16.CleanRoom.Tools.StartRoomWith
import Hilbert16.CleanRoom.Tools.UnboundedClosedMember
import Hilbert16.CleanRoom.Tools.UnboundedResponse
import Hilbert16.CleanRoom.Tools.UnboundedResponseMembers
import Hilbert16.CleanRoom.Tools.UnboundedVisibleBlock
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The closed members of the visible center at unbounded ratio over an aligned block

The calibrated member of a closed block is read on the realization of the
physically based lower plan, which adds exactly one input to the start of the
block: an ordinary input or a free one. When the start of the block is anchored
at its completed hits, such a realization is fixed by its projection and its
missed input, so the half floor of its width at its
anchors is the floor at the completed hits, the records at the completed hits
are the records at the start anchors, and the room about the final anchors
gives the start room and the power room of the block along its hits. The
normalized block of a visible response at unbounded ratio is such a block; its
hits are a selection of the hits of the response.
Source: `05-elimination.tex:233–262,383–401,636–673,818–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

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
width at half the center floor. Each member is also given that its realization
adds exactly one input to the start of the block. -/
theorem closed_member_of_family_center_counted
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
    {pwB : ℕ} (oneB : 1 ≤ pwB)
    (blockRoom : RoomIn (I.anchors.point ∘ (I.indexAt V B.earlier ∘ v₀))
      (Q.θ.value ∘ B.clock ∘ (I.indexAt V B.earlier ∘ v₀)) pwB
      (frozenSlice B.retention.free (I.anchors.point ∘ (I.indexAt V B.earlier ∘ v₀))) I.field.core.realDomain)
    (blockStart : B.retention.StartRoomAlong (I.indexAt V B.earlier ∘ v₀)
      (Q.θ.value ∘ B.clock ∘ (I.indexAt V B.earlier ∘ v₀)))
    (members : ∀ (J : Endpoint origin.prepared) (p : Retention I J) (v : ℕ → ℕ),
      J.n + J.k = I.n + I.k + 1 → StrictMono v →
      p.Admitted ((I.indexAt V B.earlier ∘ v₀) ∘ v) → p.ClosedThrough ((I.indexAt V B.earlier ∘ v₀) ∘ v) true →
      p.ClosedThroughFront ((I.indexAt V B.earlier ∘ v₀) ∘ v) true →
      (∃ u : ℕ → ℕ, p.ClosedAdvance V J.first ((I.indexAt V B.earlier ∘ v₀) ∘ v) (v₀ ∘ v) u) →
      ∀ w : StageWidth J, w.Regular J → w.moderateUnit J →
        ComparableLogs (w.current J ∘ J.anchors.point) (Q.θ.value ∘ B.clock ∘ (I.indexAt V B.earlier ∘ v₀) ∘ v) →
        (∀ᶠ a in atTop, Q.θ.value (B.clock ((I.indexAt V B.earlier ∘ v₀) (v a))) / 2 ≤
          w.current J (J.anchors.point a)) →
        StageWidth.hasRoom w (fun j => p.free (B.retention.free j)) →
        ∃ powers : Powers, ∀ accuracy : ℕ, Reached origin.prepared fun E =>
          ∃ (C : Segment Q.Z J E) (e : ℕ) (L : Layout C e r),
            MeasuredCenterStart Q.j B plan refs p ((I.indexAt V B.earlier ∘ v₀) ∘ v) w (2*Q.multiple) (max 3 2)
              accuracy powers C L) :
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
      (frozenSlice B.retention.free (I.anchors.point ∘ (I.indexAt V B.earlier ∘ v₀ ∘ vm)))
      I.field.core.realDomain :=
    blockRoom.along hvm
  have ρsmall : Tendsto (Q.θ.value ∘ B.clock ∘ (I.indexAt V B.earlier ∘ v₀ ∘ vm)) atTop (𝓝 0) :=
    θsmall.comp (closed.strictMono.comp ((Endpoint.indexAt_strictMono B.earlier).comp
      (hv₀.comp hvm))).tendsto_atTop
  have admitted : p.Admitted (I.indexAt V B.earlier ∘ v₀ ∘ vm) := adm
  have memberBlock := admitted.room_of_block (q := B.retention) ρsmall oneB blockAlong
  have σsmall : Tendsto (S.lower.width.current J ∘ J.anchors.point) atTop (𝓝 0) :=
    (S.realizes.1.comp ht.tendsto_atTop).congr' (width.mono fun i h => h.symm)
  have σpos : ∀ᶠ i in atTop, 0 < (S.lower.width.current J ∘ J.anchors.point) i := by
    filter_upwards [width] with i hi
    change 0 < S.lower.width.current J (W.point i)
    rw [hi]
    exact S.lower.positive _
  have room : StageWidth.hasRoom (J := J) S.lower.width (fun j => p.free (B.retention.free j)) :=
    memberBlock.of_comparable ρsmall (Eventually.of_forall fun i => Q.θ.positive _) σsmall σpos comparable
  obtain ⟨K,N,hK,hN,powers⟩ := S.realizes.powers
  have half : ∀ᶠ a in atTop, Q.θ.value (B.clock ((I.indexAt V B.earlier ∘ v₀) (vm a))) / 2 ≤
      S.lower.width.current J (J.anchors.point a) := by
    filter_upwards [width, ht.tendsto_atTop.eventually close] with a hw hc
    change Q.θ.value (B.clock (I.indexAt V B.earlier (v₀ (ψ (t a))))) / 2 ≤ S.lower.width.current J (W.point a)
    rw [hw]
    rw [Real.dist_eq, abs_le, along (t a)] at hc
    linarith [hc.1]
  have countJ : J.n + J.k = I.n + I.k + 1 := S.lowerOne
  obtain ⟨cpow,choose⟩ := members J p vm countJ hvm admitted (through true) (throughF true) advance S.lower.width regular unit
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
  obtain ⟨C,e,L,measure⟩ := hE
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

/-- A power room changes with its width only where the width does. -/
private theorem roomIn_congr {N : ℕ} {a : ℕ → Space N} {ρ ρ' : ℕ → ℝ} {pw : ℕ}
    {slice : ℕ → Set (Space N)} {U : Set (Space N)} (h : RoomIn a ρ pw slice U)
    (e : ∀ᶠ i in atTop, ρ i = ρ' i) : RoomIn a ρ' pw slice U := by
  obtain ⟨c, hc, ev⟩ := h
  refine ⟨c, hc, ?_⟩
  filter_upwards [ev, e] with i hi he x hx
  apply hi
  unfold region at hx ⊢
  rw [he]
  exact hx

/-- Over a block anchored at its completed hits, the floor of a realization which
adds one input, at its anchors, is its floor at the completed hits with the
missed input of its anchors. -/
theorem _root_.Hilbert16.CleanRoom.Segment.aligned_floor_at {source : RootCertificate P A}
    {X I V : Endpoint source} (B : Segment X I V) (aligned : B.ReferenceAligned) {D : Endpoint source}
    {p : Retention I D} (addedJ : D.n + D.k = I.n + I.k + 1) {cJ : Fin (D.n + D.k)}
    (hcJ : cJ ∉ Set.range p.position) {v : ℕ → ℕ} (hv : Tendsto v atTop atTop)
    (hits : ∀ c, p.project (D.anchors.point c) = I.anchors.point ((I.indexAt V B.earlier ∘ v) c))
    {δ : ℕ → ℝ} {w : StageWidth D} (half : ∀ᶠ c in atTop, δ c ≤ w.current D (D.anchors.point c)) :
    ∀ᶠ c in atTop, ∀ y : Space (D.n + D.k),
      p.project y = I.inputAt V B.earlier (V.anchors.point (v c)) →
      y cJ = D.anchors.point c cJ → δ c ≤ w.current D y := by
  filter_upwards [half, hv.eventually aligned] with c hc hal y proj added
  have proj' : p.project y = p.project (D.anchors.point c) := by
    rw [proj, hits c]
    exact hal
  rw [p.point_eq_of_project_at addedJ hcJ proj' added]
  exact hc

/-- The transverse value of the call tends to zero. -/
theorem θ_tendsto_zero : Tendsto Q.θ.value atTop (𝓝 0) := by
  obtain ⟨_,_,_,_,_,lim,_⟩ := Q.center.1
  have h := lim.abs
  rw [abs_zero] at h
  exact h.congr fun i => (Q.transverse.1 i).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- A closed block on a strict closed start without quiet stores, which pairs
its parents before the center sections and ends with a section followed by
selections, keeps the room about its final anchors in a width bounded below by
a power of the transverse value along its hits, and whose start is anchored at
its completed hits, supplies the closed calibrated visible member along its
hits, once its realizations with one added input of either kind are measured
centers at the completed hits whenever their width has half the transverse
value as a floor there. -/
theorem closed_member_of_aligned_block
    (arrays : PureSelectedGraphArrays origin.prepared)
    (library : RelativePrimitiveNearLibrary origin.prepared)
    (retest : ∀ (I J : Endpoint origin.prepared) (g : Retention I.first J), RetestAlong I J g)
    (solved : SolvedRoomCofinal origin.prepared)
    {I V : Endpoint origin.prepared} (B : Segment Q.Z I V) {r : ℕ} {refs : Fin r ↪ Fin (I.n+I.k)}
    (closed : B.retention.Closed B.clock) (quiet : B.retention.NoQuietStores)
    (parents : B.retention.SectionParents B.clock) (tailI : Instruction.SelectTail I.instructions)
    {ρ : ℕ → ℝ} (room : B.KeepsRoom ρ) {K : ℕ}
    (visibleRoom : ∀ᶠ c in atTop, Q.θ.value (B.index c) ^ K ≤ B.hitScale ρ c)
    (aligned : B.ReferenceAligned)
    (members : ∀ (J : Endpoint origin.prepared) (p : Retention I J) (v : ℕ → ℕ), StrictMono v →
      p.Admitted (I.indexAt V B.earlier ∘ v) → p.ClosedThrough (I.indexAt V B.earlier ∘ v) true →
      I.d = J.d → J.n + J.k = I.n + I.k + 1 → ∀ cJ : Fin (J.n + J.k), cJ ∉ Set.range p.position →
      ∀ ω : StageWidth J, ω.Regular J →
        ComparableLogs (ω.current J ∘ J.anchors.point) (Q.θ.value ∘ (B.index ∘ v)) →
        (∀ᶠ c in atTop, ∀ y : Space (J.n + J.k),
          p.project y = I.inputAt V B.earlier (V.anchors.point (v c)) →
          y cJ = J.anchors.point c cJ →
          Q.θ.value (B.index (v c)) / 2 ≤ ω.current J y) →
        ∃ powers : Powers, ∀ accuracy : ℕ, Reached origin.prepared fun D =>
          ∃ (M₀ : Segment Q.Z J D) (M : Layout M₀ 1 r),
            MeasuredCenterNear Q.j B [] refs p (I.indexAt V B.earlier ∘ v) v ω (2*Q.multiple) (max 3 2)
              accuracy powers M₀ M) :
    ClosedUnboundedMember Q.X Q.i Q.r Q.Z Q.j Q.multiple Q.clock Q.w B.index := by
  have startClock : StrictMono (I.indexAt V B.earlier) := Endpoint.indexAt_strictMono B.earlier
  have indexStrict : StrictMono B.index := closed.strictMono.comp startClock
  have θunit : ∀ᶠ c in atTop, Q.θ.value (B.index c) ≤ 1 :=
    indexStrict.tendsto_atTop.eventually (Q.θ_tendsto_zero.eventually (ge_mem_nhds zero_lt_one))
  have blockStart : B.retention.StartRoomAlong (I.indexAt V B.earlier ∘ id)
      (Q.θ.value ∘ B.clock ∘ (I.indexAt V B.earlier ∘ id)) := by
    apply B.aligned_startRoomAlong aligned room tendsto_id (K := K)
    filter_upwards [θunit, visibleRoom] with c h1 h2
    exact ⟨(Q.θ.positive _).le, h1, h2⟩
  have startMin : B.retention.StartRoomAlong (I.indexAt V B.earlier ∘ id)
      (fun c => min 1 (Q.θ.value (B.index c))) := by
    apply B.aligned_startRoomAlong aligned room tendsto_id (K := K)
    filter_upwards [visibleRoom] with c h2
    have nonneg : 0 ≤ min 1 (Q.θ.value (B.index c)) := le_min zero_le_one (Q.θ.positive _).le
    exact ⟨nonneg, min_le_left _ _, (pow_le_pow_left₀ nonneg (min_le_right _ _) K).trans h2⟩
  obtain ⟨pwB, oneB, roomMin⟩ := startMin.roomIn (startClock.comp strictMono_id)
    (fun c => lt_min one_pos (Q.θ.positive _)) (fun c => min_le_left _ _) closed.starts.retained_free_mem
  have blockRoom : RoomIn (I.anchors.point ∘ (I.indexAt V B.earlier ∘ id))
      (Q.θ.value ∘ B.clock ∘ (I.indexAt V B.earlier ∘ id)) pwB
      (frozenSlice B.retention.free (I.anchors.point ∘ (I.indexAt V B.earlier ∘ id))) I.field.core.realDomain := by
    apply roomIn_congr roomMin
    filter_upwards [θunit] with c h
    exact min_eq_right h
  refine Q.closed_member_of_family_center_counted arrays library retest solved B (refs := refs) (plan := [])
    (v₀ := id) strictMono_id closed quiet parents
    (fun J p {_} through tailJ => Retention.compose_sectionParents_of_tail solved closed quiet tailI p through tailJ)
    oneB blockRoom blockStart ?_
  intro J p v countJ hv adm through _ _ w reg _ cmp half _
  obtain ⟨cJ, hcJ, _⟩ := p.missing_unique countJ
  have count : I.d = J.d := through.2.2 rfl
  have floor := B.aligned_floor_at aligned countJ hcJ hv.tendsto_atTop (v := v)
    (fun c => adm.toReplays.hits c) half
  obtain ⟨powers, h⟩ := members J p v hv adm through count countJ cJ hcJ w reg cmp floor
  refine ⟨powers, fun accuracy => (h accuracy).elim fun E ⟨M₀, M, meas⟩ => E.reached _ ⟨M₀, 1, M, ?_⟩⟩
  exact meas.toStart adm.starts
    (meas.start_error aligned (hv.tendsto_atTop.comp (Endpoint.indexAt_strictMono M₀.earlier).tendsto_atTop))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- A visible response of the center at unbounded ratio whose start is anchored
at its completed hits supplies the closed calibrated visible member along its
hits: its normalized block, on a selection of its hits, is again anchored at its
completed hits. Source: `05-elimination.tex:233–262,383–401,818–869,984–1015`. -/
theorem closed_member_of_unbounded_response
    (arrays : PureSelectedGraphArrays origin.prepared)
    (library : RelativePrimitiveNearLibrary origin.prepared)
    (retest : ∀ (I J : Endpoint origin.prepared) (g : Retention I.first J), RetestAlong I J g)
    (solved : SolvedRoomCofinal origin.prepared)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    {I E : Endpoint origin.prepared} (C : Segment Q.Z I E) {q : ℕ} {L : Layout C 0 q}
    (response : C.VisibleResponse Q.j L) (seen : Visible Q.θ (Q.Z.samples Q.j))
    {nz : ¬ (E.slots (C.outputSlot Q.j response.regular.1.slots)).core.tree.array.IsZero}
    (unbounded : UnboundedRatio C response.regular.1 Q.j Q.multiple Q.w nz) :
    C.ReferenceAligned → ClosedUnboundedMember Q.X Q.i Q.r Q.Z Q.j Q.multiple Q.clock Q.w C.index := by
  have hl : 0 < Q.multiple := Q.center.1.2.2.2.1
  apply Reached.elim (Q.center.1.physical_selected_section_with_ancestor (by have := Q.large; omega))
  intro U hU
  apply Reached.elim hU
  rintro K ⟨_, _, _, _, _, _, _, _, _, _, _, _, W₀, J₀, before, sec, tail, steps, only, _, _⟩
  obtain ⟨I₂, E₂, C₂, u, L₂, hu, indexBC, indexB, _, closed, quiet, parents, tailI, _, roomB, alignedB,
    members⟩ :=
    unbounded_visible_block solved calculus arrays C Q.j response seen hl Q.transverse.1 unbounded
      sec before tail steps only
  intro alignedC
  have aligned := alignedB alignedC
  obtain ⟨Kv, _, hK⟩ := seen
  have indexStrict : StrictMono C₂.asThickness.padded.index :=
    closed.strictMono.comp (Endpoint.indexAt_strictMono _)
  have visibleRoom : ∀ᶠ c in atTop, Q.θ.value (C₂.asThickness.padded.index c) ^ Kv ≤
      C₂.asThickness.padded.hitScale (fun a => min 1 |Q.Z.samples Q.j (C₂.clock a)|) c := by
    filter_upwards [indexStrict.tendsto_atTop.eventually hK,
      indexStrict.tendsto_atTop.eventually (Q.θ_tendsto_zero.eventually (ge_mem_nhds zero_lt_one))] with c h1 h2
    show Q.θ.value (C₂.asThickness.padded.index c) ^ Kv ≤
      min 1 |Q.Z.samples Q.j (C₂.asThickness.padded.index c)|
    exact le_min (pow_le_one₀ (Q.θ.positive _).le h2) h1
  have member := Q.closed_member_of_aligned_block arrays library retest solved C₂.asThickness.padded
    closed quiet parents tailI roomB visibleRoom aligned
    (refs := L₂.records) (fun J p v hv adm through count addedJ cJ hcJ ω reg cmp floor => by
      rw [indexB] at cmp floor
      exact members J p v hv adm through count addedJ cJ hcJ ω reg cmp floor (max 3 2))
  exact ClosedUnboundedMember.of_selection hu indexBC member

#print axioms closed_member_of_family_center_counted
#print axioms Segment.aligned_floor_at
#print axioms closed_member_of_aligned_block
#print axioms closed_member_of_unbounded_response

end Hilbert16.CleanRoom.InductionCases.PromotionCall
