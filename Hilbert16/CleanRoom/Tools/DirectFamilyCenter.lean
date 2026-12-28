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
import Hilbert16.CleanRoom.AmbientProjection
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
import Hilbert16.CleanRoom.Tools.AdmittedRegularCut
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.BlockStartRoom
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.DirectMemberRequest
import Hilbert16.CleanRoom.Tools.DirectMemberRoom
import Hilbert16.CleanRoom.Tools.DirectMemberSection
import Hilbert16.CleanRoom.Tools.DirectMemberWidth
import Hilbert16.CleanRoom.Tools.MeasuredCenterStart
import Hilbert16.CleanRoom.Tools.MemberSectionParents
import Hilbert16.CleanRoom.Tools.MemberStartRoom
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.NamedReplaySuffix
import Hilbert16.CleanRoom.Tools.OpeningUnits
import Hilbert16.CleanRoom.Tools.OutputNear
import Hilbert16.CleanRoom.Tools.PermittedRealization
import Hilbert16.CleanRoom.Tools.PhysicalAxisSelectedExit
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionFinalConditioning
import Hilbert16.CleanRoom.Tools.PromotionFinalNumericalSensitivity
import Hilbert16.CleanRoom.Tools.PromotionFinalNumericalValue
import Hilbert16.CleanRoom.Tools.PromotionFinalResidual
import Hilbert16.CleanRoom.Tools.PromotionFinalWidthRestriction
import Hilbert16.CleanRoom.Tools.PromotionPassiveFibers
import Hilbert16.CleanRoom.Tools.PromotionPhysicalFloor
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLowerPlan
import Hilbert16.CleanRoom.Tools.PromotionPhysicalPoints
import Hilbert16.CleanRoom.Tools.PromotionRelativeChain
import Hilbert16.CleanRoom.Tools.PromotionResidualCount
import Hilbert16.CleanRoom.Tools.PromotionSectionRowLibrary
import Hilbert16.CleanRoom.Tools.RealizationSelectTail
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RelativeNearInsertion
import Hilbert16.CleanRoom.Tools.RelativeNearPermittedAlong
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.StartRoomWith
import Hilbert16.CleanRoom.Tools.UnboundedClosedMember
import Hilbert16.CleanRoom.Tools.UnboundedFamilyCenter
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The closed member of the visible center at unbounded ratio from a block on the center

A closed block on the physical section of the center, whose start is the section
of a parent with the signed physical value as its transverse anchor value, which
has the power room and the start room of the transverse value along its clock,
supplies the closed calibrated visible member along the selection of the center:
the physical section is selected along the hits of the block and carries the
physically based lower plan, its realization adds one input to the start of the
block, and the measured member on the realization, which runs on the section of
the center, is read through the section parent of its start. That parent carries
the exact physical width, its comparison with the parent of the center keeps the
start room of the block, and the lift request on it calibrates the member.
Source: `05-elimination.tex:233–262,383–401,636–673,818–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases.PromotionCall
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination LiftRequest
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (Q : PromotionCall origin)

private theorem direct_selected_dimensions {X Y : Endpoint origin.prepared} {s : ℕ → ℕ}
    (h : X.SelectedFields Y s) : X.n = Y.n ∧ X.k = Y.k ∧ X.m = Y.m ∧ X.d = Y.d ∧ X.frame = Y.frame := by
  obtain ⟨_,_,rfl,_,_,_⟩ := h
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem direct_promotion_index_heq {l l' m m' k k' : ℕ} (hl : l=l') (hm : m=m') (hk : k=k')
    {p : Promotion l m k} {q : Promotion l' m' k'} (same : HEq p q) : HEq p.residual.index q.residual.index := by
  subst l' m' k'
  rw [eq_of_heq same]

private theorem direct_promotion_sign_eq {l l' m m' k k' : ℕ} (hl : l=l') (hm : m=m') (hk : k=k')
    {p : Promotion l m k} {q : Promotion l' m' k'} (same : HEq p q) : p.sign=q.sign := by
  subst l' m' k'
  rw [eq_of_heq same]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 20000000 in
/-- A closed block on the physical section of the center, on a strict closed
start without quiet stores whose start is the section of a parent with the
signed physical value along the clock, with the power room and the start room of
the transverse value along its clock, and whose realizations with one added input
are measured centers at their own start anchors with powers fixed before the
record accuracy, supplies the closed calibrated visible member along the
selection of the center. -/
theorem direct_family_center
    (arrays : PureSelectedGraphArrays origin.prepared)
    (library : RelativePrimitiveNearLibrary origin.prepared)
    (retest : ∀ (I J : Endpoint origin.prepared) (g : Retention I.first J), RetestAlong I J g)
    (solved : SolvedRoomCofinal origin.prepared)
    {Hc : ProjectedPhysicalCenter Q.X Q.Z Q.clock Q.w} (axis : Hc.HasAxis Q.i Q.r Q.j Q.multiple)
    (θ' : NumericalWidth) (hθ' : ∀ x, θ'.value x = Q.θ.value (Hc.selection x))
    {G D V : Endpoint origin.prepared} (sd : SectionOf G D) (B : Segment Hc.lower D V) {r : ℕ}
    {refs : Fin r ↪ Fin (D.n+D.k)} {plan : List (PendingStep D.m D.k)}
    (closed : B.retention.Closed B.clock) (quiet : B.retention.NoQuietStores)
    (signedG : ∀ c, G.anchors.point c sd.transverseIndex = Q.w (Hc.selection (B.clock c)))
    {sg : Bool} (fixedSign : ∀ c, Q.w (Hc.selection (B.clock c)) =
      lateralSign sg * Q.θ.value (Hc.selection (B.clock c)))
    {pwB : ℕ} (oneB : 1 ≤ pwB)
    (blockRoom : RoomIn (D.anchors.point ∘ D.indexAt V B.earlier)
      (θ'.value ∘ B.clock ∘ D.indexAt V B.earlier) pwB
      (frozenSlice B.retention.free (D.anchors.point ∘ D.indexAt V B.earlier)) D.field.core.realDomain)
    (blockStart : B.retention.StartRoomAlong (D.indexAt V B.earlier)
      (θ'.value ∘ B.clock ∘ D.indexAt V B.earlier))
    (members : ∀ (J : Endpoint origin.prepared) (p : Retention D J) (v : ℕ → ℕ),
      J.n + J.k = D.n + D.k + 1 → StrictMono v →
      p.Admitted (D.indexAt V B.earlier ∘ v) → p.ClosedThrough (D.indexAt V B.earlier ∘ v) true →
      p.ClosedThroughFront (D.indexAt V B.earlier ∘ v) true →
      (∃ u : ℕ → ℕ, p.ClosedAdvance V J.first (D.indexAt V B.earlier ∘ v) v u) →
      ∀ w : StageWidth J, w.Regular J → w.moderateUnit J →
        ComparableLogs (w.current J ∘ J.anchors.point) (θ'.value ∘ B.clock ∘ D.indexAt V B.earlier ∘ v) →
        (∀ᶠ a in atTop, θ'.value (B.clock (D.indexAt V B.earlier (v a))) / 2 ≤
          w.current J (J.anchors.point a)) →
        StageWidth.hasRoom w (fun j => p.free (B.retention.free j)) →
        ∃ powers : Powers, ∀ accuracy : ℕ, Reached origin.prepared fun E =>
          ∃ (C : Segment Hc.lower J E) (e : ℕ) (L : Layout C e r),
            MeasuredCenterStart (Hc.selectedSlot Q.j) B plan refs p (D.indexAt V B.earlier ∘ v) w
              (2*Q.multiple) (max 3 2) accuracy powers C L) :
    ClosedUnboundedMember Q.X Q.i Q.r Q.Z Q.j Q.multiple Q.clock Q.w Hc.selection := by
  have hh : StrictMono (D.indexAt V B.earlier) := Endpoint.indexAt_strictMono B.earlier
  have θsmall : Tendsto θ'.value atTop (𝓝 0) := θ'.tends_zero
  have wsmall : Tendsto Q.w atTop (𝓝 0) := by
    obtain ⟨_,_,_,_,_,lim,_⟩ := Q.center.1
    exact lim
  -- the physical section selected along the hits of the block, and the lower plan
  obtain ⟨Gv, K, secK, fieldsK, sameGv, earlyGv, heightGv⟩ := sd.selected_along hh
  have signedV : ∀ a, Gv.anchors.point a secK.transverseIndex =
      (Q.w ∘ Hc.selection) (B.clock (D.indexAt V B.earlier a)) :=
    fun a => (heightGv a).trans (signedG _)
  have physical : ∀ a, |Gv.anchors.point a secK.transverseIndex| =
      θ'.value (B.clock (D.indexAt V B.earlier a)) := by
    intro a
    rw [signedV a, hθ']
    exact (Q.transverse.1 _).symm
  obtain ⟨S,_,close⟩ := FloorPlan.physically_based_lower_plan_with_comparison B θ' (D.indexAt V B.earlier) secK fieldsK hh physical
    library retest Q.available.1
  let ψ := S.physical.extension.subsequence ∘ S.time
  have hψ : StrictMono ψ := S.physical.extension.strictMono.comp S.strict
  have along : ∀ i, S.lower.extension.subsequence i = D.indexAt V B.earlier (ψ i) := fun i => congrFun S.clock i
  have perm : S.lower.Permitted B [] := by
    apply S.lower.permitted_along_near_of_library B [] ψ hψ along _ library S.row.forget S.realizes.1
    intro center mem
    simp at mem
  obtain ⟨Tag,Y,W,H,p,t,z,ht,hz,clockRel,node,free,ord,adm,through,throughF,tailJ,primitiveRows,points,_,regular,
    width,_,J₀,u₀,g₀,first₀,ins₀,data₀,corrected₀⟩ := perm.realized_named Q.available.1 arrays S.realizes.1
  have zEq : z = ψ ∘ t := funext fun i =>
    (Endpoint.indexAt_strictMono B.earlier).injective ((clockRel i).symm.trans (along (t i)))
  subst zEq
  let J := H.endpoint
  let vm := ψ ∘ t
  have hvm : StrictMono vm := hψ.comp ht
  have advance : ∃ u : ℕ → ℕ, p.ClosedAdvance V J.first (D.indexAt V B.earlier ∘ vm) vm u := by
    subst first₀
    exact ⟨u₀, Endpoint.Earlier.replay_named_suffix_closed B.earlier p Q.available.1 arrays hz rfl data₀ g₀ ins₀
      corrected₀⟩
  have sclock : S.lower.extension.subsequence ∘ t = D.indexAt V B.earlier ∘ vm :=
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
      (θ'.value ∘ B.clock ∘ D.indexAt V B.earlier ∘ vm) := by
    obtain ⟨_, c, K', hc, hK', ev⟩ := S.realizes
    refine ⟨c, K', hc, hK', ?_⟩
    filter_upwards [width, ht.tendsto_atTop.eventually ev] with i hw hev
    change c * |Real.log (θ'.value (B.clock (D.indexAt V B.earlier (ψ (t i)))))| ≤
        |Real.log (S.lower.width.current J (W.point i))| ∧
      |Real.log (S.lower.width.current J (W.point i))| ≤
        K' * |Real.log (θ'.value (B.clock (D.indexAt V B.earlier (ψ (t i)))))|
    rw [hw, ← along (t i)]
    exact hev
  have blockAlong : RoomIn (D.anchors.point ∘ (D.indexAt V B.earlier ∘ vm))
      (θ'.value ∘ B.clock ∘ (D.indexAt V B.earlier ∘ vm)) pwB
      (frozenSlice B.retention.free (D.anchors.point ∘ (D.indexAt V B.earlier ∘ vm)))
      D.field.core.realDomain :=
    blockRoom.along hvm
  have ρsmall : Tendsto (θ'.value ∘ B.clock ∘ (D.indexAt V B.earlier ∘ vm)) atTop (𝓝 0) :=
    θsmall.comp (closed.strictMono.comp (hh.comp hvm)).tendsto_atTop
  have admitted : p.Admitted (D.indexAt V B.earlier ∘ vm) := adm
  have memberBlock := admitted.room_of_block (q := B.retention) ρsmall oneB blockAlong
  have σsmall : Tendsto (S.lower.width.current J ∘ J.anchors.point) atTop (𝓝 0) :=
    (S.realizes.1.comp ht.tendsto_atTop).congr' (width.mono fun i h => h.symm)
  have σpos : ∀ᶠ i in atTop, 0 < (S.lower.width.current J ∘ J.anchors.point) i := by
    filter_upwards [width] with i hi
    change 0 < S.lower.width.current J (W.point i)
    rw [hi]
    exact S.lower.positive _
  have room : StageWidth.hasRoom (J := J) S.lower.width (fun j => p.free (B.retention.free j)) :=
    memberBlock.of_comparable ρsmall (Eventually.of_forall fun i => θ'.positive _) σsmall σpos comparable
  obtain ⟨Kp,N,hK,hN,powers⟩ := S.realizes.powers
  have half : ∀ᶠ a in atTop, θ'.value (B.clock (D.indexAt V B.earlier (vm a))) / 2 ≤
      S.lower.width.current J (J.anchors.point a) := by
    filter_upwards [width, ht.tendsto_atTop.eventually close] with a hw hc
    change θ'.value (B.clock (D.indexAt V B.earlier (ψ (t a)))) / 2 ≤ S.lower.width.current J (W.point a)
    rw [hw]
    rw [Real.dist_eq, abs_le, along (t a)] at hc
    linarith [hc.1]
  have countJ : J.n + J.k = D.n + D.k + 1 := S.lowerOne
  obtain ⟨cpow,choose⟩ := members J p vm countJ hvm admitted (through true) (throughF true) advance
    S.lower.width regular unit comparable half room
  -- the room of the realization, read from the block before the precision is chosen
  have startSmall : Tendsto (θ'.value ∘ B.clock ∘ D.indexAt V B.earlier) atTop (𝓝 0) :=
    θsmall.comp (closed.strictMono.comp hh).tendsto_atTop
  obtain ⟨cR,pR,hcR,roomR⟩ := Retention.Admitted.startRoom_of_block (clock := D.indexAt V B.earlier) (v := vm)
    admitted hvm (fun _ => (θ'.positive _).le) startSmall blockStart
  let prec := max (selectedPrecision cpow Kp)
    (promotionThreshold (cpow.weakenWidth (2*Kp)) 2 + 2*pR + 2)
  have hP : selectedPrecision cpow Kp ≤ prec := le_max_left _ _
  have hroom : promotionThreshold (cpow.weakenWidth (2*Kp)) 2 + 2*pR + 2 ≤ prec :=
    le_max_right _ _
  have beyond : promotionThreshold (cpow.weakenWidth (2*Kp)) 2 + (2*pR+1) + 1 <
      2*prec := by omega
  have target : 2*pR+1 ≤ prec := by omega
  apply Reached.elim (choose (2*N*prec))
  intro E hE
  obtain ⟨C,e,L,measure⟩ := hE
  obtain ⟨ok,keeps,_,_,extra,_,hitsC,_,_,_,_⟩ := id measure
  have one : e = 1 := L.exogenous_one_of_residual p S.lower S.lowerOne rfl rfl extra
  subst e
  have pthrough := through true
  have pclosed : p.Closed (D.indexAt V B.earlier ∘ vm) := pthrough.closed
  have count : D.d = J.d := pthrough.2.2 rfl
  have pquiet : p.NoQuietStores := p.noQuietStores_of_count count
  have cret : C.retention = B.retention.compose p := keeps.retention_eq
  have cclock : C.clock = B.clock ∘ (D.indexAt V B.earlier ∘ vm) := keeps.1
  have cClosed : C.retention.Closed C.clock := by
    rw [cret, cclock]
    exact Retention.Closed.compose_closed solved closed pclosed
  -- the section parent of the start of the member
  have added : D.n + D.k < J.n + J.k := by omega
  obtain ⟨Um, sec, gm, gclosed, gsame, gquiet, gdim, gins, gpos⟩ :=
    Segment.member_section solved Hc.zeroSection sd closed quiet p pthrough tailJ added
  have gclosed' : gm.Closed C.clock := by rw [cclock]; exact gclosed
  have gsame' : gm.SameStage C.clock := by rw [cclock]; exact gsame
  have gins' : C.retention.sameInsertion gm := by rw [cret]; exact gins
  have heightU : ∀ᶠ i in atTop, Um.anchors.point i sec.transverseIndex =
      (Q.w ∘ Hc.selection) (B.clock (S.lower.extension.subsequence (t i))) := by
    filter_upwards [gsame'.section_height Hc.zeroSection sec gpos] with i hi
    rw [hi, Hc.width, cclock, along (t i)]
    rfl
  -- the exact physical width on the section parent
  have ancestor : ∃ (U K' : Endpoint origin.prepared) (_ : K'.Earlier D) (_ : SectionOf U K')
      (tail : List Instruction), D.instructions = K'.instructions ++ tail ∧
      (∀ i ∈ tail, i = .select) ∧ U.SameCalculatedFields Gv ∧ U.Earlier Gv :=
    ⟨G, D, Or.inl rfl, sd, [], (List.append_nil _).symm, fun _ h => (List.not_mem_nil h).elim,
      sameGv, earlyGv⟩
  have smallW : Tendsto ((Q.w ∘ Hc.selection) ∘ B.clock ∘ D.indexAt V B.earlier) atTop (𝓝 0) :=
    wsmall.comp (Hc.strict.comp (closed.strictMono.comp hh)).tendsto_atTop
  have pclosed' : p.Closed (S.lower.extension.subsequence ∘ t) := by
    rw [sclock]
    exact pclosed
  obtain ⟨w, ret, physicalWidth, reg, moderate, form, rows, exactValue, retNode, retFree, retOrd, retPass,
      fibers, nodeEq, freeEq, hm, hk, hn, hd, sig⟩ :=
    direct_physical_width S H secK hh fieldsK signedV smallW ancestor p t ht node free
      admitted.toReplays.primitive points pclosed' pquiet tailJ primitiveRows sec heightU
  -- the retained ranges and the sensitivity of the new residual
  have shapeK := direct_selected_dimensions (origin := origin) fieldsK
  have frameGv : Gv.frame = D.frame := secK.2.2.2.1.frame_eq.trans shapeK.2.2.2.2.symm
  obtain ⟨nodes, frees⟩ := direct_retained_ranges (B := B) (C := C) Hc.zeroSection frameGv sec p ret gm
    nodeEq freeEq gins'.1 gins'.2.1 keeps.2.1 keeps.2.2.1
  obtain ⟨chain⟩ := S.chain
  have gn : Gv.n = D.n+1 := secK.1.trans (congrArg (· + 1) shapeK.1.symm)
  have gk : D.k = Gv.k := shapeK.2.1.trans secK.2.1.symm
  have pos : 0 < Gv.n := by omega
  obtain ⟨promotion,ξ,zz,prescribed,direct,feedback,promotionWidth,chainData,sensitivity⟩ :=
    FloorPlan.ChainShape.physical_sensitivity chain pos S.ordinaryCount sg Q.available.1 ret retNode retFree
      retOrd retPass fibers hm hk hn hd sig sec.zero_parent_base rows w physicalWidth reg
  have res := FloorPlan.physical_residual_layout S chain L p pos gn gk rfl rfl (heq_of_eq ord) (heq_of_eq free)
    sg extra
  have residual := res.trans (direct_promotion_index_heq rfl hm hk prescribed).symm
  have signEq : promotion.sign = sg := direct_promotion_sign_eq rfl hm hk prescribed
  -- the lift request on the section parent
  have cPassive : C.retention.Passive := cClosed.passive
  obtain ⟨R, mode, widthR, retR, _, indexR, closedR, quietR⟩ :=
    LiftRequest.of_member_section Hc.zeroSection L sec gm gclosed' gquiet gdim gins' gpos cPassive promotion w
      promotionWidth reg moderate residual
      ⟨ξ, zz, direct, feedback, chainData.weaken_retention nodes frees, sensitivity⟩
  let floorW := alongFloor θ' C.index hitsC.strict
  have hu : StrictMono (J.indexAt E C.earlier) := Endpoint.indexAt_strictMono C.earlier
  have tick : ∀ a, C.index a = B.clock (S.lower.extension.subsequence (t (J.indexAt E C.earlier a))) := by
    intro a
    change C.clock (J.indexAt E C.earlier a) = _
    rw [cclock, along]
    rfl
  have reference : ∀ᶠ a in atTop, floorW.value a = R.base (R.referenceIndex a) := by
    filter_upwards [hu.tendsto_atTop.eventually exactValue] with a ha
    rw [indexR]
    change θ'.value (C.index a) = R.width.current Um (Um.anchors.point (J.indexAt E C.earlier a))
    rw [widthR, ha, tick]
  have physicalR : ∀ᶠ a in atTop, R.physicalWidth (R.referenceIndex a) =
      lateralSign promotion.sign * floorW.value a := by
    filter_upwards [hu.tendsto_atTop.eventually heightU] with a ha
    rw [indexR]
    change Um.anchors.point (J.indexAt E C.earlier a) sec.transverseIndex = _
    rw [ha, signEq]
    change Q.w (Hc.selection _) = lateralSign sg * θ'.value (C.index a)
    rw [fixedSign, hθ', tick]
  have formR : R.width.logRemainder Um := by
    rw [widthR]
    exact form
  have compare : ∀ᶠ a in atTop, 0 < C.hitScale (S.lower.width.current J ∘ J.anchors.point) a ∧
      floorW.value a^Kp ≤ C.hitScale (S.lower.width.current J ∘ J.anchors.point) a ∧
      C.hitScale (S.lower.width.current J ∘ J.anchors.point) a^N ≤ floorW.value a := by
    filter_upwards [hu.tendsto_atTop.eventually width, (ht.comp hu).tendsto_atTop.eventually powers]
      with a hw hp
    change 0 < S.lower.width.current J (W.point (J.indexAt E C.earlier a)) ∧
      (θ'.value (C.index a))^Kp ≤ S.lower.width.current J (W.point (J.indexAt E C.earlier a)) ∧
      S.lower.width.current J (W.point (J.indexAt E C.earlier a))^N ≤ θ'.value (C.index a)
    rw [hw, tick]
    exact ⟨S.lower.positive _, hp.1, hp.2⟩
  have restricted : ∀ x ∈ J.field.core.realDomain,
      S.lower.width.current J x = R.width.current Um (Um.inputAt J R.augmented.2.2.2.1 x) := by
    rw [widthR]
    exact FloorPlan.final_width_restriction S sec hm hk hn hd rfl rfl rfl rfl w S.lower.width physicalWidth
      HEq.rfl
  -- the start room of the comparison of the parents
  have hzc : Tendsto C.clock atTop atTop := cClosed.strictMono.tendsto_atTop
  have hitsB := Retention.Starts.project_anchors B.initial
  have base : ∀ᶠ y in atTop, ∀ j : Fin Hc.lower.k,
      J.field.freeInput (J.anchors.point y) (p.free (B.retention.free j)) =
        Hc.lower.field.freeInput (Hc.lower.anchors.point (C.clock y)) j := by
    filter_upwards [(hh.comp hvm).tendsto_atTop.eventually hitsB] with y hy j
    have hit := adm.toReplays.hits y
    rw [cclock]
    change J.anchors.point y (Fin.natAdd J.n (p.free (B.retention.free j))) =
      Hc.lower.anchors.point (B.clock (D.indexAt V B.earlier (vm y))) (Fin.natAdd Hc.lower.n j)
    have e1 := congrFun hit (Fin.natAdd D.n (B.retention.free j))
    have e2 := congrFun hy (Fin.natAdd Hc.lower.n j)
    simp only [Retention.project, Fin.append_right] at e1 e2
    rw [e1]
    exact e2
  have freeRel : ∀ (j : Fin Hc.ambient.k) (j' : Fin Hc.lower.k), j.val = j'.val →
      (gm.free j).val = (p.free (B.retention.free j')).val := by
    intro j j' hj
    have e := heq_embedding_val Hc.zeroSection.2.1.symm sec.2.1.symm gins'.2.1.symm j
    rw [e, ← keeps.2.2.1]
    exact congrArg (fun x => (C.retention.free x).val) (Fin.ext hj)
  have roomG : gm.StartRoomWith (θ'.value ∘ C.clock) cR pR := by
    apply Retention.startRoomWith_of_member_section Hc.zeroSection sec gm hzc freeRel base
      (fun _ => (θ'.positive _).le) (Eventually.of_forall fun _ => θ'.small _) hcR
    rw [cclock]
    exact roomR
  have roomRet : R.retention.StartRoomWith (θ'.value ∘ C.clock) cR pR := by
    rw [retR]
    exact roomG
  have floor : ∀ t, (θ'.value ∘ C.clock) (R.referenceIndex t) = floorW.value t := by
    intro t
    rw [indexR]
    rfl
  exact direct_member_of_request axis L p cpow Kp N prec hP S.lower.width measure R closedR quietR mode
    floorW reference physicalR formR compare restricted hcR roomRet (fun _ => (θ'.positive _).le) floor
    beyond target ⟨id, strictMono_id, rfl⟩

#print axioms direct_family_center

end Hilbert16.CleanRoom.InductionCases.PromotionCall
