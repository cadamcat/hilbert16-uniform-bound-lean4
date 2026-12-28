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
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorPowers
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PrefixBounds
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
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.CleanRoom.Tools.OpeningUnits
import Hilbert16.CleanRoom.Tools.PhysicalAxisOnClock
import Hilbert16.CleanRoom.Tools.PhysicalPromotionCenter
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionFinalAssembly
import Hilbert16.CleanRoom.Tools.PromotionFinalConditioning
import Hilbert16.CleanRoom.Tools.PromotionFinalNumericalSensitivity
import Hilbert16.CleanRoom.Tools.PromotionFinalNumericalValue
import Hilbert16.CleanRoom.Tools.PromotionFinalResidual
import Hilbert16.CleanRoom.Tools.PromotionFinalRetainedRanges
import Hilbert16.CleanRoom.Tools.PromotionFinalSelectedRequest
import Hilbert16.CleanRoom.Tools.PromotionGroupedMeasuredConditioning
import Hilbert16.CleanRoom.Tools.PromotionGroupedSelectedLayout
import Hilbert16.CleanRoom.Tools.PromotionIncrementalPhysicalRetention
import Hilbert16.CleanRoom.Tools.PromotionLiftAssembly
import Hilbert16.CleanRoom.Tools.PromotionPassiveFibers
import Hilbert16.CleanRoom.Tools.PromotionPhysicalFamily
import Hilbert16.CleanRoom.Tools.PromotionPhysicalFloor
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLowerPlan
import Hilbert16.CleanRoom.Tools.PromotionPhysicalMemberReplay
import Hilbert16.CleanRoom.Tools.PromotionPhysicalMemberWidth
import Hilbert16.CleanRoom.Tools.PromotionPhysicalPoints
import Hilbert16.CleanRoom.Tools.PromotionResidualCount
import Hilbert16.CleanRoom.Tools.PromotionSectionRowLibrary
import Hilbert16.CleanRoom.Tools.PromotionSelectedAdmission
import Hilbert16.CleanRoom.Tools.PromotionSelectedChangeAdmission
import Hilbert16.CleanRoom.Tools.PromotionSelectedPowerComparison
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RelativeNearInsertion
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The negligible-center promotion from the prescribed floor

Choose the physical numerical residual and its exact lower
realization before any lower accuracy. Then choose the fixed
lower powers, request the needed reference-record accuracy, and
reconstruct the actual physical member with its calibrated lift.
Source: `05-elimination.tex:636–673,836–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases.PromotionCall
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination LiftRequest

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (Q : PromotionCall origin)

/-- The selected replay retains the actual scaling-center witnesses.
Source: `05-elimination.tex:636–673,733–766,838–858`. -/
def SelectedPromotionReplay : Prop :=
  ∀ (J E : Endpoint origin.prepared) (C : Segment Q.Z J E) (r : ℕ) (L : Layout C 1 r),
    C.Hits → Q.Z.n+Q.Z.k < J.n+J.k → L.Regular →
    ∃ M : Q.PhysicalMemberReplay C,
      ∀ (j : ℕ) (c : Change M.lower.m M.lower.k), M.member.changes[j]? = some c → M.member.SelectedScalingAdmission j c

private theorem selected_dimensions {X Y : Endpoint origin.prepared} {s : ℕ → ℕ} (h : X.SelectedFields Y s) :
    X.n = Y.n ∧ X.k = Y.k ∧ X.m = Y.m ∧ X.d = Y.d ∧ X.frame = Y.frame := by
  obtain ⟨_,_,rfl,_,_,_⟩ := h
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem signature_of_frame {a b a' b' : ℕ} {F : FlagSignature a b} {G : FlagSignature a' b'}
    (h : (⟨a,b,F⟩ : Σ a b : ℕ, FlagSignature a b) = ⟨a',b',G⟩) : HEq F G := by
  cases h
  rfl

private theorem frame_of_heq {a b a' b' : ℕ} {F : FlagSignature a b} {G : FlagSignature a' b'}
    (ha : a = a') (hb : b = b') (same : HEq F G) :
    (⟨a,b,F⟩ : Σ a b : ℕ, FlagSignature a b) = ⟨a',b',G⟩ := by
  subst a' b'
  rw [eq_of_heq same]

private theorem embedding_zero_heq {a b : ℕ} (size : a=b) {f : Fin 1 ↪ Fin a} {g : Fin 1 ↪ Fin b}
    (same : HEq f g) : HEq (f 0) (g 0) := by
  subst b
  rw [eq_of_heq same]

private theorem promotion_index_heq {l l' m m' k k' : ℕ} (hl : l=l') (hm : m=m') (hk : k=k')
    {p : Promotion l m k} {q : Promotion l' m' k'} (same : HEq p q) : HEq p.residual.index q.residual.index := by
  subst l' m' k'
  rw [eq_of_heq same]

private theorem promotion_sign_eq {l l' m m' k k' : ℕ} (hl : l=l') (hm : m=m') (hk : k=k')
    {p : Promotion l m k} {q : Promotion l' m' k'} (same : HEq p q) : p.sign=q.sign := by
  subst l' m' k'
  rw [eq_of_heq same]

private theorem physical_promotion_heq {G : Endpoint origin.prepared} {R : FloorPlan G} (h : FloorPlan.ChainShape R)
    (pos : 0 < G.n) {a b : ℕ} (same : a=b) (da : a+1 = R.extension.ordinaryCount)
    (db : b+1 = R.extension.ordinaryCount) (sg : Bool) :
    HEq (h.physicalPromotion pos da sg) (h.physicalPromotion pos db sg) := by
  subst b
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 10500000 in
/-- The permitted physical numerical floor, the universal lower
family, and its actual selected replay supply the calibrated
visible member. -/
theorem calibrated_member_of_physical_family (coarse : CoarseOutput Q.Z Q.j Q.θ)
    (library : RelativePrimitiveNearLibrary origin.prepared)
    (retest : ∀ (I J : Endpoint origin.prepared) (g : Retention I.first J), RetestAlong I J g) : Q.CalibratedVisibleMember := by
  apply Reached.elim (Q.physical_family coarse library retest)
  intro I hI
  apply Reached.elim hI
  intro V hV
  obtain ⟨B,r,refs,plan,centers,H₀,v,G,D,sec,S,sg,committed,reference,aligned,axis,hv,Hclock,oldFields,physical,signed,sign,_,ancestor,perm,chart⟩ := hV
  obtain ⟨Tag,d,Y,W,H,p,t,ht,node,free,ord,points,scales,primitive,start,regular,width,all⟩ := chart
  have count : I.d = d := start.count
  subst d
  let J := H.endpoint
  have jn₀ : J.n = S.lower.extension.ordinaryCount := rfl
  have jk₀ : J.k = S.lower.extension.freeCount := rfl
  have jm₀ : J.m = S.lower.extension.scaleCount := rfl
  have jd₀ : J.d = I.d := rfl
  have log : S.lower.width.logRemainder J := by
    cases eq : S.lower.remainder with
    | none => exact Or.inl (by simp [FloorPlan.width,eq])
    | some cv => exact Or.inr ⟨cv.1,cv.2,by simp [FloorPlan.width,eq]⟩
  have unit : S.lower.width.moderateUnit J := by
    unfold Width.moderateUnit
    rcases log with eq | ⟨c,u,eq⟩
    · rw [eq]; exact OpeningCharge.constant_admitted _ _ _
    · rw [eq]; exact OpeningCharge.log_admitted _ _ _ c u
  obtain ⟨K,N,hK,hN,powers⟩ := S.realizes.powers
  obtain ⟨profile,requests,choose⟩ := all S.lower.width rfl regular unit (2*Q.multiple) 3
  let prec := 2*N*selectedPrecision (profile.powers profile.shape.length) K
  apply Reached.elim (choose prec)
  intro E hE
  obtain ⟨C,e,L,member⟩ := hE
  have measure := member.1
  obtain ⟨ok,keeps,consume,record,extra,field,controlled,kept,_,_,_⟩ := member.1
  have one : e = 1 := L.exogenous_one_of_residual p S.lower S.lowerOne jn₀ jk₀ extra
  subst e
  have added : Q.Z.n+Q.Z.k < J.n+J.k := by
    have ordinary : Q.Z.n ≤ I.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective B.retention.ordinary B.retention.ordinary.injective
    have free : Q.Z.k ≤ I.k := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective B.retention.free B.retention.free.injective
    have balance := S.lowerOne
    change S.lower.extension.ordinaryCount+S.lower.extension.freeCount = I.n+I.k+1 at balance
    omega
  obtain ⟨M⟩ := Q.physical_member_replay C member.2.2 controlled.1 added
  obtain ⟨L',ready,perm',records,exogenous,anchor,square,domain,output⟩ := M.grouped_layout L ok
  let s := S.lower.extension.subsequence ∘ t
  have clock : C.clock = B.clock ∘ S.lower.extension.subsequence ∘ t := keeps.1
  have unequal : I ≠ J := by
    intro eq
    have ord := congrArg Endpoint.n eq
    have fr := congrArg Endpoint.k eq
    have count := S.lowerOne
    change S.lower.extension.ordinaryCount+S.lower.extension.freeCount = I.n+I.k+1 at count
    omega
  obtain ⟨w,physicalWidth,reg,moderate,form,rows,exactValue,_⟩ :=
    physical_width_of_selected_member S H M sec hv oldFields signed ancestor p t ht node points start primitive clock
  obtain ⟨w',selectedWidth,_⟩ := Width.regular_on_selected_fields regular M.lowerFields
    ((Endpoint.indexAt_strictMono C.earlier).comp M.strictA)
  have shape := selected_dimensions (origin := origin) M.lowerFields
  have oldShape := selected_dimensions (origin := origin) oldFields
  have jm : M.lower.m = S.lower.extension.scaleCount := shape.2.2.1.symm.trans jm₀
  have jk : M.lower.k = S.lower.extension.freeCount := shape.2.1.symm.trans jk₀
  have jn : M.lower.n = S.lower.extension.ordinaryCount := shape.1.symm.trans jn₀
  have jd : M.lower.d = I.d := shape.2.2.2.1.symm.trans jd₀
  have frame : M.ambient.frame = ⟨S.physical.extension.scaleCount,S.physical.extension.freeCount,S.physical.extension.signature⟩ := by
    rw [M.zeroSection.2.2.2.1.frame_eq,← shape.2.2.2.2]
    exact frame_of_heq S.scaleCount S.freeCount S.signature
  have hm := congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.1) frame
  have hk := congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.2.1) frame
  have hn : M.ambient.n = S.physical.extension.ordinaryCount := M.zeroSection.1.trans ((congrArg (· + 1) jn).trans S.ordinaryCount)
  have hd : M.ambient.d = G.d := M.zeroSection.2.2.1.trans (jd.trans (oldShape.2.2.2.1.trans sec.2.2.1.symm))
  have gn : G.n = I.n+1 := sec.1.trans (congrArg (· + 1) oldShape.1.symm)
  have gk : I.k = G.k := oldShape.2.1.trans sec.2.1.symm
  have pos : 0 < G.n := by omega
  obtain ⟨ret,retNode,retFree,retOrd,retPass,fibers,nodeEq,freeEq⟩ :=
    incremental_physical_retention S M p start unequal (heq_of_eq node) (heq_of_eq free) hn ancestor
  obtain ⟨nodes,frees⟩ := selected_retained_ranges M sec oldFields p ret nodeEq freeEq M.ambientNodes M.ambientFree keeps
  obtain ⟨chain⟩ := S.chain
  have dim : M.lower.n+1 = S.physical.extension.ordinaryCount := (congrArg (· + 1) jn).trans S.ordinaryCount
  obtain ⟨promotion,ξ,z,prescribed,direct,feedback,promotionWidth,chainData,sensitivity⟩ :=
    FloorPlan.ChainShape.physical_sensitivity chain pos dim sg Q.available.1 ret retNode retFree retOrd retPass fibers
      hm hk hn hd (signature_of_frame frame) M.zeroSection.zero_parent_base rows w physicalWidth reg
  have pEq := prescribed.trans (physical_promotion_heq (origin := origin) chain pos jn dim S.ordinaryCount sg)
  have res := FloorPlan.physical_residual_layout S chain L p pos gn gk jn₀ jk₀ (heq_of_eq ord) (heq_of_eq free) sg extra
  have exo := embedding_zero_heq (congrArg₂ Nat.add shape.1.symm shape.2.1.symm) exogenous
  have residual := exo.trans (res.trans ((promotion_index_heq jn hm hk pEq).symm))
  have signEq : promotion.sign = sg := promotion_sign_eq jn hm hk pEq
  have finalSign := selected_reference_sign S M t sg clock sign
  obtain ⟨R,mode,ref,physical,form',literal,restricted⟩ := selected_request_of_chain S M L' promotion ret nodes frees w w'
    physicalWidth selectedWidth reg moderate form promotionWidth residual ξ z direct feedback chainData sensitivity
    hm hk hn hd jm jk jn jd exactValue (by rwa [signEq])
  have comparison := selected_reference_powers S M t ht width clock K N powers
  have positive : ∀ᶠ a in atTop, 0 ≤ C.hitScale (S.lower.width.current J ∘ J.anchors.point) a := by
    filter_upwards [(Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually width] with a ha
    change 0 ≤ S.lower.width.current J (J.anchors.point (J.indexAt E C.earlier a))
    exact (S.lower.positive _).le.trans_eq ha.symm
  exact calibrated_member_of_grouped_request M L L' p start.starts aligned profile K N S.lower.width w' selectedWidth
    measure positive ready records exogenous anchor square domain output R literal mode ref physical form' comparison restricted

#print axioms calibrated_member_of_physical_family

end Hilbert16.CleanRoom.InductionCases.PromotionCall

namespace Hilbert16.CleanRoom.InductionCases
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}

/-- The selected primitive library and finite retests furnish the
promotion case in all three modes. -/
theorem promote_of_physical_replay (insert : InsertFloor origin.prepared) (room : InitialRoom origin.prepared)
    (library : RelativePrimitiveNearLibrary origin.prepared)
    (retest : ∀ (I J : Endpoint origin.prepared) (g : Retention I.first J), RetestAlong I J g) : Promote origin :=
  promote_of_calibrated_member insert room (fun Q _ _ coarse => Q.calibrated_member_of_physical_family coarse library retest)

#print axioms promote_of_physical_replay

end Hilbert16.CleanRoom.InductionCases
