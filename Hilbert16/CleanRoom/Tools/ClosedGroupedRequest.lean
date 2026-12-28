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
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedPhysicalMemberReplay
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.LiftStartFloor
import Hilbert16.CleanRoom.Tools.MeasuredCenterStart
import Hilbert16.CleanRoom.Tools.MeasuredMemberNear
import Hilbert16.CleanRoom.Tools.MeasuredPrecision
import Hilbert16.CleanRoom.Tools.OutputNear
import Hilbert16.CleanRoom.Tools.PhysicalAxisSelectedExit
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionClosedMember
import Hilbert16.CleanRoom.Tools.PromotionFinalConditioning
import Hilbert16.CleanRoom.Tools.PromotionFinalLiftRequest
import Hilbert16.CleanRoom.Tools.PromotionFinalSelectedRequest
import Hilbert16.CleanRoom.Tools.PromotionFinalWidthRestriction
import Hilbert16.CleanRoom.Tools.PromotionGroupedMeasuredConditioning
import Hilbert16.CleanRoom.Tools.PromotionGroupedRequest
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLowerPlan
import Hilbert16.CleanRoom.Tools.PromotionPhysicalMemberReplay
import Hilbert16.CleanRoom.Tools.PromotionPhysicalPoints
import Hilbert16.CleanRoom.Tools.PromotionReferenceAlignment
import Hilbert16.CleanRoom.Tools.PromotionRelativeChain
import Hilbert16.CleanRoom.Tools.PromotionScalingAsThickness
import Hilbert16.CleanRoom.Tools.PromotionSectionIndex
import Hilbert16.CleanRoom.Tools.PromotionSelectedInventory
import Hilbert16.CleanRoom.Tools.PromotionSelectedMemberLayout
import Hilbert16.CleanRoom.Tools.PromotionSelectedPowerComparison
import Hilbert16.CleanRoom.Tools.PromotionSelectedRecordData
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedRecordsNear
import Hilbert16.CleanRoom.Tools.StartRoomWith
import Hilbert16.CleanRoom.Tools.UnboundedClosedMember
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The calibrated lift request over a closed start

The actual matched physical parents of a member over a strict closed start,
and their immediate zero sections, identify the original physical coordinates
and the unique exposed residual; the lift request starts on the strict closed
comparison of the parents, which stores no quiet names. The measured precision
selected after the fixed powers pays calibration on the replayed layout.
Source: `05-elimination.tex:233–269,383–401,636–673,750–766,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

section

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J E X' J' E' : Endpoint source} {C : Segment X J E} {D : Segment X' J' E'}

/-- The selected literal fields and actual hit map carry the charges of the
inventory at the hits to the selected hit clock. -/
theorem selected_inventory_charges {u v : ℕ → ℕ} (start : J.SelectedFields J' u)
    (final : E.SelectedFields E' v) (hv : StrictMono v)
    (changes : HEq D.changes C.changes) (map : HEq D.atStart C.atStart)
    (named : Factors.named J.m J'.instructions = Factors.named J.m J.instructions)
    {ρ : ℕ → ℝ} (charges : C.chargesAtHits ρ) :
    ∀ γ ∈ Factors.inventory J'.F J'.instructions D.changes,
      Factors.moderate γ (fun a => J'.field.scale (D.atStart (E'.anchors.point a))) (C.hitScale ρ ∘ v) := by
  obtain ⟨_,HJ,rfl,_,_,_⟩ := start
  obtain ⟨_,HE,rfl,_,points,_⟩ := final
  have list := eq_of_heq changes
  have input := eq_of_heq map
  intro γ mem
  change γ ∈ Factors.inventory J.F HJ.endpoint.instructions D.changes at mem
  rw [list,Factors.inventory_eq_of_named J.F named] at mem
  obtain ⟨p,hp⟩ := charges γ mem
  refine ⟨p,?_⟩
  filter_upwards [hv.tendsto_atTop.eventually hp] with a ha
  have point : D.atStart (HE.endpoint.anchors.point a) = C.atStart (E.anchors.point (v a)) := by
    rw [input]
    exact congrArg C.atStart (congrFun points a)
  have scale : HJ.endpoint.field.scale (D.atStart (HE.endpoint.anchors.point a)) =
      J.field.scale (C.atStart (E.anchors.point (v a))) := by
    rw [point]
    rfl
  dsimp only [Function.comp_apply] at ha ⊢
  rw [scale]
  exact ha

end

#print axioms selected_inventory_charges

end Hilbert16.CleanRoom.Segment

namespace Hilbert16.CleanRoom.InductionCases
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

section

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Z J E : Endpoint source} {i : Fin (X.d+1)} {p₀ : ℕ} {j : Fin (Z.d+1)} {l : ℕ}
  {s : ℕ → ℕ} {v : ℕ → ℝ} {C : Segment Z J E}
  (M : ClosedPhysicalMember C i p₀ j l s v) (L : Layout M.member 1 r)

private theorem zero_append_heq' {n l : ℕ} (dim : n = l+1) :
    HEq (0 : Space n) (Fin.append (0 : Space l) (0 : Space 1)) := by
  subst n
  apply heq_of_eq
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Construct the physical promotion lift request over a closed start from the
actual aligned sections, calibrated width and independent
residual's logarithmic derivative test. -/
theorem ClosedPhysicalMember.promotion_request
    (p : Promotion M.lower.n M.ambient.m M.ambient.k) (w : StageWidth M.ambient)
    (width : HEq w (p.width (d := M.ambient.d+1)))
    (regular : w.Regular M.ambient) (moderate : w.moderateUnit M.ambient)
    (residual : HEq (L.exogenous 0) p.residual.index)
    (sensitivity : ∃ a z, HEq a p.directSlot ∧ HEq z (Fin.castAdd M.ambient.k (Fin.last M.lower.n)) ∧
      ResidualChain p M.retain M.ambient w a True ∧ LogSensitivity M.ambient w a z 1) :
    ∃ R : LiftRequest M.center.ambient M.ambient L,
      R.mode = .promotion (M.ambient.d+1) (0 : Space M.lower.n) p 0 ∧
      R.width = w ∧ R.retention = M.retain ∧ R.referenceIndex = M.t ∧ R.retention.Closed R.clock ∧
      R.retention.NoQuietStores := by
  have base : HEq M.ambient.b (Fin.append (0 : Space M.lower.n) (0 : Space 1)) := by
    rw [M.zeroSection.zero_parent_base]
    exact zero_append_heq' M.zeroSection.1
  let R : LiftRequest M.center.ambient M.ambient L :=
    { center := M.center.zeroSection
      augmented := M.zeroSection
      retention := M.retain
      clock := id
      starts := M.starts.1.starts
      aligned := fun a => by
        rw [M.zeroSection.index_id,M.center.zeroSection.index_id,M.clock,M.startIndex]
        rfl
      lower_inputs := M.lowerInputs
      transverse_input := M.transverseInput
      free_inputs := M.freeInputs
      lower_slots := fun i => by
        have count : M.center.lower.d = M.lower.d :=
          M.center.zeroSection.2.2.1.symm.trans (M.starts.2.2.trans M.zeroSection.2.2.1)
        rw [M.retain.slot_eq_cast M.starts.2.2, M.member.retention.slot_eq_cast count]
        rfl
      mode := .promotion (M.ambient.d+1) (0 : Space M.lower.n) p 0
      width := w
      prescribed := ⟨rfl,M.zeroSection.1.symm,base,width⟩
      regular := regular
      unit_moderate := moderate
      promotion_slot := by
        intro l d b' p' ξ eq
        cases eq
        exact residual
      sensitivity := by
        intro l d b' p' ξ eq
        cases eq
        exact sensitivity }
  refine ⟨R,rfl,rfl,rfl,?_,M.starts.1,M.starts.2.1⟩
  funext a
  change M.ambient.indexAt M.lower M.zeroSection.2.2.2.1 (M.lower.indexAt M.final M.member.earlier a) = M.t a
  rw [M.zeroSection.index_id,M.startIndex]
  rfl

#print axioms ClosedPhysicalMember.promotion_request

end

namespace PromotionCall
open LiftRequest

section

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {Q : PromotionCall origin} {I V G J E : Endpoint origin.prepared}
  {B : Segment Q.Z I V} {v : ℕ → ℕ} (S : FloorPlan.PhysicalLowerPlan (G := G) B Q.θ v)
  {C : Segment Q.Z J E} (M : Q.PhysicalMemberReplay C (fun g => g.ClosedQuietStart)) (L : Layout M.member 1 r)

set_option backward.isDefEq.respectTransparency false in
/-- The selected chain and exact physical numerical width produce
the actual aligned lift request, with its reference floor, sign,
full ordinary unit and exact restriction receipt. -/
theorem closed_request_of_chain (p : Promotion M.lower.n M.ambient.m M.ambient.k)
    (ret : Retention G M.ambient) (nodes : range M.retain.node ⊆ range ret.node)
    (free : range M.retain.free ⊆ range ret.free)
    (w : StageWidth M.ambient) (w' : StageWidth M.lower)
    (physicalWidth : HEq w S.physical.width) (selectedWidth : HEq w' S.lower.width)
    (regular : w.Regular M.ambient) (moderate : w.moderateUnit M.ambient) (form : w.logRemainder M.ambient)
    (promotionWidth : HEq w (p.width (d := M.ambient.d+1)))
    (residual : HEq (L.exogenous 0) p.residual.index)
    (ξ z : Fin (M.ambient.n+M.ambient.k)) (direct : HEq ξ p.directSlot)
    (feedback : HEq z (Fin.castAdd M.ambient.k (Fin.last M.lower.n)))
    (chain : ResidualChain p ret M.ambient w ξ True) (sensitivity : LogSensitivity M.ambient w ξ z 1)
    (hm : M.ambient.m = S.physical.extension.scaleCount) (hk : M.ambient.k = S.physical.extension.freeCount)
    (hn : M.ambient.n = S.physical.extension.ordinaryCount) (hd : M.ambient.d = G.d)
    (jm : M.lower.m = S.lower.extension.scaleCount) (jk : M.lower.k = S.lower.extension.freeCount)
    (jn : M.lower.n = S.lower.extension.ordinaryCount) (jd : M.lower.d = I.d)
    (exactValue : ∀ᶠ a in atTop, w.current M.ambient (M.ambient.anchors.point a) = Q.θ.value (C.index (M.a a)))
    (sign : ∀ a, M.ambient.anchors.point a M.zeroSection.transverseIndex =
      lateralSign p.sign * Q.θ.value (C.index (M.a a))) :
    ∃ R : LiftRequest M.center.ambient M.ambient L,
      R.mode = .promotion (M.ambient.d+1) (0 : Space M.lower.n) p 0 ∧
      (∀ᶠ a in atTop, M.referenceFloor.value a = R.base (R.referenceIndex a)) ∧
      (∀ᶠ a in atTop, R.physicalWidth (R.referenceIndex a) = lateralSign p.sign * M.referenceFloor.value a) ∧
      R.width.logRemainder M.ambient ∧ R.retention.Closed R.clock ∧ R.retention.NoQuietStores ∧
      (∀ x ∈ M.lower.field.core.realDomain,
        w'.current M.lower x = R.width.current M.ambient (M.ambient.inputAt M.lower R.augmented.2.2.2.1 x)) ∧
      R.retention = M.retain ∧ R.referenceIndex = M.t := by
  have relative := chain.weaken_retention nodes free
  obtain ⟨R,mode,width,retained,clock,closedR,quietR⟩ :=
    ClosedPhysicalMember.promotion_request M L p w promotionWidth regular moderate residual
    ⟨ξ,z,direct,feedback,relative,sensitivity⟩
  refine ⟨R,mode,?_,?_,?_,closedR,quietR,?_,retained,clock⟩
  · filter_upwards [M.strictT.tendsto_atTop.eventually exactValue] with a ha
    change Q.θ.value (C.index (M.a (M.t a))) = R.width.current M.ambient (M.ambient.anchors.point (R.referenceIndex a))
    rw [width,clock]
    exact ha.symm
  · apply Eventually.of_forall
    intro a
    change M.ambient.anchors.point (R.referenceIndex a) R.augmented.transverseIndex =
      lateralSign p.sign * Q.θ.value (C.index (M.a (M.t a)))
    rw [clock]
    exact sign (M.t a)
  · rw [width]; exact form
  · rw [width]
    exact FloorPlan.final_width_restriction S M.zeroSection hm hk hn hd jm jk jn jd w w' physicalWidth selectedWidth

#print axioms closed_request_of_chain

end

section

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {Q : PromotionCall origin} {I V J E : Endpoint origin.prepared}
  {B : Segment Q.Z I V} {C : Segment Q.Z J E} {Start : ∀ {U V : Endpoint origin.prepared}, Retention U V → Prop}
  (M : Q.PhysicalMemberReplay C Start) (L : Layout C 1 r) (L' : Layout M.member 1 r)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- The measured precision selected after the fixed powers and the power of
the start room pays calibration on the actual replayed layout to a power beyond
the room, the conditioned lift, and the nearness of the ambient hit to the
reference anchor, for a measured center with those powers. The member is
bounded near its anchors. -/
theorem closed_member_of_grouped_request_center
    (p₀ : Retention I J) {s : ℕ → ℕ} {plan : List (PendingStep I.m I.k)}
    {refs : Fin r ↪ Fin (I.n+I.k)} (powers : Powers) (K N precision : ℕ)
    (hp : selectedPrecision powers K ≤ precision)
    (w : StageWidth J) (w' : StageWidth M.lower) (width : HEq w' w)
    {st : ℕ} (measure : MeasuredCenterStart Q.j B plan refs p₀ s w (2*Q.multiple) 3 (2*N*precision) powers C L st)
    (regular : L'.asThickness.Regular) (records : HEq L'.records L.records) (exogenous : HEq L'.exogenous L.exogenous)
    (anchor : HEq L'.anchor (L.anchor ∘ (M.a ∘ M.t)))
    (square : HEq L'.square (L.square ∘ (M.a ∘ M.t)))
    (domain : HEq L'.domain (L.domain ∘ (M.a ∘ M.t)))
    (output : HEq L'.output (L.output ∘ (M.a ∘ M.t)))
    (R : LiftRequest M.center.ambient M.ambient L') {d l : ℕ} {c : Space l}
    {p : Promotion l M.ambient.m M.ambient.k} {ξ : Fin 1}
    (closedR : R.retention.Closed R.clock) (quietR : R.retention.NoQuietStores) (mode : R.mode = .promotion d c p ξ)
    (reference : ∀ᶠ a in atTop, M.referenceFloor.value a = R.base (R.referenceIndex a))
    (physical : ∀ᶠ a in atTop, R.physicalWidth (R.referenceIndex a) = lateralSign p.sign * M.referenceFloor.value a)
    (form : R.width.logRemainder M.ambient)
    (compare : ∀ᶠ a in atTop, let ρ := C.hitScale (w.current J ∘ J.anchors.point) (M.a (M.t a))
      0 < ρ ∧ M.referenceFloor.value a^K ≤ ρ ∧ ρ^N ≤ M.referenceFloor.value a)
    (restricted : ∀ x ∈ M.lower.field.core.realDomain,
      w'.current M.lower x = R.width.current M.ambient (M.ambient.inputAt M.lower R.augmented.2.2.2.1 x))
    {σ : ℕ → ℝ} {c₀ : ℝ} {p₁ : ℕ} (hc₀ : 0 < c₀) (room : R.retention.StartRoomWith σ c₀ p₁)
    (nonneg : ∀ a, 0 ≤ σ a) (floor : ∀ t, σ (R.referenceIndex t) = M.referenceFloor.value t)
    (beyond : promotionThreshold (powers.weakenWidth (2*K)) 2 + (2*p₁+1) + 1 <
      2*precision)
    (target : 2*p₁+1 ≤ precision) {hits : ℕ → ℕ}
    (selection : ∃ v : ℕ → ℕ, StrictMono v ∧ M.center.selection = hits ∘ v) :
    ClosedUnboundedMember Q.X Q.i Q.r Q.Z Q.j Q.multiple Q.clock Q.w hits := by
  obtain ⟨ok,keeps,consume,record,extra,field,_,charges,boundsC,kept,error⟩ := measure
  let sel := M.a ∘ M.t
  have hs : StrictMono sel := M.strictA.comp M.strictT
  let ρ := C.hitScale (w.current J ∘ J.anchors.point) ∘ sel
  have clock : (J.indexAt E C.earlier ∘ M.a) ∘ M.lower.indexAt M.final M.member.earlier =
      J.indexAt E C.earlier ∘ sel := by rw [M.startIndex]; rfl
  obtain ⟨widthClock,kept',error'⟩ := L.selected_reference_data L' hs M.lowerFields M.finalFields clock M.startMap
    records exogenous width kept error
  have error'' : L'.RecordError ρ (fun a j => M.lower.anchors.point (M.lower.indexAt M.final M.member.earlier a) (L'.records j))
      (2*N*precision) := by
    rw [widthClock] at error'
    exact error'
  have bounds := L.selected_member_bounds M.center.fields L' sel hs anchor square domain output boundsC
  have unitρ : ∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1 := by
    filter_upwards [compare, M.referenceFloor.tends_zero.eventually (gt_mem_nhds one_pos)] with a ha hf
    dsimp only at ha
    refine ⟨ha.1.le, ?_⟩
    rcases Nat.eq_zero_or_pos N with hN | hN
    · rw [hN, pow_zero] at ha
      linarith [ha.2.2]
    · exact (pow_le_one_iff_of_nonneg ha.1.le hN.ne').mp (ha.2.2.trans hf.le)
  have lower : 2*N*selectedPrecision powers K ≤ 2*N*precision :=
    Nat.mul_le_mul_left _ hp
  have bounds₀ := bounds.weaken_precision unitρ lower
  have error₀ := error''.weaken_precision unitρ lower
  have inventory := Segment.selected_inventory_charges M.lowerFields M.finalFields hs M.changes M.startMap M.named_eq
    charges
  let R' := R.asThickness
  have groupedHits := M.member.asThickness_hits M.hits
  have inventory' : ∀ γ ∈ Factors.inventory M.lower.F M.lower.instructions M.member.asThickness.changes,
      Factors.moderate γ (fun a => M.lower.field.scale (M.member.atStart (M.final.anchors.point a))) ρ := by
    intro γ mem
    apply inventory γ
    change γ ∈ Factors.inventory M.lower.F M.lower.instructions (M.member.changes.map Change.asThickness) at mem
    rwa [Change.asThickness_inventory] at mem
  have conditioned := R'.calibrated_selected_conditioning Q.available.1 mode groupedHits regular kept'
    M.referenceFloor reference physical form powers K N (ρ := ρ) compare bounds₀ error₀
    inventory'
  obtain ⟨moderate,schur,threshold,cal,_⟩ := conditioned
  have calAt := R'.calibratedAt_of_selected_records Q.available.1 mode groupedHits kept' M.referenceFloor reference
    physical form powers K N precision (ρ := ρ) compare bounds error'' hp beyond
  have magnitude : ∀ᶠ a in atTop, |R'.physicalWidth (R'.referenceIndex a)| = M.referenceFloor.value a := by
    filter_upwards [physical] with a ha
    change |R.physicalWidth (R.referenceIndex a)| = _
    rw [ha,abs_mul,abs_of_pos (M.referenceFloor.positive a)]
    cases p.sign <;> norm_num [lateralSign]
  have floorσ := R'.startFloor_of_calibration Q.available.1 mode cal M.referenceFloor magnitude nonneg floor
  have near := R'.near_of_selected_records Q.available.1 mode cal M.referenceFloor physical (ρ := ρ)
    (compare.mono fun _ h => ⟨h.1,h.2.2⟩) target (R'.ambientHit_error_of_exogenous_kept groupedHits kept' error'')
  have selectedField := Segment.selected_output_near M.center.fields M.lowerFields M.finalFields hs M.startMap
    M.retainedSlots width Q.j (M.center.selectedSlot Q.j) rfl ok.1.slots M.hits.slots (2*Q.multiple) field
  refine ⟨M.center,M.axis,selection,M.ambient,M.lower,M.final,r,M.member.asThickness,L'.asThickness,R',d,l,c,p,ξ,
    powers.weakenWidth (2*K),selectedPrecision powers K,
    groupedHits,w',closedR,quietR,mode,moderate,schur,threshold,cal,restricted,?_,
    ⟨σ,c₀,p₁,hc₀,room,1,2,one_pos,floorσ,calAt,near⟩⟩
  simpa only [one_mul,Segment.OutputNear,Segment.atStart,Segment.asThickness,Segment.outputSlot] using selectedField

set_option backward.isDefEq.respectTransparency false in
/-- The measured precision selected after the fixed powers and the power of
the start room pays calibration on the actual replayed layout to a power beyond
the room, the conditioned lift, and the nearness of the ambient hit to the
reference anchor. The member is bounded near its anchors. -/
theorem closed_member_of_grouped_request_near
    (p₀ : Retention I J) {s : ℕ → ℕ} {plan : List (PendingStep I.m I.k)}
    {refs : Fin r ↪ Fin (I.n+I.k)} (profile : PrefixData J) (K N precision : ℕ)
    (hp : selectedPrecision (profile.powers profile.shape.length) K ≤ precision)
    (w : StageWidth J) (w' : StageWidth M.lower) (width : HEq w' w)
    (measure : MeasuredMemberNear Q.j B plan refs p₀ s w (2*Q.multiple) 3 (2*N*precision) profile C L)
    (positive : ∀ᶠ a in atTop, 0 ≤ C.hitScale (w.current J ∘ J.anchors.point) a)
    (regular : L'.asThickness.Regular) (records : HEq L'.records L.records) (exogenous : HEq L'.exogenous L.exogenous)
    (anchor : HEq L'.anchor (L.anchor ∘ (M.a ∘ M.t)))
    (square : HEq L'.square (L.square ∘ (M.a ∘ M.t)))
    (domain : HEq L'.domain (L.domain ∘ (M.a ∘ M.t)))
    (output : HEq L'.output (L.output ∘ (M.a ∘ M.t)))
    (R : LiftRequest M.center.ambient M.ambient L') {d l : ℕ} {c : Space l}
    {p : Promotion l M.ambient.m M.ambient.k} {ξ : Fin 1}
    (closedR : R.retention.Closed R.clock) (quietR : R.retention.NoQuietStores) (mode : R.mode = .promotion d c p ξ)
    (reference : ∀ᶠ a in atTop, M.referenceFloor.value a = R.base (R.referenceIndex a))
    (physical : ∀ᶠ a in atTop, R.physicalWidth (R.referenceIndex a) = lateralSign p.sign * M.referenceFloor.value a)
    (form : R.width.logRemainder M.ambient)
    (compare : ∀ᶠ a in atTop, let ρ := C.hitScale (w.current J ∘ J.anchors.point) (M.a (M.t a))
      0 < ρ ∧ M.referenceFloor.value a^K ≤ ρ ∧ ρ^N ≤ M.referenceFloor.value a)
    (restricted : ∀ x ∈ M.lower.field.core.realDomain,
      w'.current M.lower x = R.width.current M.ambient (M.ambient.inputAt M.lower R.augmented.2.2.2.1 x))
    {σ : ℕ → ℝ} {c₀ : ℝ} {p₁ : ℕ} (hc₀ : 0 < c₀) (room : R.retention.StartRoomWith σ c₀ p₁)
    (nonneg : ∀ a, 0 ≤ σ a) (floor : ∀ t, σ (R.referenceIndex t) = M.referenceFloor.value t)
    (beyond : promotionThreshold ((profile.powers profile.shape.length).weakenWidth (2*K)) 2 + (2*p₁+1) + 1 <
      2*precision)
    (target : 2*p₁+1 ≤ precision) {hits : ℕ → ℕ}
    (selection : ∃ v : ℕ → ℕ, StrictMono v ∧ M.center.selection = hits ∘ v) :
    ClosedUnboundedMember Q.X Q.i Q.r Q.Z Q.j Q.multiple Q.clock Q.w hits :=
  closed_member_of_grouped_request_center M L L' p₀ (profile.powers profile.shape.length) K N precision hp w w'
    width (measure.centerStart positive) regular records exogenous anchor square domain output R closedR quietR mode
    reference physical form compare restricted hc₀ room nonneg floor beyond target selection

set_option backward.isDefEq.respectTransparency false in
/-- The measured precision selected after the fixed powers and the power of
the start room pays calibration on the actual replayed layout to a power beyond
the room, the conditioned lift, and the nearness of the ambient hit to the
reference anchor. -/
theorem closed_member_of_grouped_request
    (p₀ : Retention I J) {s : ℕ → ℕ} (start : p₀.Starts s)
    (aligned : B.ReferenceAligned) {plan : List (PendingStep I.m I.k)}
    {refs : Fin r ↪ Fin (I.n+I.k)} (profile : PrefixData J) (K N precision : ℕ)
    (hp : selectedPrecision (profile.powers profile.shape.length) K ≤ precision)
    (w : StageWidth J) (w' : StageWidth M.lower) (width : HEq w' w)
    (measure : MeasuredMember Q.j B plan refs p₀ s w (2*Q.multiple) 3 (2*N*precision) profile C L)
    (positive : ∀ᶠ a in atTop, 0 ≤ C.hitScale (w.current J ∘ J.anchors.point) a)
    (regular : L'.asThickness.Regular) (records : HEq L'.records L.records) (exogenous : HEq L'.exogenous L.exogenous)
    (anchor : HEq L'.anchor (L.anchor ∘ (M.a ∘ M.t)))
    (square : HEq L'.square (L.square ∘ (M.a ∘ M.t)))
    (domain : HEq L'.domain (L.domain ∘ (M.a ∘ M.t)))
    (output : HEq L'.output (L.output ∘ (M.a ∘ M.t)))
    (R : LiftRequest M.center.ambient M.ambient L') {d l : ℕ} {c : Space l}
    {p : Promotion l M.ambient.m M.ambient.k} {ξ : Fin 1}
    (closedR : R.retention.Closed R.clock) (quietR : R.retention.NoQuietStores) (mode : R.mode = .promotion d c p ξ)
    (reference : ∀ᶠ a in atTop, M.referenceFloor.value a = R.base (R.referenceIndex a))
    (physical : ∀ᶠ a in atTop, R.physicalWidth (R.referenceIndex a) = lateralSign p.sign * M.referenceFloor.value a)
    (form : R.width.logRemainder M.ambient)
    (compare : ∀ᶠ a in atTop, let ρ := C.hitScale (w.current J ∘ J.anchors.point) (M.a (M.t a))
      0 < ρ ∧ M.referenceFloor.value a^K ≤ ρ ∧ ρ^N ≤ M.referenceFloor.value a)
    (restricted : ∀ x ∈ M.lower.field.core.realDomain,
      w'.current M.lower x = R.width.current M.ambient (M.ambient.inputAt M.lower R.augmented.2.2.2.1 x))
    {σ : ℕ → ℝ} {c₀ : ℝ} {p₁ : ℕ} (hc₀ : 0 < c₀) (room : R.retention.StartRoomWith σ c₀ p₁)
    (nonneg : ∀ a, 0 ≤ σ a) (floor : ∀ t, σ (R.referenceIndex t) = M.referenceFloor.value t)
    (beyond : promotionThreshold ((profile.powers profile.shape.length).weakenWidth (2*K)) 2 + (2*p₁+1) + 1 <
      2*precision)
    (target : 2*p₁+1 ≤ precision) {hits : ℕ → ℕ}
    (selection : ∃ v : ℕ → ℕ, StrictMono v ∧ M.center.selection = hits ∘ v) :
    ClosedUnboundedMember Q.X Q.i Q.r Q.Z Q.j Q.multiple Q.clock Q.w hits :=
  closed_member_of_grouped_request_near M L L' p₀ profile K N precision hp w w' width (measure.near start aligned)
    positive regular records exogenous anchor square domain output R closedR quietR mode reference physical form
    compare restricted hc₀ room nonneg floor beyond target selection

#print axioms closed_member_of_grouped_request_center
#print axioms closed_member_of_grouped_request_near
#print axioms closed_member_of_grouped_request

end

end PromotionCall

section

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A closed calibrated member selected along given hits is a closed
calibrated member. -/
theorem ClosedUnboundedMember.toVisible {X Z : Endpoint source} {i : Fin (X.d+1)} {r : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {clock : ℕ → ℕ} {w : ℕ → ℝ} {hits : ℕ → ℕ}
    (h : ClosedUnboundedMember X i r Z j l clock w hits) : ClosedVisibleMember X i r Z j l clock w := by
  obtain ⟨H, axis, _, rest⟩ := h
  exact ⟨H, axis, rest⟩

end

#print axioms ClosedUnboundedMember.toVisible

end Hilbert16.CleanRoom.InductionCases
