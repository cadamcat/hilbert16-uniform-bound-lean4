import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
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
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.ClosedGroupedRequest
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.DirectMemberSection
import Hilbert16.CleanRoom.Tools.LiftStartFloor
import Hilbert16.CleanRoom.Tools.MeasuredCenterStart
import Hilbert16.CleanRoom.Tools.MeasuredPrecision
import Hilbert16.CleanRoom.Tools.OutputNear
import Hilbert16.CleanRoom.Tools.PhysicalAxisSelectedExit
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionFinalConditioning
import Hilbert16.CleanRoom.Tools.PromotionGroupedRequest
import Hilbert16.CleanRoom.Tools.PromotionPhysicalPoints
import Hilbert16.CleanRoom.Tools.PromotionReferenceAlignment
import Hilbert16.CleanRoom.Tools.PromotionScalingAsThickness
import Hilbert16.CleanRoom.Tools.PromotionSectionIndex
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.SelectedRecordsNear
import Hilbert16.CleanRoom.Tools.StartRoomWith
import Hilbert16.CleanRoom.Tools.UnboundedClosedMember
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
/-! # The lift request on the section parent of a member

A member on the section of the center chart whose start is the section of a
parent, paired with the parent of the center by a strict closed comparison of
the same insertion along the clock of the member, which sends the transverse
input to the transverse input, carries the promotion lift request on that
parent along the clock of the member. With its reference floor, its signed
physical width, the comparison of its hit scale with the floor and the start
room of the comparison, the measured precision selected after the fixed powers
pays calibration on the layout of the member, and the member is a closed
calibrated member of the visible center at unbounded ratio.
Source: `05-elimination.tex:233–269,383–401,636–673,750–766,836–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem member_zero_append_heq {n l : ℕ} (dim : n = l+1) :
    HEq (0 : Space n) (Fin.append (0 : Space l) (0 : Space 1)) := by
  subst n
  apply heq_of_eq
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    rfl

private theorem member_heq_val {a a' c c' : ℕ} (ha : a' = a) (hc : c' = c)
    {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c'} (h : HEq g f) (x : Fin a) :
    (g (Fin.cast ha.symm x)).val = (f x).val := by
  subst ha hc
  obtain rfl := eq_of_heq h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The promotion lift request on the section parent of a member, along the
clock of the member. -/
theorem LiftRequest.of_member_section {X Y J E U : Endpoint source} (center : SectionOf X Y)
    {C : Segment Y J E} {r : ℕ} (L : Layout C 1 r) (sec : SectionOf U J) (g : Retention X U)
    (closed : g.Closed C.clock) (quiet : g.NoQuietStores) (dim : X.d = U.d)
    (ins : C.retention.sameInsertion g)
    (pos : (g.ordinary (Fin.cast center.1.symm (Fin.last Y.n))).val = J.n)
    (passive : C.retention.Passive)
    (p : Promotion J.n U.m U.k) (w : StageWidth U) (width : HEq w (p.width (d := U.d+1)))
    (regular : w.Regular U) (moderate : w.moderateUnit U)
    (residual : HEq (L.exogenous 0) p.residual.index)
    (sensitivity : ∃ a z, HEq a p.directSlot ∧ HEq z (Fin.castAdd U.k (Fin.last J.n)) ∧
      ResidualChain p g U w a True ∧ LogSensitivity U w a z 1) :
    ∃ R : LiftRequest X U L,
      R.mode = .promotion (U.d+1) (0 : Space J.n) p 0 ∧ R.width = w ∧ R.retention = g ∧
      R.clock = C.clock ∧ R.referenceIndex = J.indexAt E C.earlier ∧
      R.retention.Closed R.clock ∧ R.retention.NoQuietStores := by
  have base : HEq U.b (Fin.append (0 : Space J.n) (0 : Space 1)) := by
    rw [sec.zero_parent_base]
    exact member_zero_append_heq sec.1
  have countC : Y.d = J.d := center.2.2.1.symm.trans (dim.trans sec.2.2.1)
  let R : LiftRequest X U L :=
    { center := center
      augmented := sec
      retention := g
      clock := C.clock
      starts := closed.starts
      aligned := fun a => by
        rw [sec.index_id, center.index_id]
        rfl
      lower_inputs := fun i => by
        rw [ins.2.2.1.1, passive.1, ins.2.2.2]
        rfl
      transverse_input := pos
      free_inputs := fun j => member_heq_val center.2.1 sec.2.1 ins.2.1 j
      lower_slots := fun i => by
        rw [g.slot_eq_cast dim, C.retention.slot_eq_cast countC]
        rfl
      mode := .promotion (U.d+1) (0 : Space J.n) p 0
      width := w
      prescribed := ⟨rfl, sec.1.symm, base, width⟩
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
  refine ⟨R, rfl, rfl, rfl, rfl, ?_, closed, quiet⟩
  funext a
  change U.indexAt J sec.2.2.2.1 (J.indexAt E C.earlier a) = J.indexAt E C.earlier a
  rw [sec.index_id]
  rfl

#print axioms LiftRequest.of_member_section

namespace InductionCases.PromotionCall
open LiftRequest

variable {origin : RootCertificate P A} {Q : PromotionCall origin}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- A member on the section of the physical center, measured at its own start
anchors with the powers fixed before the record precision, whose lift request on
the section parent of its start has the reference floor, the signed physical
width, the comparison of its hit scale with the floor and a start room in that
floor, is a closed calibrated member of the visible center at unbounded ratio. -/
theorem direct_member_of_request {Hc : ProjectedPhysicalCenter Q.X Q.Z Q.clock Q.w}
    (axis : Hc.HasAxis Q.i Q.r Q.j Q.multiple) {I V J E Um : Endpoint origin.prepared}
    {B : Segment Hc.lower I V} {C : Segment Hc.lower J E} {r : ℕ} (L : Layout C 1 r)
    (p₀ : Retention I J) {s : ℕ → ℕ} {plan : List (PendingStep I.m I.k)}
    {refs : Fin r ↪ Fin (I.n+I.k)} (powers : Powers) (K N precision : ℕ)
    (hp : selectedPrecision powers K ≤ precision) (w : StageWidth J)
    (measure : MeasuredCenterStart (Hc.selectedSlot Q.j) B plan refs p₀ s w (2*Q.multiple) 3
      (2*N*precision) powers C L)
    (R : LiftRequest Hc.ambient Um L) {d l : ℕ} {c : Space l} {p : Promotion l Um.m Um.k} {ξ : Fin 1}
    (closedR : R.retention.Closed R.clock) (quietR : R.retention.NoQuietStores)
    (mode : R.mode = .promotion d c p ξ) (floorW : NumericalWidth)
    (reference : ∀ᶠ a in atTop, floorW.value a = R.base (R.referenceIndex a))
    (physical : ∀ᶠ a in atTop, R.physicalWidth (R.referenceIndex a) = lateralSign p.sign * floorW.value a)
    (form : R.width.logRemainder Um)
    (compare : ∀ᶠ a in atTop, 0 < C.hitScale (w.current J ∘ J.anchors.point) a ∧
      floorW.value a^K ≤ C.hitScale (w.current J ∘ J.anchors.point) a ∧
      C.hitScale (w.current J ∘ J.anchors.point) a^N ≤ floorW.value a)
    (restricted : ∀ x ∈ J.field.core.realDomain,
      w.current J x = R.width.current Um (Um.inputAt J R.augmented.2.2.2.1 x))
    {σ : ℕ → ℝ} {c₀ : ℝ} {p₁ : ℕ} (hc₀ : 0 < c₀) (room : R.retention.StartRoomWith σ c₀ p₁)
    (nonneg : ∀ a, 0 ≤ σ a) (floor : ∀ t, σ (R.referenceIndex t) = floorW.value t)
    (beyond : promotionThreshold (powers.weakenWidth (2*K)) 2 + (2*p₁+1) + 1 < 2*precision)
    (target : 2*p₁+1 ≤ precision) {hits : ℕ → ℕ}
    (selection : ∃ v : ℕ → ℕ, StrictMono v ∧ Hc.selection = hits ∘ v) :
    ClosedUnboundedMember Q.X Q.i Q.r Q.Z Q.j Q.multiple Q.clock Q.w hits := by
  obtain ⟨ok,_,_,_,_,field,hitsC,charges,boundsC,kept,error⟩ := measure
  let ρ := C.hitScale (w.current J ∘ J.anchors.point)
  have unitρ : ∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1 := by
    filter_upwards [compare, floorW.tends_zero.eventually (gt_mem_nhds one_pos)] with a ha hf
    refine ⟨ha.1.le, ?_⟩
    rcases Nat.eq_zero_or_pos N with hN | hN
    · rw [hN, pow_zero] at ha
      linarith [ha.2.2]
    · exact (pow_le_one_iff_of_nonneg ha.1.le hN.ne').mp (ha.2.2.trans hf.le)
  have lower : 2*N*selectedPrecision powers K ≤ 2*N*precision := Nat.mul_le_mul_left _ hp
  have bounds₀ := boundsC.weaken_precision unitρ lower
  have error₀ := error.weaken_precision unitρ lower
  let R' := R.asThickness
  have groupedHits := C.asThickness_hits hitsC
  have regular : L.asThickness.Regular := L.asThickness_regular ok
  have inventory' : ∀ γ ∈ Factors.inventory J.F J.instructions C.asThickness.changes,
      Factors.moderate γ (fun a => J.field.scale (C.atStart (E.anchors.point a))) ρ := by
    intro γ mem
    apply charges γ
    change γ ∈ Factors.inventory J.F J.instructions (C.changes.map Change.asThickness) at mem
    rwa [Change.asThickness_inventory] at mem
  obtain ⟨moderate,schur,threshold,cal,_⟩ := R'.calibrated_selected_conditioning Q.available.1 mode
    groupedHits regular kept floorW reference physical form powers K N (ρ := ρ) compare bounds₀ error₀
    inventory'
  have calAt := R'.calibratedAt_of_selected_records Q.available.1 mode groupedHits kept floorW reference
    physical form powers K N precision (ρ := ρ) compare boundsC error hp beyond
  have magnitude : ∀ᶠ a in atTop, |R'.physicalWidth (R'.referenceIndex a)| = floorW.value a := by
    filter_upwards [physical] with a ha
    change |R.physicalWidth (R.referenceIndex a)| = _
    rw [ha,abs_mul,abs_of_pos (floorW.positive a)]
    cases p.sign <;> norm_num [lateralSign]
  have floorσ := R'.startFloor_of_calibration Q.available.1 mode cal floorW magnitude nonneg floor
  have near := R'.near_of_selected_records Q.available.1 mode cal floorW physical (ρ := ρ)
    (compare.mono fun _ h => ⟨h.1,h.2.2⟩) target (R'.ambientHit_error_of_exogenous_kept groupedHits kept error)
  refine ⟨Hc,axis,selection,Um,J,E,r,C.asThickness,L.asThickness,R',d,l,c,p,ξ,
    powers.weakenWidth (2*K),selectedPrecision powers K,
    groupedHits,w,closedR,quietR,mode,moderate,schur,threshold,cal,restricted,?_,
    ⟨σ,c₀,p₁,hc₀,room,1,2,one_pos,floorσ,calAt,near⟩⟩
  simpa only [one_mul,Segment.OutputNear,Segment.atStart,Segment.asThickness,Segment.outputSlot] using field

#print axioms direct_member_of_request

end InductionCases.PromotionCall

end Hilbert16.CleanRoom
