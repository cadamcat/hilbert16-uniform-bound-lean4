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
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PhysicalAxisOnClock
import Hilbert16.CleanRoom.Tools.PhysicalPromotionCenter
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionChosenPhysicalMember
import Hilbert16.CleanRoom.Tools.PromotionFinalAssembly
import Hilbert16.CleanRoom.Tools.PromotionFinalConditioning
import Hilbert16.CleanRoom.Tools.PromotionFinalMeasuredConditioning
import Hilbert16.CleanRoom.Tools.PromotionGroupedRequest
import Hilbert16.CleanRoom.Tools.PromotionPhysicalMemberReplay
import Hilbert16.CleanRoom.Tools.PromotionReferenceAlignment
import Hilbert16.CleanRoom.Tools.PromotionScalingAsThickness
import Hilbert16.CleanRoom.Tools.PromotionSelectedInventory
import Hilbert16.CleanRoom.Tools.PromotionSelectedMemberLayout
import Hilbert16.CleanRoom.Tools.PromotionSelectedPowerComparison
import Hilbert16.CleanRoom.Tools.PromotionSelectedRecordData
import Hilbert16.CleanRoom.Tools.PromotionSelectedTerminalControl
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
/-! # Calibrated conditioning of the regrouped lower member

The power-small record error and the actual measured square are
read at the same selected physical reference. The inventory is
identical under the power-one thickness representation. Source:
`05-elimination.tex:636–673,750–766,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases.PromotionCall
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination LiftRequest

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {Q : PromotionCall origin} {I V J E : Endpoint origin.prepared}
  {B : Segment Q.Z I V} {C : Segment Q.Z J E} (M : Q.PhysicalMemberReplay C)
  (L : Layout C 1 r) (L' : Layout M.member 1 r)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- The measured precision selected after the fixed powers pays
calibration on the actual replayed layout and the required
conditioned lift. -/
theorem calibrated_member_of_grouped_request
    (p₀ : Retention I J) {s : ℕ → ℕ} (start : p₀.Starts s)
    (aligned : B.ReferenceAligned) {plan : List (PendingStep I.m I.k)}
    {refs : Fin r ↪ Fin (I.n+I.k)} (profile : PrefixData J) (K N : ℕ)
    (w : StageWidth J) (w' : StageWidth M.lower) (width : HEq w' w)
    (measure : MeasuredMember Q.j B plan refs p₀ s w (2*Q.multiple) 3
      (2*N*selectedPrecision (profile.powers profile.shape.length) K) profile C L)
    (positive : ∀ᶠ a in atTop, 0 ≤ C.hitScale (w.current J ∘ J.anchors.point) a)
    (regular : L'.asThickness.Regular) (records : HEq L'.records L.records) (exogenous : HEq L'.exogenous L.exogenous)
    (anchor : HEq L'.anchor (L.anchor ∘ (M.a ∘ M.t)))
    (square : HEq L'.square (L.square ∘ (M.a ∘ M.t)))
    (domain : HEq L'.domain (L.domain ∘ (M.a ∘ M.t)))
    (output : HEq L'.output (L.output ∘ (M.a ∘ M.t)))
    (R : LiftRequest M.center.ambient M.ambient L') {d l : ℕ} {c : Space l}
    {p : Promotion l M.ambient.m M.ambient.k} {ξ : Fin 1}
    (literal : R.retention.LiteralStart R.clock) (mode : R.mode = .promotion d c p ξ)
    (reference : ∀ᶠ a in atTop, M.referenceFloor.value a = R.base (R.referenceIndex a))
    (physical : ∀ᶠ a in atTop, R.physicalWidth (R.referenceIndex a) = lateralSign p.sign * M.referenceFloor.value a)
    (form : R.width.logRemainder M.ambient)
    (compare : ∀ᶠ a in atTop, let ρ := C.hitScale (w.current J ∘ J.anchors.point) (M.a (M.t a))
      0 < ρ ∧ M.referenceFloor.value a^K ≤ ρ ∧ ρ^N ≤ M.referenceFloor.value a)
    (restricted : ∀ x ∈ M.lower.field.core.realDomain,
      w'.current M.lower x = R.width.current M.ambient (M.ambient.inputAt M.lower R.augmented.2.2.2.1 x)) :
    Q.CalibratedVisibleMember := by
  have error := measure.record_error_at_aligned_reference start aligned
  obtain ⟨ok,keeps,consume,record,extra,field,controlled,kept,_,_,_⟩ := measure
  let sel := M.a ∘ M.t
  have hs : StrictMono sel := M.strictA.comp M.strictT
  let ρ := C.hitScale (w.current J ∘ J.anchors.point) ∘ sel
  have clock : (J.indexAt E C.earlier ∘ M.a) ∘ M.lower.indexAt M.final M.member.earlier =
      J.indexAt E C.earlier ∘ sel := by rw [M.startIndex]; rfl
  obtain ⟨widthClock,kept',error'⟩ := L.selected_reference_data L' hs M.lowerFields M.finalFields clock M.startMap
    records exogenous width kept error
  have error'' : L'.RecordError ρ (fun a j => M.lower.anchors.point (M.lower.indexAt M.final M.member.earlier a) (L'.records j))
      (2*N*selectedPrecision (profile.powers profile.shape.length) K) := by
    rw [widthClock] at error'
    exact error'
  have bounds := L.selected_member_bounds M.center.fields L' sel hs anchor square domain output controlled.2.2.2.2
  have inventory := Segment.selected_inventory_control M.lowerFields M.finalFields hs M.changes M.startMap M.named_eq
    controlled.2.1 positive
  let R' := R.asThickness
  have groupedHits := M.member.asThickness_hits M.hits
  have inventory' : ∀ γ ∈ Factors.inventory M.lower.F M.lower.instructions M.member.asThickness.changes,
      Factors.moderate γ (fun a => M.lower.field.scale (M.member.atStart (M.final.anchors.point a))) ρ := by
    intro γ mem
    apply inventory γ
    change γ ∈ Factors.inventory M.lower.F M.lower.instructions (M.member.changes.map Change.asThickness) at mem
    rwa [Change.asThickness_inventory] at mem
  have conditioned := R'.calibrated_selected_conditioning Q.available.1 mode groupedHits regular kept'
    M.referenceFloor reference physical form (profile.powers profile.shape.length) K N compare bounds error'' inventory'
  obtain ⟨moderate,schur,threshold,cal,calAt⟩ := conditioned
  have selectedField := Segment.selected_output_control M.center.fields M.lowerFields M.finalFields M.startMap M.retainedSlots width
    Q.j (PhysicalCenter.slot Q M.center) rfl ok.1.slots M.hits.slots (2*Q.multiple) field
  refine ⟨M.center,M.axis,M.ambient,M.lower,M.final,r,M.member.asThickness,L'.asThickness,R',d,l,c,p,ξ,
    (profile.powers profile.shape.length).weakenWidth (2*K),selectedPrecision (profile.powers profile.shape.length) K,
    groupedHits,w',literal,mode,moderate,schur,threshold,cal,calAt,restricted,?_⟩
  simpa only [one_mul,Segment.atStart,Segment.asThickness,Segment.outputSlot] using selectedField

#print axioms calibrated_member_of_grouped_request

end Hilbert16.CleanRoom.InductionCases.PromotionCall
