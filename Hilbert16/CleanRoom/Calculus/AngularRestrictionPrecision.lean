import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FramePolynomial.Pending.FrameEstimatesOverlay
import Hilbert16.FramePolynomial.RequestBoundsRestriction
/-! # Keep the source and join rates at smaller finite demands -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.Blueprint.RequestBoundsRestriction Hilbert16.Blueprint.FrameEstimateRestriction

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b}
  {O R S : PacketRequest m n k b} {ι : Type}

/-- Restricting estimates with the same numerical controls keeps both precision numbers. -/
def RestrictsToWithPrecision (A : ControlledPacketTests F b R ι) (A' : ControlledPacketTests F b S ι)
    (K : PacketCore Tag F n b) : Prop :=
  ∀ (E : ∀ i, PacketEvaluation K (A.test i)) (B : DifferentiatedPacketBounds A E),
    ∃ (E' : ∀ i, PacketEvaluation K (A'.test i)) (B' : DifferentiatedPacketBounds A' E'),
      ReadsEstimates B B' ∧ B'.sourcePrecision = B.sourcePrecision ∧ B'.joinPrecision = B.joinPrecision

/-- A smaller request with the same numerical controls reads the original estimates on two weakenings of a family. -/
theorem readsEstimates_inner (A : ControlledPacketTests F b O ι) (outer : R.Refines O) (last : R.taylorOrder = O.taylorOrder)
    (whole : S.Refines O) (small : S.Refines R) (collar : S.collarWindowConstant = R.collarWindowConstant)
    (safe : S.safeIntervalLength = R.safeIntervalLength) (backstep : S.backstep = R.backstep)
    (taylor : S.taylorOrder = O.taylorOrder) 
    (E : ∀ i, PacketEvaluation K ((A.weaken outer last).test i))
    (B : DifferentiatedPacketBounds (A.weaken outer last) E) :
    ReadsEstimates B (restrictBounds A whole small collar safe backstep taylor B) := by
  refine {
    lift := fun _ => rfl
    cutoffDomain := fun _ _ => rfl
    cutoff := fun _ _ _ _ => rfl
    backgrounds := fun _ => ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    threshold := rfl
    transition := fun _ _ _ => rfl
    background := fun _ _ _ _ _ _ _ => rfl
    growth := fun _ _ h => packetLabelGrowth_refines A whole small backstep taylor h
    column := fun _ _ h => safeColumn_refines small collar backstep h
    columnGrowth := fun i c z h => ?_
    losses := fun own ε positive => ?_
    source := fun src => ⟨restrictIndex A whole small collar safe backstep taylor B src, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ here => restrictIndex_active A whole small collar safe backstep taylor B src here⟩
    factors := fun ε c i sign j z cost h =>
      lossFactorsAt_refines A whole small collar safe backstep taylor B ε c i sign j z cost h
    join_factors := fun ε c w i sign j z h =>
      joinLossFactorsAt_refines A whole small collar safe backstep taylor B ε c w i sign j z h }
  · have room (sign : Bool) (j : Fin m) := congrFun (congrArg BandRoom.belowSide
      (((A.test i).weaken outer).weaken_room_of_backstep small backstep sign j)) z
    exact {
      raw := fun sign j α word hw here demand inside => h.raw sign j α word (refines_derivatives small hw)
        (((A.test i).weaken outer).weaken_room_of_backstep small backstep sign j ▸ here)
        (mainDemandAt_refines small (((A.test i).weaken outer).ownerRegion_weaken_subset small) demand) inside
      background := fun sign j α l asked word hw here demand inside => h.background sign j α l
        (requestedBackgroundLabel_refines small asked) word (refines_derivatives small hw)
        (((A.test i).weaken outer).weaken_room_of_backstep small backstep sign j ▸ here)
        (backgroundDemandAt_refines small (((A.test i).weaken outer).ownerRegion_weaken_subset small) demand)
        inside }
  · obtain ⟨c, H, nonnegative, rates, loss⟩ := own ε positive
    exact ⟨c, H, nonnegative, rates,
      restrictBounds_sourceLossBounds A whole small collar safe backstep taylor B loss⟩

/-- A smaller request with the same numerical controls preserves the rates on two weakenings of a family. -/
theorem restrictsTo_inner_with_precision (A : ControlledPacketTests F b O ι) (outer : R.Refines O) (last : R.taylorOrder = O.taylorOrder)
    (whole : S.Refines O) (small : S.Refines R) (collar : S.collarWindowConstant = R.collarWindowConstant)
    (safe : S.safeIntervalLength = R.safeIntervalLength) (backstep : S.backstep = R.backstep)
    (taylor : S.taylorOrder = O.taylorOrder) : RestrictsToWithPrecision (A.weaken outer last) (A.weaken whole taylor) K := by
  intro E B
  exact ⟨fun i => (E i).weaken small, restrictBounds A whole small collar safe backstep taylor B,
    readsEstimates_inner A outer last whole small collar safe backstep taylor E B, rfl, rfl⟩

/-- A smaller request with the same numerical controls preserves the rates on the weakened family. -/
theorem restrictsTo_weaken_with_precision (A : ControlledPacketTests F b R ι) (small : S.Refines R)
    (collar : S.collarWindowConstant = R.collarWindowConstant)
    (safe : S.safeIntervalLength = R.safeIntervalLength) (backstep : S.backstep = R.backstep)
    (taylor : S.taylorOrder = R.taylorOrder) : RestrictsToWithPrecision A (A.weaken small taylor) K := by
  have weakened := restrictsTo_inner_with_precision (K := K) A R.refines_refl rfl small small collar safe backstep taylor
  rwa [family_self] at weakened

/-- The estimates of a scalar at fewer finite demands keep both precision numbers. -/
theorem restrictsTo_items_with_precision (A : ControlledPacketTests F b O ι) (small : (O.withItems S).Refines (O.withItems R)) :
    RestrictsToWithPrecision (A.withItems R) (A.withItems S) K := by
  have h := restrictsTo_weaken_with_precision (K := K) (A.withItems R) small rfl rfl rfl rfl
  rwa [withItems_weaken A small] at h

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k u r t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {ι : Type}

variable {W : ListRequest m n k u b} {A : ControlledPacketTests F b W.controls ι} {Z : Fin u → FrameAtom C}
  {B : OwnEstimates W A Z} {cut : RateThreshold m} {y : FrameAtom C} {S S' : PacketRequest m n k b}

namespace ListMember

variable {g : PacketRequest m n k b → ℝ}

/-- Assemble the scalar member using the given restriction of its estimates. -/
def restrict_read (M : ListMember B cut y S g) (small : (W.controls.withItems S').Refines (W.controls.withItems S))
    {E : ∀ i, PacketEvaluation y.core ((A.withItems S').test i)}
    {D : DifferentiatedPacketBounds (A.withItems S') E} (reads : ReadsEstimates M.bounds D) :
    ListMember B cut y S' g := by
  refine {
    evaluation := E
    bounds := D
    growth := fun Q hQ => reads.growth Q _ (M.growth Q (hQ.trans small))
    ready := fun i v h => reads.threshold.symm ▸ M.ready i v h
    own_losses := reads.losses M.own_losses
    source_origin := fun src => ?_
    factor_transport := ?_
    source_room := fun src j hj => ?_
    column := fun i v h => reads.column i v (M.column i v h) }
  · obtain ⟨mid, member, sign, band, join, cost, _, active⟩ := reads.source src
    obtain ⟨e, old, member', sign', band', join', active'⟩ := M.source_origin mid
    exact ⟨e, old, member'.trans member, sign'.trans sign, band'.trans band, join.trans join', fun z hz h =>
      ⟨(active' z (active z hz) (member ▸ h)).1, fun none => (congrFun cost z).trans
        ((active' z (active z hz) (member ▸ h)).2 (join.symm.trans none))⟩⟩
  · obtain ⟨κ, offset, large, nonnegative, cutoffs, joins⟩ := M.factor_transport
    exact ⟨κ, offset, large, nonnegative,
      fun η c η' c' hη hc hη' hc' i sign j z cost hcost hz ready scales h =>
        reads.factors _ _ _ _ _ _ _ (cutoffs η c η' c' hη hc hη' hc' i sign j z cost hcost hz ready scales h),
      fun η c hη hc w i sign j z ready h => reads.join_factors _ _ _ _ _ _ _ (joins η c hη hc w i sign j z ready h)⟩
  · obtain ⟨old, member, _, _, join, _, reserve, _⟩ := reads.source src
    have h := M.source_room old j (join ▸ hj)
    rwa [← reserve, member] at h

/-- The estimates of a member at fewer demands preserve the precision of its sources and joins. -/
theorem restrict_with_precision (M : ListMember B cut y S g) (small : (W.controls.withItems S').Refines (W.controls.withItems S)) :
    ∃ M' : ListMember B cut y S' g, ReadsEstimates M.bounds M'.bounds ∧
      M'.bounds.sourcePrecision = M.bounds.sourcePrecision ∧ M'.bounds.joinPrecision = M.bounds.joinPrecision := by
  obtain ⟨E, D, reads, sourceRate, joinRate⟩ := restrictsTo_items_with_precision A small M.evaluation M.bounds
  exact ⟨restrict_read M small reads, reads, sourceRate, joinRate⟩

#print axioms restrict_with_precision

end ListMember

end Hilbert16.CleanRoom.JointGrowth
