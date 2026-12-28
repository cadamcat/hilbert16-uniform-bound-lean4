import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticProbeAdmission
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticProbeRequest
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.SelectedBoundedPreparedReplies
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Selected analytic cleanup probes with admission bounds -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The responses of one selected cleanup class at its prescribed
ceiling. The class also bounds the orders and admission distances
of the actual prepared requests.
Source: `03-separation.tex:91–147` and `04-calculus.tex:42–77,494–537`. -/
abbrev ReservedCleanupReplyClass {C : PacketCore Tag F n b} (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (nominal representative : PacketRequest m n k b) (orderBound : ℕ)
    (ceiling : Fin m → ℝ) (lead reserveBound : ℝ) : Prop :=
  ∀ request : PacketRequest m n k b, nominal.withBandGapTransitions.SameBeforeCeiling request →
    (∀ j ∈ request.retainedJoins, request.maximumJoinEpsilon j ≤ ceiling j) →
    ∃ prepared : PacketRequest m n k b,
      let W := (D.plan prepared).working
      request.Refines W ∧ representative.SameBeforeCeiling W ∧
      W.jetOrder ≤ orderBound ∧ W.taylorOrder ≤ orderBound ∧
      (∀ j ∈ request.retainedJoins, W.maximumJoinEpsilon j = request.maximumJoinEpsilon j) ∧
      D.familyReserve prepared ≤ reserveBound ∧
      RepliesAfterUsing .bounded D continuation mark prepared request (sourceCleanupCut C request) lead

/-- The selected class serves at any bound of the representative's two
orders. The working requests retain those orders throughout the class.
Source: `03-separation.tex:91–112,191–205`; `04-calculus.tex:34–77`. -/
theorem ReservedCleanupReplyClass.withWorkingOrderBound
    {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} {R representative : PacketRequest m n k b}
    {oldBound workingOrder : ℕ} {ceiling : Fin m → ℝ} {lead reserve : ℝ}
    (reply : ReservedCleanupReplyClass D S mark R representative oldBound ceiling lead reserve)
    (jets : representative.jetOrder ≤ workingOrder) (taylor : representative.taylorOrder ≤ workingOrder) :
    ReservedCleanupReplyClass D S mark R representative workingOrder ceiling lead reserve := by
  intro request same below
  obtain ⟨prepared, refines, workingClass, _, _, angles, reserves, answers⟩ := reply request same below
  exact ⟨prepared, refines, workingClass, workingClass.jetOrder ▸ jets, workingClass.taylorOrder ▸ taylor,
    angles, reserves, answers⟩

/-- Turn the selected cleanup class into an analytic probe at the same
ceiling. In particular any lower bound of that ceiling serves on the
same class and admission reserve.
Source: `03-separation.tex:91–147` and `04-calculus.tex:42–77,494–537,795–855`. -/
theorem cleanupProbeWithReserve_of_reservedClass {C : PacketCore Tag F n b} {D : PacketData C}
    {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    {R representative : PacketRequest m n k b} {orderBound : ℕ}
    {ceiling : Fin m → ℝ} {lead reserveBound : ℝ}
    (positive : ∀ j, 0 < ceiling j)
    (respond : ReservedCleanupReplyClass D continuation mark R representative orderBound ceiling lead reserveBound) :
    representative.jetOrder ≤ orderBound ∧ representative.taylorOrder ≤ orderBound ∧
      CleanupProbeReplyWithReserve D continuation mark R representative ceiling lead D.familyReserve reserveBound := by
  let low : PacketRequest m n k b :=
    { R.withBandGapTransitions with maximumJoinEpsilon := ceiling, maximumJoinEpsilon_positive := positive }
  have lowClass : R.withBandGapTransitions.SameBeforeCeiling low :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, workingClass, jetBound, taylorBound, _, _, _⟩ :=
    respond low lowClass (fun _ _ => le_rfl)
  refine ⟨workingClass.jetOrder.symm.trans_le jetBound, workingClass.taylorOrder.symm.trans_le taylorBound, ?_⟩
  intro frame frameClass R' same below reserve nonnegative
  let probe := cleanupProbeAtFrameCeiling R' nonnegative frame.maximumJoinEpsilon frame.maximumJoinEpsilon_positive
  have sameGaps : R.withBandGapTransitions.SameBeforeCeiling R'.withBandGapTransitions :=
    ⟨same.labels, same.retainedJoins, same.domainUses, same.derivatives,
      congrArg (· ++ gapTransitionList Finset.univ) same.transitions, same.normalizations, same.jetOrder,
      same.taylorOrder, same.angularBufferPowers, same.safeIntervalLength, same.collarWindowConstant,
      same.ordinary, same.ordinaryDomainRequirements⟩
  have sameProbe : R.withBandGapTransitions.SameBeforeCeiling probe :=
    sameGaps.trans (cleanupProbeAtFrameCeiling_sameBeforeCeiling R' nonnegative _ _)
  have retainedAngle (j : Fin m) (held : j ∈ R'.retainedJoins) : probe.maximumJoinEpsilon j = 4 * R'.maximumJoinEpsilon j :=
    cleanupProbeAtFrameCeiling_retainedAngle R' nonnegative _ _ held
      ((below j held).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))
  have fits (j : Fin m) (held : j ∈ probe.retainedJoins) : probe.maximumJoinEpsilon j ≤ ceiling j := by
    rw [retainedAngle j held]
    have admitted := (below j held).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    linarith only [admitted]
  obtain ⟨prepared, working, actualClass, _, _, exactAngle, reserveFits, reply⟩ :=
    respond probe sameProbe fits
  exact ⟨prepared, working, frameClass.symm.trans actualClass, cleanupProbeAtFrameCeiling_working working,
    fun j held => (exactAngle j held).trans (retainedAngle j held), reserveFits, reply⟩

#print axioms ReservedCleanupReplyClass.withWorkingOrderBound
#print axioms cleanupProbeWithReserve_of_reservedClass

/-- A reserved reply class at each supported order, with a prescribed
lower bound on its ceiling at the retained joins of the demand.
Source: `03-separation.tex:91–147` and `04-calculus.tex:504–537`. -/
abbrev ReservedCleanupReplyClassesAbove {C : PacketCore Tag F n b} (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (items : PacketRequest m n k b) (asked : Finset (List (ComplexDerivativeSlot (n + k))))
    (floor : Fin m → ℝ) : Prop :=
  ∃ (minimum : ℕ) (lead : ℝ), 0 ≤ lead ∧
    ∀ R : PacketRequest m n k b, KeepsLabels items.withBandGapTransitions R.withBandGapTransitions →
      R.derivatives ⊆ asked → minimum ≤ R.jetOrder → minimum ≤ R.taylorOrder →
      ∃ (representative : PacketRequest m n k b) (orderBound : ℕ) (ceiling : Fin m → ℝ) (reserveBound : ℝ),
        IsOpen representative.ordinary.larger ∧ Blueprint.complexify b ∈ representative.ordinary.larger ∧
        (∀ j, 0 < ceiling j) ∧ (∀ j ∈ items.retainedJoins, floor j ≤ ceiling j) ∧
        0 ≤ reserveBound ∧
        ReservedCleanupReplyClass D continuation mark R representative orderBound ceiling lead reserveBound

theorem reservedCleanupReplyClassesAbove_zero {C : PacketCore Tag F n b} {D : PacketData C}
    {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (select : SelectedBoundedPreparedRepliesInReservedClasses D continuation mark)
    (items : PacketRequest m n k b) (germ : OrdinaryRequirementsAtGerm items)
    (asked : Finset (List (ComplexDerivativeSlot (n + k)))) :
    ReservedCleanupReplyClassesAbove D continuation mark items asked (fun _ => 0) := by
  obtain ⟨minimum, lead, lead0, atWords⟩ :=
    select items.withBandGapTransitions germ (withBandGapTransitions_gaps items) asked
  refine ⟨minimum, lead, lead0, fun R keeps words jet taylor => ?_⟩
  obtain ⟨key, orderBound, ceiling, opened, contains, positive, respond⟩ :=
    atWords R.withBandGapTransitions keeps words jet taylor
  refine ⟨key.1, orderBound, ceiling, max key.2 0, opened, contains, positive, fun j _ => (positive j).le,
    le_max_right _ _, ?_⟩
  intro request same below
  obtain ⟨_, prepared, cut, _, _, working, exactAngle, jetFit, taylorFit, ⟨actualClass, reserveFits⟩, cutEq, reply⟩ :=
    respond request same below
  exact ⟨prepared, working, actualClass, jetFit, taylorFit, exactAngle, reserveFits, cutEq ▸ reply⟩

#print axioms reservedCleanupReplyClassesAbove_zero

/-- Select one working class for the nominal probe, with a bound on the
admission distances of its actual prepared replies. The probe enlarges
the retained angles fourfold within the native and frame ceilings.
Source: `03-separation.tex:91–147` and `04-calculus.tex:42–77,494–537,795–855`. -/
theorem selectedCleanupProbeWithReserve {C : PacketCore Tag F n b} {D : PacketData C}
    {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (select : SelectedBoundedPreparedRepliesInReservedClasses D continuation mark)
    (items : PacketRequest m n k b) (germ : OrdinaryRequirementsAtGerm items)
    (asked : Finset (List (ComplexDerivativeSlot (n + k)))) :
    ∃ (J : ℕ) (lead : ℝ), 0 ≤ lead ∧
      ∀ R : PacketRequest m n k b, KeepsLabels items.withBandGapTransitions R.withBandGapTransitions →
        R.derivatives ⊆ asked → J ≤ R.jetOrder → J ≤ R.taylorOrder →
        ∃ (representative : PacketRequest m n k b) (orderBound : ℕ) (ceiling : Fin m → ℝ) (reserveBound : ℝ),
          IsOpen representative.ordinary.larger ∧ Blueprint.complexify b ∈ representative.ordinary.larger ∧
          (∀ j, 0 < ceiling j) ∧ representative.jetOrder ≤ orderBound ∧ representative.taylorOrder ≤ orderBound ∧
          0 ≤ reserveBound ∧
          CleanupProbeReplyWithReserve D continuation mark R representative ceiling lead D.familyReserve reserveBound := by
  obtain ⟨J, lead, lead0, atWords⟩ := reservedCleanupReplyClassesAbove_zero select items germ asked
  refine ⟨J, lead, lead0, fun R keeps words jet taylor => ?_⟩
  obtain ⟨representative, orderBound, ceiling, reserveBound, opened, contains, positive, _, reserve0, respond⟩ :=
    atWords R keeps words jet taylor
  obtain ⟨jetBound, taylorBound, reply⟩ := cleanupProbeWithReserve_of_reservedClass positive respond
  exact ⟨representative, orderBound, ceiling, reserveBound, opened, contains, positive, jetBound, taylorBound, reserve0,
    reply⟩

#print axioms selectedCleanupProbeWithReserve

end Hilbert16.CleanRoom.PositiveAnalytic
