import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeAdmission
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.DerivativeReadiness
import Hilbert16.CleanRoom.DerivativeResponse
import Hilbert16.CleanRoom.DerivativeTransitions
import Hilbert16.CleanRoom.FactorContinuation
import Hilbert16.CleanRoom.FactorDatum
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.Operations
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneResponseInput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
/-! # Response to a controlled family for the selected derivative -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

open private sameCut_family from
  Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))

/-- The selected source sees the same input tests with all finite
operand uses requested. Its entire response is retained, in particular
its ordinary inputs, anchors and admissible sample domains.
Source: `04-calculus.tex:46–77,95–109,223–241,356–402`. -/
theorem derivative_controlled_response (R Q : PacketRequest m n k b)
    (ready : derivativeReady C law i R Q) (ι : Type)
    (A : ControlledPacketTests F b (derivativePlan C law i Q).working ι)
    (seed : ∀ q, PacketFlagEvaluation (derivativeConstruction C law i).core (A.test q))
    (covers : A.Covers (derivativePlan C law i Q).comparisons)
    (rooms : (derivativeRooms C law i).familyRoom Q ι A)
    (taylor : OrdinaryTaylorControl A (derivativePlan C law i Q).working.taylorOrder) :
    ∃ B : FlagPacketResponse A seed,
      (derivativeAdmission C law i).accepts Q ι B.family B.evaluation ∧
      (derivativeRooms C law i).familyRoom Q ι B.family ∧
      Nonempty (OrdinaryTaylorControl B.family (derivativePlan C law i Q).working.taylorOrder) ∧
      (∀ j, (B.family.test j).ordinary = (A.test j).ordinary) ∧
      (∀ j, (A.test j).workingAnchor ≤ (B.family.test j).workingAnchor) ∧
      PlannedCuts (derivativePlan C law i Q) B ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension Q →
        PacketLabelGrowth B.family B.evaluation L
          ((derivativeDatum C law i).uniform_forward_anchors.growthBound L)) ∧ B.KeepsJoins := by
  let D := factorDatum C law i
  let K := derivativeConstruction C law i
  let source := derivativeMonotoneBaseFamily D K Q A
  let flags := derivativeMonotoneBaseEvaluation D K Q A seed
  obtain ⟨O,accepted,inRoom,jets,ordinary,anchors,cuts,growth,keepsO⟩ :=
    (factorContinuation C law i).controlled_response _ _ (derivativeReady_inputs C law i ready)
      ι source flags covers rooms taylor
  obtain ⟨B,hB,family,planned,bound,keepsB⟩ :=
    derivative_response C law i Q A seed O accepted cuts growth keepsO
  refine ⟨B,hB,?_,?_,?_,?_,planned,bound,keepsB⟩
  · rw [family]
    change (factorContinuation C law i).rooms.familyRoom (derivativeDemand C law i Q) ι
      (O.family.weaken (PacketRequest.refines_refl _) rfl)
    rw [sameCut_family]
    exact inRoom
  · rw [family]
    change Nonempty (OrdinaryTaylorControl (O.family.weaken (PacketRequest.refines_refl _) rfl)
      (operandPlan C law i Q).working.taylorOrder)
    rw [sameCut_family]
    exact jets
  · rw [family]
    exact ordinary
  · rw [family]
    exact anchors

#print axioms derivative_controlled_response

end Hilbert16.CleanRoom.Calculation
