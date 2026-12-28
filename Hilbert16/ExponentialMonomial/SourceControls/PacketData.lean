import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.DisplayedCoherence
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedRegime
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.MonomialOutputBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedPlannedEstimates
import Hilbert16.ExponentialMonomial.SourceControls.PlannedPrecision
import Hilbert16.ExponentialMonomial.SourceControls.ResponseControls
import Hilbert16.ExponentialMonomial.SourceControls.ResponsePrecisionControls
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Displayed packet data with the selected source controls

Source: 03-separation.tex:78–105,174–205; 04-calculus.tex:46–77,288–354,407–452.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Assemble packet data using the response selected together with its
common precision and both relative source factors. -/
def displayedSourcePacketData (C : PacketCore Tag F n b) (D : PacketData C)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    PacketData (displayedCore F C γ scaleCoeff scaleRep) := by
  let supply := displayedPlannedEstimates_with_numerical_losses C D γ scaleCoeff scaleRep
  exact {
    regime := displayedRegime F C γ scaleCoeff scaleRep D.regime
    plan := displayedPlan F C γ scaleCoeff scaleRep D
    familyRooms := displayedFamilyRooms C D γ scaleCoeff scaleRep
    carrier := D.carrier.transfer _ (fun _ hx => hx) (fun _ _ => rfl) fun _ _ => rfl
    familyReserve R := D.familyReserve (displayedBaseRequest F C γ scaleCoeff scaleRep D R)
    familyReserve_nonnegative R := D.familyReserve_nonnegative (displayedBaseRequest F C γ scaleCoeff scaleRep D R)
    familyRooms_angular := displayedFamilyRooms_angular C D γ scaleCoeff scaleRep
    coherenceOrder := 0
    coherence := displayedCoherence F C γ scaleCoeff scaleRep D
    availability := monomialAvailability C D γ scaleCoeff scaleRep
    uniform_forward_anchors := monomialUniformForwardAnchors C D γ scaleCoeff scaleRep
    ordinary_room := fun R t ht => displayedPlan_ordinary F C γ scaleCoeff scaleRep D R t ht
    independent_tests := monomialIndependentTests C D D.availability γ scaleCoeff scaleRep
    planned_response := supply.choose
    planned_transition := supply.choose_spec.1
    planned_background := supply.choose_spec.2.1
    planned_growth := supply.choose_spec.2.2.1 }

/-- The actual stored planned response retains its source certificate on
the same base response; no new choice is made after packet data is assembled. -/
theorem displayedSourcePacketData_controls (C : PacketCore Tag F n b) (D : PacketData C)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b ((displayedPlan F C γ scaleCoeff scaleRep D) R).working ι)
    (hA : A.Covers ((displayedPlan F C γ scaleCoeff scaleRep D) R).comparisons)
    (hr : displayedFamilyRooms C D γ scaleCoeff scaleRep R ι A)
    (E : ∀ i, PacketFlagEvaluation (displayedCore F C γ scaleCoeff scaleRep) (A.test i)) :
    DisplayedResponsePrecisionControls
      (displayedPlannedBaseResponse C D γ scaleCoeff scaleRep R ι A hA hr E)
      ((displayedSourcePacketData C D γ scaleCoeff scaleRep).planned_response R ι A hA hr E) :=
  (displayedPlannedEstimates_with_numerical_losses C D γ scaleCoeff scaleRep).choose_spec.2.2.2.1
    R ι A hA hr E

/-- Each installed response member is the same complete base response test,
weakened only to the displayed request. Source: 04-calculus.tex:46–77,288–354. -/
theorem displayedSourcePacketData_tests (C : PacketCore Tag F n b) (D : PacketData C)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b ((displayedPlan F C γ scaleCoeff scaleRep D) R).working ι)
    (hA : A.Covers ((displayedPlan F C γ scaleCoeff scaleRep D) R).comparisons)
    (hr : displayedFamilyRooms C D γ scaleCoeff scaleRep R ι A)
    (E : ∀ i, PacketFlagEvaluation (displayedCore F C γ scaleCoeff scaleRep) (A.test i))
    (i : ι) :
    ((displayedSourcePacketData C D γ scaleCoeff scaleRep).planned_response R ι A hA hr E).family.test i =
      (((displayedPlannedBaseResponse C D γ scaleCoeff scaleRep R ι A hA hr E).family).weaken
        (displayedPlan_refines_base F C γ scaleCoeff scaleRep D R) rfl).test i :=
  (displayedPlannedEstimates_with_numerical_losses C D γ scaleCoeff scaleRep).choose_spec.2.2.2.2.1
    R ι A hA hr E i

/-- At the installed planned response, the same base numerical source tail
transports to the displayed sources. Source: 04-calculus.tex:59–72,315–354,407–429. -/
theorem displayedSourcePacketData_sourceLosses (C : PacketCore Tag F n b) (D : PacketData C)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b ((displayedPlan F C γ scaleCoeff scaleRep D) R).working ι)
    (hA : A.Covers ((displayedPlan F C γ scaleCoeff scaleRep D) R).comparisons)
    (hr : displayedFamilyRooms C D γ scaleCoeff scaleRep R ι A)
    (E : ∀ i, PacketFlagEvaluation (displayedCore F C γ scaleCoeff scaleRep) (A.test i))
    (losses : ResponseSourceLosses (displayedPlannedBaseResponse C D γ scaleCoeff scaleRep R ι A hA hr E)) :
    ResponseSourceLosses
      ((displayedSourcePacketData C D γ scaleCoeff scaleRep).planned_response R ι A hA hr E) :=
  (displayedPlannedEstimates_with_numerical_losses C D γ scaleCoeff scaleRep).choose_spec.2.2.2.2.2.1
    R ι A hA hr E losses

/-- At the installed response, the base bounds pay the new bounds after one
numerical tail if the planned transitions have numerical estimates.
Source: 04-calculus.tex:46–77,110–122,291–354,407–429. -/
theorem displayedSourcePacketData_threshold (C : PacketCore Tag F n b) (D : PacketData C)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b ((displayedPlan F C γ scaleCoeff scaleRep D) R).working ι)
    (hA : A.Covers ((displayedPlan F C γ scaleCoeff scaleRep D) R).comparisons)
    (hr : displayedFamilyRooms C D γ scaleCoeff scaleRep R ι A)
    (E : ∀ i, PacketFlagEvaluation (displayedCore F C γ scaleCoeff scaleRep) (A.test i)) :
    let base := displayedPlannedBaseResponse C D γ scaleCoeff scaleRep R ι A hA hr E
    ResponseSourceLosses base → DisplayedPlannedNumericalTransitions C D γ scaleCoeff scaleRep R ι A hA hr E →
      PaidByNumericalTail base.family base.bounds.threshold
        ((displayedSourcePacketData C D γ scaleCoeff scaleRep).planned_response R ι A hA hr E).bounds.threshold :=
  (displayedPlannedEstimates_with_numerical_losses C D γ scaleCoeff scaleRep).choose_spec.2.2.2.2.2.2
    R ι A hA hr E

#print axioms displayedSourcePacketData_sourceLosses
#print axioms displayedSourcePacketData_threshold

end Hilbert16.ExponentialMonomial
