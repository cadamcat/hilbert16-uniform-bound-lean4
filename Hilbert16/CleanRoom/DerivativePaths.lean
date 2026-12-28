import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LaterWordJoinLoose
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.DerivativeGrowth
import Hilbert16.CleanRoom.FactorDatum
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.Operations
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneHeldPreparation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.PacketCalculus.PolyAssemblyBase
/-! # The histories of the chosen derivative interpolant -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates
open Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))
  {Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b (operandPlan C law i Q).working ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}
  {atoms : List (PacketAtom C)}
  {points : ι → ℂ} {cost : ComplexPathLiftControl}
  (L : ComplexPacketLiftFamily (D := factorDatum C law i) (R := derivativeDemand C law i Q)
    A E atoms points cost)

/-- Retain exactly one original history with the request it pays.
The plan is the one used for the selected derivative, even when
the history is continued past the initial lifted request.
Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:223–241,288–310,356–402`. -/
def derivativePaths :=
  {z : PacketRequest m n k b × L.supply.History //
     (derivativeDemand C law i z.1).Refines (L.supply.state z.2).request ∧
     (L.supply.state z.2).request.retainedJoins = z.1.retainedJoins}

variable (retained : LiftedPrefix L)
  (z : derivativePaths C law i L)

theorem pathPrepared :
    ((derivativeConstruction C law i).evaluationMap.prepare
      (derivativeMonotoneRaised (factorDatum C law i) (derivativeConstruction C law i) z.val.1)).Refines
        (L.supply.state z.val.2).request := by
  rw [derivativeMonotoneRaisedPrep_eq]
  exact z.property.1

def pathWorking :=
  (derivativeMonotoneRaised (factorDatum C law i) (derivativeConstruction C law i) z.val.1).overlay
    (L.supply.state z.val.2).request

theorem pathLater (R : PacketRequest m n k b) (later : LaterRequestExtension
    (pathWorking C law i L z) R) :
    LaterRequestExtension (L.supply.state z.val.2).request
      (derivativeMonotoneNextRequest (factorDatum C law i) (derivativeConstruction C law i)
        (L.supply.state z.val.2).request R) := by
  let D := factorDatum C law i
  let K := derivativeConstruction C law i
  let old := (L.supply.state z.val.2).request
  let raised := derivativeMonotoneRaised D K z.val.1
  have enough := LaterRequestExtension.of_controlsLoose
    (PacketRequest.overlay_controls raised old) (derivativeMonotonePrepared_controlsLoose K R)
    later ((K.evaluationMap.prepare_transitions (derivativeMonotoneSrc K R) raised).keeps
      (P := pathWorking C law i L z) (P' := R) later.2.2.2.2.2.2 Finset.Subset.rfl
      (pathPrepared C law i L z).2.2.2.2.2.2.1)
  exact ⟨enough.1.trans (PacketRequest.growthExtension_raiseSideWeight _ _).refines,enough.2⟩

theorem pathNext_heldDemandsKept (R : PacketRequest m n k b)
    (kept : HeldDemandsKept (pathWorking C law i L z) R) :
    HeldDemandsKept (L.supply.state z.val.2).request
      (derivativeMonotoneNextRequest (factorDatum C law i) (derivativeConstruction C law i)
        (L.supply.state z.val.2).request R) :=
  derivativeMonotoneNextRequest_held (derivative_prepared_words C law i)
    (pathPrepared C law i L z) kept

def pathNext (R : PacketRequest m n k b) (later : LaterRequestExtension
    (pathWorking C law i L z) R) (words : HeldDemandsKept (pathWorking C law i L z) R) :
    derivativePaths C law i L := by
  let V := L.supply
  let K := derivativeConstruction C law i
  let old := (V.state z.val.2).request
  let ext := pathLater C law i L z R later
  let nativeWords := pathNext_heldDemandsKept C law i L z R words
  refine ⟨(R,V.next z.val.2 _ ext nativeWords),?_,?_⟩
  · have prep := (derivativeMonotoneRaisedPrep_growthExtension_next (factorDatum C law i) K
      old R).refines.trans (V.requested z.val.2 _ ext nativeWords)
    rw [derivativeMonotoneRaisedPrep_eq] at prep
    exact prep
  · exact (V.extension_joins z.val.2 _ ext nativeWords).trans
      ((laterWordRequestJoin_retainedJoins old _).trans
        (derivativeMonotonePrepared_controlsLoose K R).retainedJoins)

/-- The selected lift has threshold-independent growth control
on the entire continuation. Use its bound at the prepared input
of this state before differentiating.
Source: `03-separation.tex:91–112`, `04-calculus.tex:288–310,356–402`. -/
def pathState (held : LiftedPrefix L) : PacketPathState (derivativeConstruction C law i).core := by
  let D := factorDatum C law i
  let K := derivativeConstruction C law i
  let M := K.evaluationMap
  let s := L.supply.state z.val.2
  let S := derivativeMonotoneSrc K z.val.1
  let X := derivativeMonotoneRaised D K z.val.1
  let κ := D.uniform_forward_anchors.growthBound (M.prepare S)
  let h := pathPrepared C law i L z
  have growth : PacketLabelGrowth s.family s.evaluation (M.prepare X) κ := by
    rw [derivativeMonotoneRaisedPrep_eq]
    exact PacketLabelGrowth.raiseSideWeight
      (held.growth z.val.2 (M.prepare S)
        ((PacketRequest.growthExtension_raiseSideWeight _ _).refines.trans z.property.1))
  have side : M.sideNeed X κ ≤ X.minimumSideWeight := by
    change M.sideNeed (S.raiseSideWeight _) _ ≤ max S.minimumSideWeight (M.sideNeed S κ)
    rw [M.sideNeed_raiseSideWeight]
    exact le_max_right _ _
  exact {
    request := pathWorking C law i L z
    family := s.family.weaken (PacketRequest.overlay_refines_right ((M.refines X).trans h)) rfl
    evaluation := fun q => M.evaluateOverlay h (s.evaluation q)
    bounds := (M.boundsOfBase Unit X _ h s.family s.evaluation κ s.bounds growth side).choose }

#print axioms pathPrepared
#print axioms pathNext
#print axioms pathState

end Hilbert16.CleanRoom.Calculation
