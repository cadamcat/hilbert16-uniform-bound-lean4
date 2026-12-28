import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.DerivativePathSupply
import Hilbert16.CleanRoom.DerivativePaths
import Hilbert16.CleanRoom.FactorDatum
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.Operations
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
/-! # Growth in the histories of the derivative interpolant -/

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

  (held : LiftedPrefix L)

/-- For every finite demand on a continued path, read the
derivative growth estimate on the same retained history.
The change of numerical parameters keeps the growth items fixed.
Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:223–241,288–310,356–402`. -/
theorem derivativePathSupply_growth :
    AvailabilityLabelGrowth (derivativePathSupply C law i L held)
      (derivativeDatum C law i).uniform_forward_anchors.growthBound := by
  let D := factorDatum C law i
  let K := derivativeConstruction C law i
  intro z X sub
  change derivativePaths C law i L at z
  change X.Refines (pathWorking C law i L z) at sub
  let S := derivativeMonotoneRaised D K z.val.1
  let Y := withGrowthShape S X
  have ext : Y.GrowthExtension S :=
    withGrowthShape_growthExtension sub.1 sub.2.2.2.1 sub.2.2.2.2.2.2.1 sub.2.2.1
  let U := L.supply.state z.val.2
  have prep := pathPrepared C law i L z
  have original := held.growth z.val.2 (K.evaluationMap.prepare Y)
    ((K.evaluationMap.prepare_growthExtension _ _ ext).refines.trans prep)
  have growth := K.evaluationMap.growthOfBase Unit S _ prep U.family U.evaluation Y
    (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare Y)) ext original
  have shape := withGrowthShape_same S X
  have bound := growthTransport_sameShape K.evaluationMap.growthControlInvariant
    D.uniform_forward_anchors.growthBound_sameShape Y X shape
  rw [bound] at growth
  exact labelGrowth_of_sameShape
    ⟨shape.1.symm,shape.2.1.symm,shape.2.2.1.symm,shape.2.2.2.symm⟩ growth

#print axioms derivativePathSupply_growth

end Hilbert16.CleanRoom.Calculation
