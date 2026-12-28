import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.FactorDatum
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.Operations
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.LocalElimination.TestLaws
/-! # Growth on every state of the calculated derivative -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates
open Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))

/-- The state carries growth for every finite subrequest.
The growth constant is read on that subrequest, while the
additional derivative factors were paid in the underlying history.
Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:288–310,356–402`. -/
theorem derivativeDatum_growth :
    AvailabilityLabelGrowth (derivativeDatum C law i).availability
      (derivativeDatum C law i).uniform_forward_anchors.growthBound := by
  let D := factorDatum C law i
  let K := derivativeConstruction C law i
  intro history L sub
  change DerivativeMonotoneHistory D K at history
  change L.Refines history.workingRequest at sub
  have extension := PacketRequest.GrowthExtension.refl (K.evaluationMap.prepare
    (derivativeMonotoneRaised D K history.request))
  exact derivHistory_state_growth D K history extension
    (fun W h => factorDatum_growth C law i history.baseHistory W
      (h.refines.trans history.prep_refines)) (L := L)
    sub.1 sub.2.2.2.1 sub.2.2.2.2.2.2.1 sub.2.2.1

#print axioms derivativeDatum_growth

end Hilbert16.CleanRoom.Calculation
