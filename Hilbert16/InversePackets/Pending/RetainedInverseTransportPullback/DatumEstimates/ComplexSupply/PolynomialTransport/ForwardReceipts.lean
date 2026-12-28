import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenterPackages.Pending.PolynomialCertifiedRebaseDomains
import Hilbert16.EliminationCenterPackages.Pending.PolynomialCertifiedStartRestrictions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.ForwardGrowth
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.PacketCalculus.PolynomialNextRequest
/-! # Certified histories of a captured polynomial datum -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.PacketCalculus
  Hilbert16.EliminationCenterPackages Hilbert16.OneRateLayers.PathSupply

/-- The polynomial transfers the available starts, rebases, and growth
along the captured demands of its selected context histories.
Source: `03-separation.tex:91–112,1211–1218`, `04-calculus.tex:245–313`. -/
theorem polynomialData_forwardReceipts {Tag : Type} {m n k s : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (maps : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (maps i).prepare)
    (starts : CertifiedFamilyStartRestrictions D.uniform_forward_anchors)
    (rebases : CertifiedFamilyRebaseDomains D.uniform_forward_anchors)
    (growth : AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound) :
    let E := polyOrdinaryPacketData A maps p D reads
    CertifiedFamilyStartRestrictions E.uniform_forward_anchors ∧
      CertifiedFamilyRebaseDomains E.uniform_forward_anchors ∧
      AvailabilityLabelGrowth E.availability E.uniform_forward_anchors.growthBound := by
  refine ⟨polynomialData_certifiedFamilyStartRestrictions A maps p D reads starts growth,
    polynomialData_certifiedFamilyRebaseDomains A maps p D reads rebases, ?_⟩
  intro history L sub
  let old := D.availability.state history.baseHistory
  exact polynomialForward_labelGrowth A maps p D history.prep_refines old.family old.evaluation
    (growth history.baseHistory) L sub

#print axioms polynomialData_forwardReceipts

end Hilbert16.InversePackets.DatumEstimates
