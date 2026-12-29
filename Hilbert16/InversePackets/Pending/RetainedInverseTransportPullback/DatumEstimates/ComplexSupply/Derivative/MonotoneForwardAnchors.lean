import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardRebase
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardBackground
/-! # Uniform forward anchors on monotone derivative plans

All four family clauses use the bounded histories of the monotone plans.
Source: 03-separation.tex:78–112,1211–1287,1335–1374; 04-calculus.tex:46–77,245–313.
-/

noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- The original uniform producer supplies all derivative anchor families,
with the same rate constant and the transported request-level growth bound. -/
def derivativeMonotoneUniformForwardAnchors (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) :
    UniformForwardAnchorProduction K.core (derivativeMonotonePlan D K) (derivativeMonotoneAvailability D K reads hcover) where
  targets R := (derivRegimeWitness D K).targets_nonempty _
  growthBound := derivativeMonotoneGrowthBound D K
  growthBound_sameShape := PacketRequest.transport_sameShape
    K.evaluationMap.growthControlInvariant D.uniform_forward_anchors.growthBound_sameShape
  rateConstant := D.uniform_forward_anchors.rateConstant
  rateConstant_positive := D.uniform_forward_anchors.rateConstant_positive
  certified := D.uniform_forward_anchors.TransportCertificate (V' := derivativeMonotoneAvailability D K reads hcover)
    DerivativeMonotoneHistory.baseHistory D.uniform_forward_anchors.rateConstant (derivativeMonotoneGrowthBound D K)
  certified_background := DerivativeMonotoneForward.certified_background D K reads hcover
  certified_background_later := DerivativeMonotoneForward.certified_background_later D K reads hcover
  certified_growth := fun _ _ h => h.2
  forward_families := {
    successors := CertifiedRebaseClause.toCertifiedSuccessorGrowthClause
      _ _ _ _ (DerivativeMonotoneForward.deriv_rebase D K reads hcover)
    probes := DerivativeMonotoneForward.deriv_probes D K reads hcover
    aimed := DerivativeMonotoneForward.deriv_aimed D K reads hcover
    rebase := DerivativeMonotoneForward.deriv_rebase D K reads hcover }
  produce R T := by
    obtain ⟨I, -, -, h⟩ := derivativeMonotoneSubspaceProduce D K reads hcover 0 Fin.elim0 R T (fun _ e => e.elim0)
    exact ⟨I, h⟩
  subspace_produce pd Mc R T hT := derivativeMonotoneSubspaceProduce D K reads hcover pd Mc R T hT
  next_growth h R' hr words L hL := by
    let M := K.evaluationMap
    let V := D.availability
    let Q := (V.state h.baseHistory).request
    have hr_base := derivativeMonotoneNextRequest_laterExtension h R' hr
    have nativeWords := derivativeMonotoneNextPreparedDemands reads h R' words
    have hprep : (M.prepare L).GrowthExtension
        (derivativeMonotoneNextRequest D K Q R') :=
      (M.prepare_growthExtension L _ (hL.trans (derivativeMonotoneRaised_growthExtension D K R'))).trans
        (derivativeMonotoneRaisedPrep_growthExtension_next D K Q R')
    exact M.growthOfBase Unit _ _ (derivativeMonotoneHistoryNext reads h R' hr words).prep_refines
      (V.state (V.next h.baseHistory _ hr_base nativeWords)).family
      (V.state (V.next h.baseHistory _ hr_base nativeWords)).evaluation L _
      (hL.trans (derivativeMonotoneRaised_growthExtension D K R'))
      (D.uniform_forward_anchors.next_growth h.baseHistory _ hr_base nativeWords _ hprep)


end Hilbert16.InversePackets.DatumEstimates
