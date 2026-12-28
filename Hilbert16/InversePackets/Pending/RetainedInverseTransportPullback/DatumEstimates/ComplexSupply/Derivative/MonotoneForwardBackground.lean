import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.BackgroundFitTransport
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneAvailability
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardSourceRebase
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
/-! # Background fits on certified monotone derivative families

Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158,280–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.IndependentDerivatives Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- The room of a certified monotone derivative family fits its background labels.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158. -/
theorem certified_background (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) :
    CertifiedBackground (D.uniform_forward_anchors.TransportCertificate
      (V' := derivativeMonotoneAvailability D K reads hcover) DerivativeMonotoneHistory.baseHistory
      D.uniform_forward_anchors.rateConstant (derivativeMonotoneGrowthBound D K)) := by
  intro R T cert
  obtain ⟨⟨R₀, T₀, image, hc⟩, _⟩ := cert
  let h := T.history 0
  have base : (D.availability.state h.baseHistory).request = R₀ := by
    rw [image.1 0, T₀.request 0]
  have same : (derivativeMonotoneRaised D K h.request).overlay R₀ = R := by
    have request := T.request 0
    change (derivativeMonotoneRaised D K h.request).overlay (D.availability.state h.baseHistory).request = R at request
    rw [base] at request
    exact request
  have prepared : (K.evaluationMap.prepare (derivativeMonotoneRaised D K h.request)).Refines R₀ := by
    have paid := h.prep_refines
    rw [base] at paid
    exact paid
  have paid := (K.evaluationMap.refines (derivativeMonotoneRaised D K h.request)).trans prepared
  rw [← same]
  exact backgroundRoomFits_of_source (Y := R₀) K.restriction.backgroundAtlas Set.Subset.rfl
    (D.uniform_forward_anchors.certified_background R₀ T₀ hc) paid.2.2.2.2.2.2.1 paid.2.2.2.1

/-- On a certified monotone derivative room the ordinary fit of a later request
pays its background fit.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158,280–313. -/
theorem certified_background_later (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (R : PacketRequest m n k b)
    (T : SelectedHistoryFamily (derivativeMonotoneAvailability D K reads hcover)
      D.uniform_forward_anchors.rateConstant R)
    (cert : D.uniform_forward_anchors.TransportCertificate
      (V' := derivativeMonotoneAvailability D K reads hcover) DerivativeMonotoneHistory.baseHistory
      D.uniform_forward_anchors.rateConstant (derivativeMonotoneGrowthBound D K) R T)
    (Q : PacketRequest m n k b) (later : LaterRequestExtension R Q) (held : HeldDemandsKept R Q)
    (fit : OrdinaryRoomFits K.core (R.withRoom Q.ordinary) Q) :
    BackgroundRoomFits K.core (R.withRoom Q.ordinary) Q := by
  obtain ⟨⟨R₀, T₀, image, hc⟩, _⟩ := cert
  obtain ⟨extension, fitted, _, _, _⟩ := rebase_source_setup D K reads hcover T T₀ image later fit
  have paid := D.uniform_forward_anchors.certified_background_later R₀ T₀ hc _ extension
    (rebase_source_held D K reads hcover T T₀ image later held) fitted
  let q : PacketRequest m n k b := { Q with ordinary := (T.history 0).request.ordinary }
  have lists : q.Refines (K.evaluationMap.prepare (derivativeMonotoneSrc K q)) :=
    (derivativeMonotoneControlPlan K q).refines.trans (K.evaluationMap.refines _)
  exact backgroundRoomFits_of_prepared K.restriction.backgroundAtlas
    (closure_mono extension.1.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (D.uniform_forward_anchors.certified_background R₀ T₀ hc) paid
    (fun t ht => List.mem_append_right _ (lists.2.2.2.2.2.2.1 t ht))
    (fun u hu => List.mem_append_right _ (lists.2.2.2.1 u hu))

#print axioms certified_background
#print axioms certified_background_later

end Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward
