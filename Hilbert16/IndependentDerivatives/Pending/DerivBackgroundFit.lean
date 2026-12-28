import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.BackgroundFitTransport
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.IndependentDerivatives.DerivHistories
import Hilbert16.IndependentDerivatives.Pending.DerivForwardFamilies
/-! # Background fits on certified derivative families

The source state pays the background items which it already lists, and the
ordinary fit of the prepared later request pays the other ones.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158,280–313.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- A certified derivative request is the overlay of a history's demand on the
request of its certified source family. -/
theorem derivCertified_request (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare) {R : PacketRequest m n k b}
    {T : SelectedHistoryFamily (derivAvailability_def D K reads) D.uniform_forward_anchors.rateConstant R}
    (cert : D.uniform_forward_anchors.TransportCertificate (V' := derivAvailability_def D K reads)
      DerivHistory.baseHistory D.uniform_forward_anchors.rateConstant (derivGrowthBound D K) R T) :
    ∃ (R₀ : PacketRequest m n k b)
      (T₀ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₀),
      D.uniform_forward_anchors.certified R₀ T₀ ∧ T₀.ImageAlong DerivHistory.baseHistory T ∧
      R = (derivRaised D K (T.history 0).request).overlay R₀ ∧
      (K.evaluationMap.prepare (derivRaised D K (T.history 0).request)).Refines R₀ ∧
      R₀.retainedJoins = (T.history 0).request.retainedJoins := by
  obtain ⟨⟨R₀, T₀, image, hc⟩, _⟩ := cert
  let h := T.history 0
  have base : (D.availability.state h.baseHistory).request = R₀ := by
    rw [image.1 0, T₀.request 0]
  refine ⟨R₀, T₀, hc, image, ?_, ?_, ?_⟩
  · have request := T.request 0
    change (derivRaised D K h.request).overlay (D.availability.state h.baseHistory).request = R at request
    rw [base] at request
    exact request.symm
  · have prepared := h.prep_refines
    rw [base] at prepared
    exact prepared
  · have joins := h.joins_eq
    rw [base] at joins
    exact joins

/-- The room of a certified derivative family fits its background labels.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158. -/
theorem derivCertified_background (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare) :
    CertifiedBackground (D.uniform_forward_anchors.TransportCertificate (V' := derivAvailability_def D K reads)
      DerivHistory.baseHistory D.uniform_forward_anchors.rateConstant (derivGrowthBound D K)) := by
  intro R T cert
  obtain ⟨R₀, T₀, hc, _, same, prepared, _⟩ := derivCertified_request D K reads cert
  have paid := (K.evaluationMap.refines (derivRaised D K (T.history 0).request)).trans prepared
  rw [same]
  exact backgroundRoomFits_of_source (Y := R₀) K.restriction.backgroundAtlas Set.Subset.rfl
    (D.uniform_forward_anchors.certified_background R₀ T₀ hc) paid.2.2.2.2.2.2.1 paid.2.2.2.1

/-- On a certified derivative room the ordinary fit of a later request pays its
background fit.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158,280–313. -/
theorem derivCertified_background_later (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare) (R : PacketRequest m n k b)
    (T : SelectedHistoryFamily (derivAvailability_def D K reads) D.uniform_forward_anchors.rateConstant R)
    (cert : D.uniform_forward_anchors.TransportCertificate (V' := derivAvailability_def D K reads)
      DerivHistory.baseHistory D.uniform_forward_anchors.rateConstant (derivGrowthBound D K) R T)
    (Q : PacketRequest m n k b) (later : LaterRequestExtension R Q) (held : HeldDemandsKept R Q)
    (fit : OrdinaryRoomFits K.core (R.withRoom Q.ordinary) Q) :
    BackgroundRoomFits K.core (R.withRoom Q.ordinary) Q := by
  obtain ⟨R₀, T₀, hc, image, same, prepared, joins⟩ := derivCertified_request D K reads cert
  obtain ⟨extension, inside, _, fitted⟩ := derivLater_prepared D K same prepared joins later fit
  have paid := D.uniform_forward_anchors.certified_background_later R₀ T₀ hc _ extension
    (derivLater_held D K reads T T₀ image held) fitted
  let q : PacketRequest m n k b := { Q with ordinary := (T.history 0).request.ordinary }
  have lists : q.Refines (K.evaluationMap.prepare (derivSrc K q)) :=
    (derivControlPlan K q).refines.trans (K.evaluationMap.refines _)
  exact backgroundRoomFits_of_prepared K.restriction.backgroundAtlas (closure_mono inside.2)
    (D.uniform_forward_anchors.certified_background R₀ T₀ hc) paid
    (fun t ht => List.mem_append_right _ (lists.2.2.2.2.2.2.1 t ht))
    (fun u hu => List.mem_append_right _ (lists.2.2.2.1 u hu))

#print axioms derivCertified_background
#print axioms derivCertified_background_later

end Hilbert16.IndependentDerivatives
