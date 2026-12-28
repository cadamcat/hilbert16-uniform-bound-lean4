import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.IndependentDerivatives.DerivHistories
import Hilbert16.IndependentDerivatives.Pending.DerivAvailability
import Hilbert16.IndependentDerivatives.Pending.DerivCoherence
import Hilbert16.IndependentDerivatives.Pending.DerivIndependentTests
import Hilbert16.IndependentDerivatives.Pending.DerivPlannedEstimates
import Hilbert16.IndependentDerivatives.Pending.DerivRegime
import Hilbert16.IndependentDerivatives.RestrictedCarrier
/-!
# Packet data of the derivative core

Responses, histories and anchor families are those of the packet on the base
requests, evaluated along the derivative's loose evaluation map; the derivative's
transitions keep the source truncations, its background transitions the packet's
planned ones. Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,95–127,245–313,356–402.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- Full packet data of the derivative core. Source: 03-separation.tex:78–112;
04-calculus.tex:34–77,95–127,245–313,356–402. -/
theorem derivativeData_exists (C : PacketCore Tag F n b) (D : PacketData C)
    (S : OwningDerivativeSymbols C)
    (slot : ComplexDerivativeSlot (n + k)) (K : DerivativeConstruction C S slot)
    (words : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (cutoffs : AmbientCutoffJets K.evaluationMap K.cutoffType) :
    Nonempty (PacketData K.core) := by
  obtain ⟨W⟩ := derivRegime D K
  obtain ⟨order, ⟨coh⟩⟩ := derivCoherence D K
  obtain ⟨V, U, hU⟩ := derivAvailability D K words
  obtain ⟨response, htr, hbg, hgrowth⟩ := derivPlannedEstimates D K hcover cutoffs
  exact ⟨{
    regime := W
    plan := derivPlan D K
    coherenceOrder := order
    coherence := coh
    availability := V
    uniform_forward_anchors := U
    ordinary_room := derivPlan_ordinaryRoom D K
    independent_tests := derivIndependentTests D K
    familyRooms := derivFamilyRooms D K
    carrier := D.carrier.restrict K.restriction
    familyReserve R := D.familyReserve (derivBaseRequest D K R)
    familyReserve_nonnegative R := D.familyReserve_nonnegative (derivBaseRequest D K R)
    familyRooms_angular := derivFamilyRooms_angular D K
    planned_response := response
    planned_transition := htr
    planned_background := hbg
    planned_growth := fun R ι A h hr E L hL => by
      rw [hU]
      exact hgrowth R ι A h hr E L hL }⟩

end Hilbert16.IndependentDerivatives
