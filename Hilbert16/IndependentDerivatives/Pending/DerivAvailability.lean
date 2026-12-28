import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GrowthTransportShape
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.IndependentDerivatives.DerivHistories
import Hilbert16.IndependentDerivatives.Pending.DerivBackgroundFit
import Hilbert16.IndependentDerivatives.Pending.DerivForwardFamilies
/-!
# Uniform forward anchors of the derivative core

Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,245–313.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

def derivUniformForwardAnchors (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare) :
    UniformForwardAnchorProduction K.core (derivPlan D K) (derivAvailability_def D K reads) where
  targets R := (derivRegimeWitness D K).targets_nonempty _
  growthBound := derivGrowthBound D K
  growthBound_sameShape := PacketRequest.transport_sameShape
    K.evaluationMap.growthControlInvariant D.uniform_forward_anchors.growthBound_sameShape
  rateConstant := D.uniform_forward_anchors.rateConstant
  rateConstant_positive := D.uniform_forward_anchors.rateConstant_positive
  certified := D.uniform_forward_anchors.TransportCertificate (V' := derivAvailability_def D K reads)
    DerivHistory.baseHistory D.uniform_forward_anchors.rateConstant (derivGrowthBound D K)
  certified_background := derivCertified_background D K reads
  certified_background_later := derivCertified_background_later D K reads
  certified_growth := fun _ _ h => h.2
  forward_families := deriv_forwardFamilies D K reads
  produce R T := by
    obtain ⟨I, -, -, h⟩ := derivSubspaceProduce D K 0 Fin.elim0 R T (fun _ e => e.elim0)
    exact ⟨I, h⟩
  subspace_produce pd Mc R T hT := derivSubspaceProduce D K pd Mc R T hT
  next_growth h R' hr words L hL := by
    let M := K.evaluationMap
    let V := D.availability
    let Q := (V.state h.baseHistory).request
    have hr_base := derivNextRequest_laterExtension h R' hr
    have nativeWords := derivNextPreparedDemands reads h R' words
    have hprep : (M.prepare L).GrowthExtension
        (derivNextRequest D K Q R') :=
      (M.prepare_growthExtension L _ (hL.trans (derivRaised_growthExtension D K R'))).trans
        (derivRaisedPrep_growthExtension_next D K Q R')
    exact M.growthOfBase Unit _ _ (derivHistoryNext reads h R' hr words).prep_refines
      (V.state (V.next h.baseHistory _ hr_base nativeWords)).family
      (V.state (V.next h.baseHistory _ hr_base nativeWords)).evaluation L _
      (hL.trans (derivRaised_growthExtension D K R'))
      (D.uniform_forward_anchors.next_growth h.baseHistory _ hr_base nativeWords _ hprep)

/-- Histories and uniform forward anchors of the derivative plans: the packet's histories on
the base requests, evaluated along the derivative's evaluation map, with the derivative growth
bound. Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,245–313. -/
theorem derivAvailability (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare) :
    ∃ V : PacketAvailability K.core (derivPlan D K),
      ∃ U : UniformForwardAnchorProduction K.core (derivPlan D K) V,
        U.growthBound = derivGrowthBound D K :=
  ⟨derivAvailability_def D K reads, derivUniformForwardAnchors D K reads, rfl⟩

end Hilbert16.IndependentDerivatives
