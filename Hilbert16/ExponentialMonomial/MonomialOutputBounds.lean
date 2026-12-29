import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies
import Hilbert16.Blueprint.Pending.GrowthTransportShape
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorDemandShape
import Hilbert16.ExponentialMonomial.Pending.MonomialFactorNextGrowth
import Hilbert16.ExponentialMonomial.Pending.MonomialFactorSubspaceProduce
/-!
# Output bounds of the displayed monomial
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Uniform forward anchor production for the displayed monomial packet,
transported from `D.uniform_forward_anchors` at the raised base request.
Source: 04-calculus.tex:288–354,704–794. -/
def monomialUniformForwardAnchors (C : PacketCore Tag F n b)
    (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    UniformForwardAnchorProduction (displayedCore F C γ scaleCoeff scaleRep)
      (displayedPlan F C γ scaleCoeff scaleRep D)
      (monomialAvailability C D γ scaleCoeff scaleRep) where
  targets R :=
    (displayedRegime F C γ scaleCoeff scaleRep D.regime).targets_nonempty
      ((displayedPlan F C γ scaleCoeff scaleRep D) R).working
  growthBound L := displayedGrowthTransport F C γ scaleCoeff L
    (D.uniform_forward_anchors.growthBound (displayedFactorDemand C γ L))
  growthBound_sameShape := PacketRequest.transport_sameShape
    (displayedFactorDemand_growthControlInvariant F C γ scaleCoeff)
    D.uniform_forward_anchors.growthBound_sameShape
  rateConstant := D.uniform_forward_anchors.rateConstant
  rateConstant_positive := D.uniform_forward_anchors.rateConstant_positive
  certified := D.uniform_forward_anchors.TransportCertificate
    (V' := monomialAvailability C D γ scaleCoeff scaleRep) DisplayedHistory.baseHistory
    D.uniform_forward_anchors.rateConstant
    (fun L => displayedGrowthTransport F C γ scaleCoeff L
      (D.uniform_forward_anchors.growthBound
        (displayedFactorDemand C γ L)))
  certified_growth := fun _ _ h => h.2
  certified_background := fun _ _ certified =>
    monomial_certifiedBackground C D γ scaleCoeff scaleRep certified
  certified_background_later := fun _ _ certified _ later held fit =>
    monomial_certifiedBackground_later C D γ scaleCoeff scaleRep certified later held fit
  forward_families := monomial_forwardFamilies C D γ scaleCoeff scaleRep
  produce R T := by
    obtain ⟨I, -, -, h⟩ := monomialSubspaceProduce_factorDemand C D γ scaleCoeff scaleRep 0 Fin.elim0 R T
      (fun _ e => e.elim0)
    exact ⟨I, h⟩
  subspace_produce p M R T hT := monomialSubspaceProduce_factorDemand C D γ scaleCoeff scaleRep p M R T hT
  next_growth := monomialHistoryNextGrowth_factorDemand C D γ scaleCoeff scaleRep

end Hilbert16.ExponentialMonomial
