import Hilbert16.ExponentialMonomial.SourceControls.CanonicalRawSourceOrigins
import Hilbert16.ExponentialMonomial.MonomialSkeleton
import Hilbert16.ExponentialMonomial.SourceControls.Pending.RequestedRawSourceOrigins
/-! # Displayed raw-source input retaining its exact original sources -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (F) (C : PacketCore Tag F n b) (gamma : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
  {R Q : PacketRequest m n k b}
  (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
  (ι : Type) (A : ControlledPacketTests F b Q ι)
  (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
  (K : ℝ)

/-- The source input and both original term factors are selected in one datum. -/
structure DisplayedRawSourceInputWithOrigins (kappa kappa' : ℝ)
    (hL : DisplayedRawLoss F C gamma scaleCoeff scaleRep h_src A E B kappa kappa')
    extends DisplayedRawSourceInput F C gamma scaleCoeff scaleRep h_src ι A E B
      kappa kappa' hL where
  origin : ∀ i sign j s alpha ha word hw direction q,
    DisplayedSourceOrigin B.toUniformPacketBounds i sign j threshold
      ((B.joinReserve + 1) / 2) ((rawSources i sign j s alpha ha word hw direction).source q)

end

end Hilbert16.ExponentialMonomial
