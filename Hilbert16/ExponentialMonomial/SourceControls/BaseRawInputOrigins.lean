import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.SourceControls.RawSourceInputOrigins
import Hilbert16.ExponentialMonomial.MonomialAvailability
/-! # Raw bounds of displayed monomials with their source factors

Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–452.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The growth, transition and source estimates retain the identities of the
actual input sources through the common threshold refinement. -/
structure DisplayedBaseRawInputWithOrigins
    (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    (ι : Type) (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    extends DisplayedBaseRawInput F C gamma scaleCoeff scaleRep h_src ι A E B where
  origin : ∀ i sign j s alpha ha word hw direction q,
    DisplayedSourceOrigin B.toUniformPacketBounds i sign j rawThreshold
      ((B.joinReserve + 1) / 2) ((rawSources i sign j s alpha ha word hw direction).source q)

end Hilbert16.ExponentialMonomial
