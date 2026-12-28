import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.Pending.DisplayedPlannedEstimates
import Hilbert16.ExponentialMonomial.SourceControls.PacketData
import Hilbert16.ExponentialMonomial.SourceControls.ResponseControls
import Hilbert16.ExponentialMonomial.SourceControls.ResponsePrecisionControls
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Exponential monomial packets with retained source controls

Source: 03-separation.tex:174–205; 04-calculus.tex:315–354,407–452.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Assemble the monomial packet from the displayed data whose actual planned
response was selected together with its source controls. -/
def displayedSourceMonomialPacket (C : PacketCore Tag F n b) (D : PacketData C)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    MonomialPacket C γ :=
  let data := displayedSourcePacketData C D γ scaleCoeff scaleRep
  ⟨displayedCore F C γ scaleCoeff scaleRep, data, data.pathSupply,
    displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep,
    displayedCore_freeDomain F C γ scaleCoeff scaleRep,
    displayedLateralCentralFormula F C γ scaleCoeff scaleRep,
    (fun x hx => displayedCore_real_identity F C γ scaleCoeff scaleRep x hx),
    taylorUnit C γ, taylorUnit_positive C γ,
    (fun sign => taylorUnit_constant C γ sign),
    (fun sign => displayedCore_formal F C γ scaleCoeff scaleRep sign)⟩

/-- Both source factors, common precision, reserve and path geometry refer to
the planned response stored in this very monomial packet. -/
theorem displayedSourceMonomialPacket_controls (C : PacketCore Tag F n b) (D : PacketData C)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b ((displayedPlan F C γ scaleCoeff scaleRep D) R).working ι)
    (hA : A.Covers ((displayedPlan F C γ scaleCoeff scaleRep D) R).comparisons)
    (hr : displayedFamilyRooms C D γ scaleCoeff scaleRep R ι A)
    (E : ∀ i, PacketFlagEvaluation (displayedCore F C γ scaleCoeff scaleRep) (A.test i)) :
    DisplayedResponsePrecisionControls
      (displayedPlannedBaseResponse C D γ scaleCoeff scaleRep R ι A hA hr E)
      ((displayedSourceMonomialPacket C D γ scaleCoeff scaleRep).data.planned_response
        R ι A hA hr E) :=
  displayedSourcePacketData_controls C D γ scaleCoeff scaleRep R ι A hA hr E

end Hilbert16.ExponentialMonomial
