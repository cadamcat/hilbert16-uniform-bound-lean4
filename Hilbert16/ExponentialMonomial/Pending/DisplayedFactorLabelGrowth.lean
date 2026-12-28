import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.FactorGrowthOnBand
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Displayed label growth from its fixed factor demand -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The prepared estimates of the fixed factor demand suffice for
the displayed labels and their uses. Source: 04-calculus.tex:95–109,288–306,315–354. -/
theorem displayedLabelGrowth_ofFactorDemand
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (K : ℝ) (L : PacketRequest m n k b)
    (hlabels : L.labels ⊆
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).labels)
    (hG : PacketLabelGrowth A_base E_base (displayedFactorDemand C γ L) K) :
    PacketLabelGrowth
      (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
      (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)) L
      (displayedGrowthTransport F C γ scaleCoeff L K) := by
  exact displayedLabelGrowth_of_reads F C γ scaleCoeff scaleRep h_src ι A_base E_base K L
    ⟨subset_rfl, fun _ h => h, subset_rfl⟩ hG

end Hilbert16.ExponentialMonomial
