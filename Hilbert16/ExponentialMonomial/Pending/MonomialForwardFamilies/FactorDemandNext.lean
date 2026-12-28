import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorDemandSourceGrowth
import Hilbert16.PacketCalculus.FormalRateTranslation
noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Caller factor demands remain growth extensions of the joined next request.
Proof sketch: compose `displayedFactorDemand_growthExtension_source` at `L`,
`displayedSourceRequest_growthExtension` at `hL`, and
`displayedSource_growthExtension_next` at `Q,R'`. `GrowthExtension.trans`
carries the unchanged numerical controls and derivative inclusions.
Source: 03-separation.tex:91–112; 04-calculus.tex:299–306,315–354. -/
theorem displayedFactorDemand_growthExtension_next
    (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (Q R' L : PacketRequest m n k b) (hL : L.GrowthExtension R') :
    (displayedFactorDemand C γ L).GrowthExtension
      (displayedNextRequest C D γ scaleCoeff scaleRep Q R') :=
  (displayedFactorDemand_growthExtension_source F C γ scaleCoeff scaleRep L).trans
    ((displayedSourceRequest_growthExtension F C γ scaleCoeff scaleRep hL).trans
      (displayedSource_growthExtension_next C D γ scaleCoeff scaleRep Q R'))

end Hilbert16.ExponentialMonomial
