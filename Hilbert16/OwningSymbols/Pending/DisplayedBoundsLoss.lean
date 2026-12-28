import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.OwningSymbols.PreparedLoss
import Hilbert16.PacketCalculus.FormalRateTranslation
/-!
# The displayed bounds transport has linear losses

Source: 04-calculus.tex:315–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The displayed map's output certificate supplies one fixed linear loss
transport for those same output bounds at every numerical level.
Source: 04-calculus.tex:315–354,407–429. -/
theorem displayedBounds_linearLoss (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    LinearLossTransport (displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep) := by
  intro ι R O hPO A_base E_base K B hG hside
  exact (displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep).boundsOfBase
    ι R O hPO A_base E_base K B hG hside

end Hilbert16.OwningSymbols
