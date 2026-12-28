import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCoherence
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.PacketCalculus.FormalRateTranslation
/-!
# Real regime of the displayed exponential monomial

The saturated real regime is the original one. The displayed tree does not
move the ordinary basepoint or the real logarithms.
Source: 04-calculus.tex:315–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {m n k : ℕ} {b : Space n}

/-- The displayed tree does not change the saturated real regime. -/
def displayedRegime {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (W : PacketRegimeWitness C) :
    PacketRegimeWitness (displayedCore F C γ scaleCoeff scaleRep) where
  point := W.point
  admissible := W.admissible
  ordinary_converges := W.ordinary_converges
  flag := W.flag
  flag_saturated := W.flag_saturated
  flag_scale := W.flag_scale
  flag_background := W.flag_background

#print axioms displayedRegime

end Hilbert16.ExponentialMonomial
