import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWeight
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWords
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.PrefixSupport

/-!
# `packetAnalyticCoefficient`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Analytic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Analytic substitution is computed by an actual finite coefficient sum.
Its output packet will certify analyticity and prefix-left-finite support.
Source: 04-calculus.tex:245–285,636–647. -/
def packetAnalyticCoefficient {A : PacketTuple C s}
    {B : ∀ i, PositivePacketEstimates (A.core i)} (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Retest.FlagExponent m) : Germ (𝓝 b) ℂ :=
  ∑ word ∈ analyticCoefficientWords A sign ν,
    ∑ color : Fin word.length → Fin s, analyticCoefficientWeight H sign word color
