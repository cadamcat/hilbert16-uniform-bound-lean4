import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketLimitTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.CoefficientFiber

/-!
# `RegularPacketOperation`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Analytic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- One fixed holomorphic operation near the actual ordinary limiting
tuple. No fixed complex disk in the free inputs is assumed.
Source: 04-calculus.tex:623–652. -/
structure RegularPacketOperation (A : PacketTuple C s)
    (B : ∀ i, PositivePacketEstimates (A.core i)) where
  domain : Set (ComplexSpace s)
  domain_open : IsOpen domain
  value : ComplexSpace s → ℂ
  analytic : AnalyticOnNhd ℂ value domain
  limiting_tuple : packetLimitTuple B (fun j => (b j : ℂ)) ∈ domain
