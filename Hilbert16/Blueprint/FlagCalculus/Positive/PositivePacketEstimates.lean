import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketPlan
import Hilbert16.Blueprint.FlagCalculus.Positive.RealOrdinaryPacketLimit
import Hilbert16.Blueprint.FlagCalculus.Positive.UniformPositivePacketBounds
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport

/-!
# `PositivePacketEstimates`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Positive`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Positive packet estimates retain one actual analytic zero coefficient
and common finite-family angular estimates. A real-valued representative
receives the corresponding real analytic limiting germ.
Source: 04-calculus.tex:561–615. -/
structure PositivePacketEstimates (C : PacketCore Tag F n b) where
  zero : OrdinaryCoefficient n b ((C.tree.array true).coeff 0)
  zero_germs : (C.tree.array true).coeff 0 = (C.tree.array false).coeff 0
  plan : ∀ R : PacketRequest m n k b, PositivePacketPlan C R zero.value zero.domain
  estimates : ∀ (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (plan R).working ι),
    A.Covers (plan R).comparisons → ∀ E : ∀ i, PacketEvaluation C (A.test i),
      ∃ response : PacketResponse A E,
        Nonempty (UniformPositivePacketBounds C zero.value response.family response.evaluation)
  real_limit : ∀ f : Space (n + k) → ℝ, AnalyticOnNhd ℝ f C.realDomain →
    (∀ x ∈ C.realDomain, C.realFunction x = (f x : ℂ)) →
      Nonempty (RealOrdinaryPacketLimit C f)
