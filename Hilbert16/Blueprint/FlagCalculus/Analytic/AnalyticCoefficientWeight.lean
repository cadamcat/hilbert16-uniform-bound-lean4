import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketLimitTuple
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport

/-!
# `analyticCoefficientWeight`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Analytic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The weight of one ordered exponent word and its input coloring. The
factor 1/p! and derivatives of the actual analytic operation are explicit;
coefficients remain germs, rather than values at the base point.
Source: 04-calculus.tex:280–285,636–647. -/
def analyticCoefficientWeight {A : PacketTuple C s}
    {B : ∀ i, PositivePacketEstimates (A.core i)} (H : RegularPacketOperation A B)
    (sign : Bool) (word : List (Retest.FlagExponent m)) (color : Fin word.length → Fin s) :
    Germ (𝓝 b) ℂ :=
  ((fun t : Space n =>
    (1 / (word.length.factorial : ℂ)) *
      analyticCoordinateJet (List.ofFn color) H.value (packetLimitTuple B (fun j => (t j : ℂ)))) :
        Germ (𝓝 b) ℂ) *
    ∏ q : Fin word.length,
      (((A.core (color q)).tree.array sign).coeff (word.get q) : Germ (𝓝 b) ℂ)
