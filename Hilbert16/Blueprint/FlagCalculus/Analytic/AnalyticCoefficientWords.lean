import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.Analytic.TupleIncrementSupport
import Hilbert16.Blueprint.FlagCalculus.Analytic.TupleIncrementSupportPrefix
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.Support

/-!
# `analyticCoefficientWords`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Analytic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The actual finite ordered coefficient fiber supplied by the support
theorem. Coloring its slots by a finite input tuple remains finite. -/
def analyticCoefficientWords (A : PacketTuple C s) (sign : Bool)
    (ν : Retest.FlagExponent m) : Finset (List (Retest.FlagExponent m)) :=
  (Retest.finite_coefficientWords (tupleIncrementSupport_prefix A sign).isPWO
    (fun _ h => h.1) ν).toFinset
