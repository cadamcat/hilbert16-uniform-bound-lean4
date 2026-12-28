import Hilbert16.Blueprint.ComplexGerms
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

/-!
# `tupleIncrementSupport`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Analytic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Union of the nonzero strict-positive increment supports. Zero is
excluded before forming words, so a coefficient cannot acquire infinitely
many repetitions of a zero factor. Source: 04-calculus.tex:245–277. -/
def tupleIncrementSupport (A : PacketTuple C s) (sign : Bool) : Set (Retest.FlagExponent m) :=
  {ν | 0 < ν ∧ ∃ i, ((A.core i).tree.array sign).coeff ν ≠ 0}
