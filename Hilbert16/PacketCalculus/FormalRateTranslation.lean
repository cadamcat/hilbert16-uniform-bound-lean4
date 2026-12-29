import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PacketCalculus.FormalExponential
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.Blueprint.PacketRealizations
/-!
# Descending formal translation of later rates

The exact triangular rate-difference equation has a recursively constructed
formal solution from last node to first. Strictly positive
owning order is retained throughout its finite Taylor coefficients.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.Retest
open scoped BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {j : Fin m}

/-- Only strictly later rates are translated at this transition. -/
abbrev LaterRate (j : Fin m) := {i : Fin m // j < i}

end Hilbert16.PacketCalculus
