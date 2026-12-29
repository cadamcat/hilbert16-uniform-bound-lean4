import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Retest.MonomialShift
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.RawProductTree
/-!
# Dependent-power outer scale of a later rate

An integer power of a dependent scale is an analytic background factor times
a monomial in strictly later rates. That monomial is the outer scale in the
triangular rate-difference equation. Its exponent vanishes through every
earlier band, so the formal difference keeps strict positive owning order.
Source: 04-calculus.tex:317–336.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {m n k : ℕ} {b : Space n}

/-- The later-rate exponent of `Z_i^p`: coordinate `l` is `-p a_il` for
`l > i`, and zero otherwise. -/
def laterShiftExponent (F : FlagSignature m k) (i : Fin m) (p : ℕ) : Space m :=
  fun l => if i < l then -((p : ℝ) * F.coefficient i l) else 0

theorem laterShiftExponent_early (F : FlagSignature m k) (i l : Fin m) (p : ℕ) (hl : l ≤ i) :
    laterShiftExponent F i p l = 0 := by
  simp [laterShiftExponent, not_lt.mpr hl]

theorem laterShiftExponent_later (F : FlagSignature m k) (i l : Fin m) (p : ℕ) (hl : i < l) :
    laterShiftExponent F i p l = -((p : ℝ) * F.coefficient i l) := by
  simp [laterShiftExponent, hl]

end Hilbert16.ExponentialMonomial
