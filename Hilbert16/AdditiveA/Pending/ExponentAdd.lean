import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Retest.PrefixSupport
/-!
# Exponent tuples add coordinatewise
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology Pointwise

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/- Proof sketch. Induction on `m`: `exponentOfCoordinates (m+1) v = toLex (v 0, exponentOfCoordinates m
(Fin.tail v))`, addition on `ℝ ×ₗ FlagExponent m` is componentwise (`toLex_add`), and
`Fin.tail (v + w) = Fin.tail v + Fin.tail w`. -/
/-- Reading exponent tuples is additive. -/
theorem exponentOfCoordinates_add (v w : Space m) :
    exponentOfCoordinates m (v + w) = exponentOfCoordinates m v + exponentOfCoordinates m w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change toLex ((v + w) 0, exponentOfCoordinates m (Fin.tail (v + w))) =
      toLex (v 0, exponentOfCoordinates m (Fin.tail v)) +
        toLex (w 0, exponentOfCoordinates m (Fin.tail w))
    rw [show Fin.tail (v + w) = Fin.tail v + Fin.tail w by rfl, ih]
    simp only [Pi.add_apply]
    rw [← Prod.mk_add_mk]
    exact toLex_add _ _

end Hilbert16.AdditiveA
