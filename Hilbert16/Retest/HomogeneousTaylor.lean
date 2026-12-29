import Hilbert16.Retest.DerivativeSupport
import Hilbert16.Retest.TaylorIncrementAddition
/-!
# Homogeneous Taylor arrays and finite coefficient degrees

Each homogeneous Taylor term is an actual finite polynomial in positive
increment arrays and embedded ambient derivative germs. Its coefficient
is the complete fixed-length word sum. The actual finite word fiber gives
a natural bound on all degrees contributing to any requested coefficient.
-/

noncomputable section

open scoped BigOperators Pointwise

namespace Hilbert16.Retest

universe u v

variable {n k : ℕ}

namespace CoefficientArray

variable {R : Type u} [CommRing R]

/-- An embedded ordinary coefficient multiplies every array coefficient
by that same germ, without changing its exponent. -/
theorem coeff_constantHom_mul (r : R) (a : CoefficientArray n R) (g : FlagExponent n) :
    (constantHom n R r * a).coeff g = r * a.coeff g := by
  rw [← single_zero_exponent, coeff_single_mul, sub_zero]

end CoefficientArray

variable {Context : Type v} {c d : OrdinaryChart Context}

namespace OrdinaryChartMap

end OrdinaryChartMap

end Hilbert16.Retest
