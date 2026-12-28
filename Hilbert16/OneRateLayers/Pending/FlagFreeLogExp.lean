import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
/-!
# Exponentials of the free logarithms
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k}

/- Proof sketch. `none`: `Complex.exp_log` (a slit-plane point is nonzero, `Complex.slitPlane_ne_zero`). `some P`: `Complex.exp_add`, `Complex.exp_log` of the slit-plane ratio, and `mul_div_cancel₀` with `Complex.exp_ne_zero`. -/
/-- In each determination the exponential of a free logarithm is the free coordinate. -/
theorem exp_flagFreeLog (t : FlagLift F) {x : ComplexSpace (n + k)}
    (hx : x ∈ flagFreeLogDomain t) (l : Fin k) :
    Complex.exp (flagFreeLog t x l) = x (Fin.natAdd n l) := by
  cases t with
  | none =>
      exact Complex.exp_log (Complex.slitPlane_ne_zero (hx l))
  | some P =>
      dsimp [flagFreeLog]
      rw [Complex.exp_add]
      rw [Complex.exp_log (Complex.slitPlane_ne_zero (hx.2.2.2 l))]
      field_simp [Complex.exp_ne_zero]

end Hilbert16.OneRateLayers
