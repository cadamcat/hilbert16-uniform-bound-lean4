import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Separation.Flags
/-!
Quantitative propagation of background errors through exact triangular flags.
The exponential difference estimate and a finite nonnegative influence
recursion give the analytic comparison used in §2, lines 753–764.
Comparison of this influence with real path rates requires separate estimates.
-/

open Set Filter
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- The exponential is Lipschitz with constant exp R on the left half-plane
Re z ≤ R. Endpoint real-part bounds therefore suffice. -/
theorem norm_exp_sub_exp_le_of_re_le {x y : ℂ} {R : ℝ}
    (hx : x.re ≤ R) (hy : y.re ≤ R) :
    ‖Complex.exp x - Complex.exp y‖ ≤ Real.exp R * ‖x - y‖ := by
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := {z : ℂ | z.re ≤ R})
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => by simpa only [Complex.norm_exp] using Real.exp_le_exp.mpr hz)
    (convex_halfSpace_re_le R) hy hx

universe u
variable {ι : Type u} {l : Filter ι} {m : ℕ}

namespace LogarithmicFlag

end LogarithmicFlag
end Hilbert16.Separation
