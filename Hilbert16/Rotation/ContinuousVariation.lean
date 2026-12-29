import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Hilbert16.Challenge
import Hilbert16.Rotation.Basic
import Hilbert16.Rotation.Variational
/-!
# Rotation variation with a continuous trace coefficient

The integral of the continuous trace supplies the primitive in the integrating-factor argument.
-/

noncomputable section

namespace Hilbert16.Rotation

open Set

/-- The rotation variational determinant is positive when its trace coefficient is continuous;
no separately chosen primitive is required. -/
theorem rotation_variational_determinant_pos_of_continuous_trace {v u : ℝ → Plane}
    {A : ℝ → Plane →L[ℝ] Plane} {T : ℝ}
    (hT : 0 < T) (hu0 : u 0 = 0)
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (A t (v t)) t)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A t (u t) + quarterTurn (v t)) t)
    (htrace : Continuous (fun t => (A t (1, 0)).1 + (A t (0, 1)).2))
    (hvne : ∀ t ∈ Icc 0 T, v t ≠ 0) :
    0 < determinant (v T) (u T) :=
  rotation_variational_determinant_pos hT hu0 hv hu
    (fun t _ => (htrace.integral_hasStrictDerivAt 0 t).hasDerivAt) hvne

end Hilbert16.Rotation
