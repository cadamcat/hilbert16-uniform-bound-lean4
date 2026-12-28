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

/-- Continuity of the linear coefficient suffices for strict positivity of the inhomogeneous
scalar variation. -/
theorem linear_variation_pos_of_continuous {a b w : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hw0 : w 0 = 0) (ha : Continuous a)
    (hw : ∀ t ∈ Icc 0 T, HasDerivAt w (a t * w t + b t) t)
    (hb : ∀ t ∈ Icc 0 T, 0 < b t) : 0 < w T :=
  linear_variation_pos hT hw0
    (fun t _ => (ha.integral_hasStrictDerivAt 0 t).hasDerivAt) hw hb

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
