import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Polygonal paths from an inner endpoint to the zero-data vertex of the fiber change

A path is given by five points; its `k`-th segment runs from `P k` to `P (k+1)`, parametrized by `s ∈ [0, 1]`.
`charPathLength` is the arc length from `P 0` to the point of parameter `s` on the `k`-th segment.
Source: `06-additive.tex:193–228,351–364,696–726`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

variable {S : AdditiveASpec}

/-- The zero-data vertex of the fiber change of the lateral construction of outer modulus `R` (`fiber_boundary`). -/
def fiberVertex (L : AdditiveALateralLinearization S) (R : ℝ) : ℂ :=
  ((if S.sign = -1 then L.geometry.factor * R else -(L.geometry.factor * R) : ℝ) : ℂ)

/-- The point of parameter `s` on the `k`-th segment of the path `P`. -/
def charPathPoint (P : Fin 5 → ℂ) (k : Fin 4) (s : ℝ) : ℂ :=
  P k.castSucc + (s : ℂ) * (P k.succ - P k.castSucc)

/-- The arc length from `P 0` to the point of parameter `s` on the `k`-th segment. -/
def charPathLength (P : Fin 5 → ℂ) (k : Fin 4) (s : ℝ) : ℝ :=
  (∑ j : Fin 4, if j < k then ‖P j.succ - P j.castSucc‖ else 0) + s * ‖P k.succ - P k.castSucc‖

/-- The diagonal coefficient `sign (1 + Z)` of the lateral equation at the endpoint `ζ` (`Z` the clock-correction profile). -/
def lateralDiag (L : AdditiveALateralLinearization S) (upper : Bool) (q₀ R₀ : ℝ) (z : ℂ)
    (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (ζ : ℂ) : ℂ :=
  (S.sign : ℂ) * (1 + lateralSlowProfiles L.geometry S.slow upper q₀ R₀ (z, ζ, a) (Fin.last S.slow.count))

/-- The integral of `f` along the path `P` up to the point of parameter `s` on the `k`-th segment. -/
def charPathIntegral (f : ℂ → ℂ) (P : Fin 5 → ℂ) (k : Fin 4) (s : ℝ) : ℂ :=
  (∑ j : Fin 4, if j < k then ∫ t in (0 : ℝ)..1, f (charPathPoint P j t) * (P j.succ - P j.castSucc) else 0) +
    ∫ t in (0 : ℝ)..s, f (charPathPoint P k t) * (P k.succ - P k.castSucc)

end Hilbert16.AdditiveA
