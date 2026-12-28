import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
/-!
# The small-damping value split at the retirement transition

At the retirement node the inverse-ratio slot `Z_k⁻¹` becomes current. The stage-true value is a polynomial in
`h = Z_k⁻¹ · U` of the bin's degree `⌊ε' 2^p⌋`; it splits into the polynomial of a fixed degree `N` (the head) and the
power `(Z_k⁻¹)^(N+1)` times the remaining part (the tail). Source: `08-mixed.tex:1166–1183`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The factor `U` of the inverse ratio `h = Z_k⁻¹ · U`: the quotient of the two clock corrections by the ratio
unit. Source: `08-mixed.tex:120–126,1166–1175`. -/
def smallInverseUnitAt {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} (g : MixedUnbalancedGeometry A d)
    (E : FlagChartExtension D) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) : ℂ :=
  (1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t) /
    (g.ratioUnit E y.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t))

/-- The stage-true base value with an explicit truncation degree `J` of the optimal polynomials.
Source: `08-mixed.tex:755–768,1166–1183`. -/
def smallTrueBaseAt {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} (g : MixedUnbalancedGeometry A d)
    (E : FlagChartExtension D) (ν : ℝ) (J : ℕ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (pt : MixedCoefficientPoint S) : ℂ := by
  classical
  exact if ν ∈ smallChargeSet S then
    smallFreeTerm S ν (fastSlotAt g y.1 .shift trivial) pt +
      smallChargeFactor g ν y.1 * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        smallClockPrefactor g ν l y.1 *
          mixedSmallFullPolynomial S ν l J (smallInverseRatio g E y, (fastSlotAt g y.1 .shift trivial, pt))
  else 0

/-- The part of the optimal polynomials of degree `J` beyond degree `N`, divided by `(Z_k⁻¹)^(N+1)`.
Source: `08-mixed.tex:1166–1183`. -/
def smallTrueTailAt {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} (g : MixedUnbalancedGeometry A d)
    (E : FlagChartExtension D) (ν : ℝ) (N J : ℕ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (pt : MixedCoefficientPoint S) : ℂ := by
  classical
  exact if ν ∈ smallChargeSet S then
    smallChargeFactor g ν y.1 * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
      smallClockPrefactor g ν l y.1 *
        (smallInverseUnitAt g E y ^ (N + 1) *
          ∑ q ∈ Finset.range (J - N),
            mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q))
              (fastSlotAt g y.1 .shift trivial, pt) * smallInverseRatio g E y ^ q)
  else 0

/-- The head at the retirement transition: the jet along the word of the stage-true value truncated at degree
`min N ⌊ε' 2^p⌋`, at the shifted small arguments and coefficient point. Source: `08-mixed.tex:1130–1135,1166–1183`. -/
def smallRetirementHead {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} (g : MixedUnbalancedGeometry A d)
    {E : FlagChartExtension D} (Y : MixedChartData A E) (word : List (Fin a)) (ε' ν : ℝ) (p : ℤ) (N : ℕ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) : ℂ :=
  mixedOutputJet C (fun v => smallTrueBaseAt g E ν (min N (fastGevreyDegree ε' p))
    (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint Y y.2 + v.2)) word 0

/-- The tail at the retirement transition: the jet along the word of `smallTrueTailAt` at the bin's degree, at the
shifted small arguments and coefficient point. Source: `08-mixed.tex:1130–1135,1166–1183`. -/
def smallRetirementTail {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} (g : MixedUnbalancedGeometry A d)
    {E : FlagChartExtension D} (Y : MixedChartData A E) (word : List (Fin a)) (ε' ν : ℝ) (p : ℤ) (N : ℕ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) : ℂ :=
  mixedOutputJet C (fun v => smallTrueTailAt g E ν N (fastGevreyDegree ε' p)
    (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint Y y.2 + v.2)) word 0

end Hilbert16.MixedLayers
