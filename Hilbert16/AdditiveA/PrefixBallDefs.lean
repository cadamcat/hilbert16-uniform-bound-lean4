import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Inner functions of the holomorphic prefix bands and the middle room

On a band after the outer leading node without bin weights (`additiveWeightedBand`) the
prefix value `additivePrefixValue` is a finite sum of shift monomials, ordinary prefactor
germs and parameterized extractions `paramExtract P f g` of one of three inner functions of
the small arguments: bounded formal terms of an ordinary inner clock, infinite-anchor
profile jets of a primary one before its leading node, and the formal inner series after
it. These are named here, with the same bodies as in `additivePrefixValue`, so that their
bounds can be stated once.

The middle room lies between the presentation room (`additiveGeomRoom`: corrections below
`1/16`, small arguments in the half ball) and the wide room (`additiveGeomWideRoom`:
corrections below `1/8`, small arguments in the ball): corrections at most `3/32`, small
arguments at most three quarters of the radius, ordinary part in the ball of radius
`3/2` times the ordinary radius. Its closure in the ordinary and small-argument
coordinates lies in the wide room, so continuous data are bounded on it by compactness.

Source: `06-additive.tex:1209–1300,1385–1434`; `07-regular.tex:459–509,528–557`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The middle room of the geometric presentation: corrections at most `3/32`, small
arguments at most `3/4` of the radius, ordinary part within `3/2` of the ordinary radius.
Source: `07-regular.tex:528–557`. -/
def additiveGeomMidRoom (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) : Set ((Fin (5 + 6 * m) → ℂ) × ComplexSpace n) :=
  {y | y.2 ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) ∧
    ‖additiveThetaQ hmodel G y‖ ≤ 3 / 32 ∧
    ‖additiveThetaInner G y‖ ≤ 3 / 32 ∧
    ‖additiveSmallArgs hmodel X G y‖ ≤ 3 / 4 * X.radius}

/-- The inner function of the bounded formal terms of an ordinary inner clock (the `s < j`
branch of `additivePrefixValue`). Source: `06-additive.tex:1385–1434`. -/
def additiveBoundedInner (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℕ) (vExp B : ℕ) :
    (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ :=
  fun y => boundedPrefactorUnit hmodel X G π.1 vExp (y.1, y.2.2) *
    ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
      X.boundedFormal word sign n' π ![κ0, κ1] (chartClock0Ord G y.2.2)
        (chartBoundedOrd G y.2.2) *
        (y.1 (slotHQ m) * unitPower (-1 / (X.denominator : ℝ))
          (additiveThetaQ hmodel G (y.1, y.2.2))) ^ κ0 *
        (additiveSmallArgs hmodel X G (y.1, y.2.2) 2) ^ κ1

/-- The inner function of the infinite-anchor profile jets of a primary inner clock before
its leading node (the `min l r < j ≤ l` branch of `additivePrefixValue`); the parameter
slot carries the inner clock. Source: `06-additive.tex:1279–1312,1370–1384`. -/
def additiveInfiniteInner (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp B : ℕ) :
    (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ :=
  fun y => largePrefactorUnit hmodel X G r0 π uExp vExp (y.1, y.2.2) *
    ∑ jQ ∈ Finset.range B, ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
      X.infinite word sign n' π jQ ![κ0, κ1] y.2.1
        (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2)))
        (chartBoundedOrd G y.2.2) *
        (additiveSmallArgs hmodel X G (y.1, y.2.2) 0) ^ κ0 *
        (additiveSmallArgs hmodel X G (y.1, y.2.2) 1) ^ κ1 *
        invClockQ hmodel X G (y.1, y.2.2) ^ jQ

/-- The inner function of the formal inner series of a primary inner clock after the
first indices of both leads (the last branch of `additivePrefixValue`).
Source: `06-additive.tex:1350–1384`. -/
def additiveFormalInner (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp B : ℕ) :
    (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ :=
  fun y => largePrefactorUnit hmodel X G r0 π uExp vExp (y.1, y.2.2) *
    ∑ jQ ∈ Finset.range B, ∑ jq ∈ Finset.range B,
      chargeSeries (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2.2))
        (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
        invClockQ hmodel X G (y.1, y.2.2) ^ jQ *
        invClockInner X G (y.1, y.2.2) ^ jq

end Hilbert16.AdditiveA
