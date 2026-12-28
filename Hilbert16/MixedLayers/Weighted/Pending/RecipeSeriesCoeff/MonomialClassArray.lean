import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.Pending.FlagBackgroundGerm
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.TaylorGerm
/-!
# The formal array of a mixed monomial of slope zero is the monomial of its clock class
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The constant array of the zero function is zero. -/
private theorem recipeSeries_flagConstant_zero (m : ℕ) {n : ℕ} {b : Space n} :
    flagConstant m (b := b) (fun _ => (0 : ℂ)) = 0 := by
  rw [flagConstant, ordinaryGermAt, dif_pos analyticAt_const]
  have hz : (ComplexOrdinaryGerm.ofFun (fun _ : Space n => (0 : ℂ))
      (analyticAt_const : AnalyticAt ℝ (fun _ : Space n => (0 : ℂ)) b) :
      ComplexOrdinaryGerm b) = (0 : ComplexOrdinaryGerm b) := by
    apply Subtype.ext
    exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl)
  rw [hz, map_zero]

/-- In a commutative monoid with zero, if `x` is a unit and `p - q = a - c` in `ℤ`, then
`x ^ p * x⁻¹ ^ q = x ^ a * x⁻¹ ^ c`. -/
private theorem recipeSeries_unit_pow_mul_inv_pow {R : Type*} [CommMonoidWithZero R] {x : R}
    (hx : IsUnit x) (p q a c : ℕ) (h : (p : ℤ) - q = (a : ℤ) - c) :
    x ^ p * Ring.inverse x ^ q = x ^ a * Ring.inverse x ^ c := by
  have hxy : x * Ring.inverse x = 1 := Ring.mul_inverse_cancel x hx
  have hnat : p + c = a + q := by omega
  calc x ^ p * Ring.inverse x ^ q
      = x ^ p * Ring.inverse x ^ q * (x * Ring.inverse x) ^ c := by rw [hxy, one_pow, mul_one]
    _ = x ^ (p + c) * Ring.inverse x ^ (q + c) := by rw [mul_pow, pow_add, pow_add, mul_mul_mul_comm]
    _ = x ^ (a + q) * Ring.inverse x ^ (c + q) := by rw [hnat, add_comm c q]
    _ = x ^ a * Ring.inverse x ^ c * (x * Ring.inverse x) ^ q := by
        rw [mul_pow, pow_add, pow_add, mul_mul_mul_comm]
    _ = x ^ a * Ring.inverse x ^ c := by rw [hxy, one_pow, mul_one]

/-- A nonnegative power of a unit times the power of its inverse is the integer power
`formalClockZPow`. -/
private theorem recipeSeries_unit_zpow {m n : ℕ} {b : Space n} (x : FlagArray m n b) (hx : IsUnit x)
    (p r : ℕ) : x ^ p * Ring.inverse x ^ r = formalClockZPow x ((p : ℤ) - r) := by
  unfold formalClockZPow
  refine recipeSeries_unit_pow_mul_inv_pow hx p r _ _ ?_
  rw [Int.toNat_sub_toNat_neg]

/-- At slope `0` the formal array of a mixed monomial is the formal monomial of its clock class at its rates.
Source: `08-mixed.tex:65–95,1366–1408` (`TerminalRecipe.lean`). -/
theorem mixedMonomialArray_eq_clockClassArray (A : PrimitiveFlagMap (.mixed S C) D) (μ : MixedMonomial)
    (hslope : μ.slope = 0) (hL : IsUnit (formalClock D (A.clockExpression 0)))
    (hW : IsUnit (formalClock D (A.clockExpression 1))) :
    mixedMonomialArray (b := b) A μ = clockClassArray A (μ.rate 0, μ.rate 1) (mixedMonomialClass μ) := by
  have hdet : formalDetuning A 0 = formalClock D (A.clockExpression 1) := by
    have hz : flagConstant m (b := b) (fun _ : Space n => ((0 : ℝ) : ℂ)) = 0 := by
      simp only [Complex.ofReal_zero]
      exact recipeSeries_flagConstant_zero m
    rw [formalDetuning, hz, zero_mul, sub_zero]
  have hκ1 : (mixedMonomialClass μ).1 =
      ((μ.clockPower 0 : ℕ) : ℤ) - ((μ.inversePower 0 : ℕ) : ℤ) := rfl
  have hκ2 : (mixedMonomialClass μ).2 =
      ((μ.clockPower 1 + μ.detuningPower : ℕ) : ℤ) -
        ((μ.inversePower 1 + μ.inverseDetuningPower : ℕ) : ℤ) := by
    simp only [mixedMonomialClass]
    push_cast
    ring
  rw [mixedMonomialArray, clockClassArray, hslope, hdet, hκ1, hκ2,
    ← recipeSeries_unit_zpow _ hL, ← recipeSeries_unit_zpow _ hW]
  try dsimp only
  ring

end Hilbert16.MixedLayers
