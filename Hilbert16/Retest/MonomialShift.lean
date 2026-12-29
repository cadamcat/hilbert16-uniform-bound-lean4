import Hilbert16.Retest.TaylorAlgebra
import Hilbert16.Retest.TaylorGerm
/-!
# Fixed monomials and exponent translations

A single exponent carries one actual ordinary coefficient. Multiplication
by a unit-coefficient monomial translates every exponent, including negative
ones. Taylor extraction fixes these monomials and therefore respects fixed
translations of arbitrary raw arrays.
-/

noncomputable section

namespace Hilbert16.Retest

universe u v

variable {n : ℕ} {R : Type u}

namespace CoefficientArray

/-- One coefficient at one arbitrary exponent, with singleton support. -/
def single [Zero R] (g : FlagExponent n) (r : R) : CoefficientArray n R where
  coeff := (HahnSeries.single g r).coeff
  prefixLeftFinite :=
    (PrefixLeftFinite.of_finite (Set.finite_singleton g)).mono HahnSeries.support_single_subset

@[simp]
theorem toHahnSeries_single [Zero R] (g : FlagExponent n) (r : R) :
    (single g r).toHahnSeries = HahnSeries.single g r := rfl

@[simp]
theorem coeff_single [Zero R] (g h : FlagExponent n) (r : R) :
    (single g r).coeff h = if h = g then r else 0 := by
  change (HahnSeries.single g r).coeff h = _
  by_cases hh : h = g <;> simp [hh]

/-- A single-exponent array has no support outside that exponent. -/
theorem support_single_subset [Zero R] (g : FlagExponent n) (r : R) :
    Function.support (single g r).coeff ⊆ {g} := HahnSeries.support_single_subset

variable [Ring R]

@[simp]
theorem single_zero (g : FlagExponent n) : single g (0 : R) = 0 := by
  apply toHahnSeries_injective
  simp

/-- The zero-exponent embedding agrees with the existing coefficient
ring homomorphism. -/
@[simp]
theorem single_zero_exponent (r : R) : single (0 : FlagExponent n) r = constantHom n R r := rfl

/-- Multiplying single-exponent arrays adds their exponents exactly. -/
theorem single_mul_single (g h : FlagExponent n) (r s : R) :
    single g r * single h s = single (g + h) (r * s) := by
  apply toHahnSeries_injective
  simp only [toHahnSeries_mul, toHahnSeries_single, HahnSeries.single_mul_single]

/-- Left multiplication by a single coefficient is an exact translation
of the full coefficient function. -/
theorem coeff_single_mul (g h : FlagExponent n) (r : R) (a : CoefficientArray n R) :
    (single g r * a).coeff h = r * a.coeff (h - g) := by
  change ((single g r * a).toHahnSeries).coeff h = _
  rw [toHahnSeries_mul, toHahnSeries_single, HahnSeries.coeff_single_mul]
  rfl

/-- A fixed formal monomial has unit ordinary coefficient. -/
def monomial (g : FlagExponent n) : CoefficientArray n R := single g 1

@[simp]
theorem monomial_zero : monomial (0 : FlagExponent n) = (1 : CoefficientArray n R) := by
  simp [monomial]

/-- The exponent group acts multiplicatively by fixed monomials. -/
theorem monomial_mul (g h : FlagExponent n) :
    (monomial g : CoefficientArray n R) * monomial h = monomial (g + h) := by
  simp [monomial, single_mul_single]

/-- Extracting a fixed monomial leaves precisely an ordinary coefficient. -/
theorem single_eq_monomial_mul_constant (g : FlagExponent n) (r : R) :
    single g r = monomial g * constantHom n R r := by
  rw [monomial, ← single_zero_exponent, single_mul_single, add_zero, one_mul]

/-- Translate all exponents by an arbitrary fixed exponent. -/
def shift (g : FlagExponent n) (a : CoefficientArray n R) : CoefficientArray n R :=
  monomial g * a

/-- Fixed translation is an exact coefficient rule, with no sign
condition on the translation or on the original support. -/
@[simp]
theorem coeff_shift (g h : FlagExponent n) (a : CoefficientArray n R) :
    (shift g a).coeff h = a.coeff (h - g) := by
  simp [shift, monomial, coeff_single_mul]

@[simp]
theorem shift_zero_array (g : FlagExponent n) : shift g (0 : CoefficientArray n R) = 0 :=
  mul_zero _

@[simp]
theorem shift_zero_exponent (a : CoefficientArray n R) : shift 0 a = a := by
  simp [shift]

/-- Composing fixed translations adds their translation exponents. -/
theorem shift_shift (g h : FlagExponent n) (a : CoefficientArray n R) :
    shift g (shift h a) = shift (g + h) a := by
  simp only [shift, ← mul_assoc, monomial_mul]

/-- The opposite exponent exactly reverses a fixed translation. -/
@[simp]
theorem shift_neg_shift (g : FlagExponent n) (a : CoefficientArray n R) :
    shift (-g) (shift g a) = a := by
  rw [shift_shift, neg_add_cancel, shift_zero_exponent]

end CoefficientArray

variable {Context : Type v} {c d : OrdinaryChart Context}

namespace OrdinaryChartMap

end OrdinaryChartMap

end Hilbert16.Retest
