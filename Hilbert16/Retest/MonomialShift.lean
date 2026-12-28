import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.JetProduct
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorAlgebra
import Hilbert16.Retest.TaylorExtraction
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

/-- Single-exponent arrays add their actual coefficient germs. -/
theorem single_add (g : FlagExponent n) (r s : R) :
    single g (r + s) = single g r + single g s := by
  apply toHahnSeries_injective
  simp only [toHahnSeries_single, toHahnSeries_add, HahnSeries.single_add]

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

/-- The actual support is translated injectively; no terms are discarded. -/
theorem support_shift (g : FlagExponent n) (a : CoefficientArray n R) :
    Function.support (shift g a).coeff = (fun h => g + h) '' Function.support a.coeff := by
  ext h
  change (shift g a).coeff h ≠ 0 ↔ ∃ k, a.coeff k ≠ 0 ∧ g + k = h
  rw [coeff_shift]
  constructor
  · intro hh
    exact ⟨h - g, hh, by rw [add_comm, sub_add_cancel]⟩
  · rintro ⟨k, hk, rfl⟩
    simpa using hk

@[simp]
theorem shift_zero_array (g : FlagExponent n) : shift g (0 : CoefficientArray n R) = 0 :=
  mul_zero _

/-- A fixed translation preserves addition of arbitrary raw arrays. -/
theorem shift_add (g : FlagExponent n) (a b : CoefficientArray n R) :
    shift g (a + b) = shift g a + shift g b := mul_add _ _ _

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

/-- Taylor extraction fixes each unit-coefficient monomial, even when
its exponent is negative. -/
theorem taylorTransportRingHom_monomial (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (g : FlagExponent n) :
    φ.taylorTransportRingHom Δ (CoefficientArray.monomial g) = CoefficientArray.monomial g := by
  classical
  have hconstant : ∀ h, ∃ r : ℝ,
      (CoefficientArray.monomial g : CoefficientArray n (ChartGerm d)).coeff h =
        ChartGerm.constantHom d r := by
    intro h
    by_cases hh : h = g
    · exact ⟨1, by simp [CoefficientArray.monomial, hh]⟩
    · exact ⟨0, by simp [CoefficientArray.monomial, hh]⟩
  apply CoefficientArray.ext
  funext h
  change (φ.taylorTransportHom Δ _).coeff h = _
  rw [φ.taylorTransportHom_constant_coeff Δ _ hconstant h]
  by_cases hh : h = g <;> simp [CoefficientArray.monomial, hh]

/-- Taylor extraction of one raw coefficient is its ordinary analytic
Taylor image multiplied by the same fixed formal monomial. -/
theorem taylorTransportRingHom_single (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (g : FlagExponent n) (f : ChartGerm d) :
    φ.taylorTransportRingHom Δ (CoefficientArray.single g f) =
      CoefficientArray.shift g (φ.taylorGermRingHom Δ f) := by
  rw [CoefficientArray.single_eq_monomial_mul_constant, map_mul,
    taylorTransportRingHom_monomial]
  rfl

/-- Fixed monomial translations commute with actual Taylor transport
of every raw array, including those with negative exponents. -/
theorem taylorTransportRingHom_shift (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (g : FlagExponent n)
    (a : CoefficientArray n (ChartGerm d)) :
    φ.taylorTransportRingHom Δ (CoefficientArray.shift g a) =
      CoefficientArray.shift g (φ.taylorTransportRingHom Δ a) := by
  simp only [CoefficientArray.shift, map_mul, taylorTransportRingHom_monomial]

end OrdinaryChartMap

#print axioms CoefficientArray.single_mul_single
#print axioms CoefficientArray.coeff_single_mul
#print axioms CoefficientArray.support_shift
#print axioms CoefficientArray.shift_shift
#print axioms CoefficientArray.shift_neg_shift
#print axioms OrdinaryChartMap.taylorTransportRingHom_monomial
#print axioms OrdinaryChartMap.taylorTransportRingHom_single
#print axioms OrdinaryChartMap.taylorTransportRingHom_shift

end Hilbert16.Retest
