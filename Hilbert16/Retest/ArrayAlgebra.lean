import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Hilbert16.Retest.InsertionTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.SupportAlgebra
/-!
# Algebra of successive-prefix coefficient arrays

The prefix-left-finite Hahn series form a subring. Coefficient arrays have
exactly this ring structure, with pointwise addition and finite convolution
multiplication. Unused-level refinement is the existing zero extension and
preserves the ring operations.
-/

noncomputable section

namespace Hilbert16.Retest

open scoped Pointwise

universe u

variable {m n : ℕ} {R : Type u}

/-- Hahn series with the full successive-prefix support condition form
a subring, using finite unions and Minkowski sums of actual supports. -/
def prefixSeriesSubring (n : ℕ) (R : Type u) [Ring R] :
    Subring (HahnSeries (FlagExponent n) R) where
  carrier := {a | PrefixLeftFinite a.support}
  zero_mem' := by
    change PrefixLeftFinite (HahnSeries.support (0 : HahnSeries (FlagExponent n) R))
    rw [HahnSeries.support_zero]
    exact PrefixLeftFinite.of_finite Set.finite_empty
  one_mem' := by
    apply (PrefixLeftFinite.of_finite (Set.finite_singleton (0 : FlagExponent n))).mono
    exact HahnSeries.support_single_subset
  add_mem' ha hb := (ha.union hb).mono (HahnSeries.support_add_subset _ _)
  neg_mem' ha := ha.mono (HahnSeries.support_neg_subset _)
  mul_mem' ha hb := (ha.add hb).mono HahnSeries.support_mul_subset

namespace CoefficientArray

/-- Coefficient arrays are equal precisely when their coefficient
functions are equal; the support evidence adds no further data. -/
@[ext]
theorem ext [Zero R] {a b : CoefficientArray n R} (h : a.coeff = b.coeff) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- The unchanged-coefficient embedding loses no array information. -/
theorem toHahnSeries_injective [Zero R] :
    Function.Injective (toHahnSeries : CoefficientArray n R → HahnSeries (FlagExponent n) R) := by
  intro a b h
  exact ext (congrArg HahnSeries.coeff h)

variable [Ring R]

/-- An array and a prefix-left-finite Hahn series retain exactly the same
coefficient function. -/
def seriesEquiv (n : ℕ) (R : Type u) [Ring R] :
    CoefficientArray n R ≃ prefixSeriesSubring n R where
  toFun a := ⟨a.toHahnSeries, a.prefixLeftFinite⟩
  invFun a := ⟨a.val.coeff, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instRing : Ring (CoefficientArray n R) := (seriesEquiv n R).ring

/-- The coefficient-function identification is the actual ring
equivalence, so the transferred operations are finite series algebra. -/
def seriesRingEquiv (n : ℕ) (R : Type u) [Ring R] :
    CoefficientArray n R ≃+* prefixSeriesSubring n R :=
  (seriesEquiv n R).ringEquiv

/-- Arrays embed as a ring with their coefficients unchanged. -/
def toHahnSeriesHom : CoefficientArray n R →+* HahnSeries (FlagExponent n) R :=
  (prefixSeriesSubring n R).subtype.comp (seriesRingEquiv n R).toRingHom

@[simp]
theorem toHahnSeriesHom_apply (a : CoefficientArray n R) :
    toHahnSeriesHom a = a.toHahnSeries := rfl

@[simp]
theorem toHahnSeries_zero : (0 : CoefficientArray n R).toHahnSeries = 0 :=
  map_zero toHahnSeriesHom

@[simp]
theorem toHahnSeries_one : (1 : CoefficientArray n R).toHahnSeries = 1 :=
  map_one toHahnSeriesHom

@[simp]
theorem toHahnSeries_add (a b : CoefficientArray n R) :
    (a + b).toHahnSeries = a.toHahnSeries + b.toHahnSeries :=
  map_add toHahnSeriesHom a b

@[simp]
theorem toHahnSeries_neg (a : CoefficientArray n R) :
    (-a).toHahnSeries = -a.toHahnSeries :=
  map_neg toHahnSeriesHom a

@[simp]
theorem toHahnSeries_mul (a b : CoefficientArray n R) :
    (a * b).toHahnSeries = a.toHahnSeries * b.toHahnSeries :=
  map_mul toHahnSeriesHom a b

@[simp]
theorem coeff_zero : (0 : CoefficientArray n R).coeff = 0 := rfl

@[simp]
theorem coeff_one (g : FlagExponent n) :
    (1 : CoefficientArray n R).coeff g = if g = 0 then 1 else 0 := by
  have h : (1 : CoefficientArray n R).coeff g =
      (1 : HahnSeries (FlagExponent n) R).coeff g :=
    congrArg (fun a : HahnSeries (FlagExponent n) R => a.coeff g) toHahnSeries_one
  rw [h]
  by_cases hg : g = 0 <;> simp [hg]

@[simp]
theorem coeff_add (a b : CoefficientArray n R) : (a + b).coeff = a.coeff + b.coeff := rfl

@[simp]
theorem coeff_neg (a : CoefficientArray n R) : (-a).coeff = -a.coeff := rfl

/-- Array multiplication is the finite convolution over its actual
support antidiagonal at the requested exponent. -/
theorem coeff_mul (a b : CoefficientArray n R) (g : FlagExponent n) :
    (a * b).coeff g =
      ∑ p ∈ Finset.antidiagonal a.toHahnSeries.isPWO_support b.toHahnSeries.isPWO_support g,
        a.coeff p.1 * b.coeff p.2 :=
  HahnSeries.coeff_mul

/-- The full prefix support bound for the product, including negative
source exponents. -/
theorem support_mul_subset (a b : CoefficientArray n R) :
    Function.support (a * b).coeff ⊆ Function.support a.coeff + Function.support b.coeff :=
  HahnSeries.support_mul_subset

/-- The existing array refinement is precisely the previously proved
formal algebra embedding on every coefficient. -/
@[simp]
theorem toHahnSeries_refine (a : CoefficientArray m R) (e : FlagInsertion m n) :
    (a.refine e).toHahnSeries = e.seriesRingHom a.toHahnSeries := by
  apply HahnSeries.ext
  exact (e.coeff_seriesRingHom a.toHahnSeries).symm

/-- Old coefficients are retained at their inserted exponents. -/
@[simp]
theorem coeff_refine_map (a : CoefficientArray m R) (e : FlagInsertion m n)
    (g : FlagExponent m) : (a.refine e).coeff (e.map g) = a.coeff g :=
  e.orderEmbedding.injective.extend_apply a.coeff 0 g

end CoefficientArray

/-- Commutative coefficients give a commutative array ring, through the
same unchanged-coefficient ring embedding. -/
instance CoefficientArray.instCommRing [CommRing R] : CommRing (CoefficientArray n R) :=
  (CoefficientArray.seriesEquiv n R).commRing

end Hilbert16.Retest
