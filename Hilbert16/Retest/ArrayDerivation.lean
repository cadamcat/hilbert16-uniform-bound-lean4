import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorAlgebra
import Hilbert16.Retest.TaylorExtraction
import Hilbert16.Retest.TaylorGerm
/-!
# Coefficient and exponent derivations of arrays

An additive coefficient map acts on each ordinary coefficient and can only
shrink support. A coefficient derivation and the Euler maps associated to
additive exponent weights satisfy the Leibniz rule for the actual finite
convolution. Multiplying the Euler maps by logarithmic-rate arrays gives
the full symbolic derivative, including the ordinary coefficient derivative.
-/

noncomputable section

open scoped BigOperators

namespace Hilbert16.Retest

universe u v

variable {n k : ℕ} {R : Type u} {S : Type v}

namespace CoefficientArray

section CoefficientMaps

variable [Ring R] [Ring S]

/-- Apply an actual additive map to every coefficient, retaining the
successive-prefix support condition. -/
def coefficientMap (f : R →+ S) : CoefficientArray n R →+ CoefficientArray n S where
  toFun a :=
    { coeff := fun g => f (a.coeff g)
      prefixLeftFinite := a.prefixLeftFinite.mono (by
        intro g hg hzero
        exact hg (by simp [hzero])) }
  map_zero' := by
    apply ext
    funext g
    exact map_zero f
  map_add' a b := by
    apply ext
    funext g
    exact map_add f (a.coeff g) (b.coeff g)

@[simp]
theorem coeff_coefficientMap (f : R →+ S) (a : CoefficientArray n R)
    (g : FlagExponent n) : (coefficientMap f a).coeff g = f (a.coeff g) := rfl

/-- Applying an additive coefficient map introduces no new exponents. -/
theorem support_coefficientMap_subset (f : R →+ S) (a : CoefficientArray n R) :
    Function.support (coefficientMap f a).coeff ⊆ Function.support a.coeff := by
  intro g hg hzero
  exact hg (by simp [hzero])

/-- A coefficient derivation differentiates the common original finite
convolution fiber, even when differentiating removes some coefficients. -/
theorem coefficientMap_mul (δ : R →+ R)
    (hδ : ∀ r s, δ (r * s) = δ r * s + r * δ s)
    (a b : CoefficientArray n R) :
    coefficientMap δ (a * b) = coefficientMap δ a * b + a * coefficientMap δ b := by
  classical
  apply ext
  funext g
  change δ ((a * b).coeff g) =
    (coefficientMap δ a * b).coeff g + (a * coefficientMap δ b).coeff g
  rw [coeff_mul_of_support_subset a b a.prefixLeftFinite b.prefixLeftFinite
      Set.Subset.rfl Set.Subset.rfl g,
    coeff_mul_of_support_subset (coefficientMap δ a) b a.prefixLeftFinite b.prefixLeftFinite
      (support_coefficientMap_subset δ a) Set.Subset.rfl g,
    coeff_mul_of_support_subset a (coefficientMap δ b) a.prefixLeftFinite b.prefixLeftFinite
      Set.Subset.rfl (support_coefficientMap_subset δ b) g,
    map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  exact hδ (a.coeff p.1) (b.coeff p.2)

/-- A single coefficient is mapped by the same ordinary additive map. -/
theorem coefficientMap_single (f : R →+ S) (g : FlagExponent n) (r : R) :
    coefficientMap f (single g r) = single g (f r) := by
  apply ext
  funext h
  by_cases hh : h = g <;> simp [hh]

end CoefficientMaps

section EulerMaps

variable [CommRing R]

/-- The Euler map weights each coefficient by an additive exponent weight. -/
def eulerHom (ell : FlagExponent n →+ R) : CoefficientArray n R →+ CoefficientArray n R where
  toFun a :=
    { coeff := fun g => ell g * a.coeff g
      prefixLeftFinite := a.prefixLeftFinite.mono (by
        intro g hg hzero
        exact hg (by simp [hzero])) }
  map_zero' := by
    apply ext
    funext g
    exact mul_zero _
  map_add' a b := by
    apply ext
    funext g
    exact mul_add _ _ _

@[simp]
theorem coeff_eulerHom (ell : FlagExponent n →+ R) (a : CoefficientArray n R)
    (g : FlagExponent n) : (eulerHom ell a).coeff g = ell g * a.coeff g := rfl

/-- Euler weighting retains only exponents already present in the source. -/
theorem support_eulerHom_subset (ell : FlagExponent n →+ R) (a : CoefficientArray n R) :
    Function.support (eulerHom ell a).coeff ⊆ Function.support a.coeff := by
  intro g hg hzero
  exact hg (by simp [hzero])

/-- Additivity of the exponent weight gives the Leibniz rule on every
actual convolution pair. -/
theorem eulerHom_mul (ell : FlagExponent n →+ R) (a b : CoefficientArray n R) :
    eulerHom ell (a * b) = eulerHom ell a * b + a * eulerHom ell b := by
  classical
  apply ext
  funext g
  change ell g * (a * b).coeff g =
    (eulerHom ell a * b).coeff g + (a * eulerHom ell b).coeff g
  rw [coeff_mul_of_support_subset a b a.prefixLeftFinite b.prefixLeftFinite
      Set.Subset.rfl Set.Subset.rfl g,
    coeff_mul_of_support_subset (eulerHom ell a) b a.prefixLeftFinite b.prefixLeftFinite
      (support_eulerHom_subset ell a) Set.Subset.rfl g,
    coeff_mul_of_support_subset a (eulerHom ell b) a.prefixLeftFinite b.prefixLeftFinite
      Set.Subset.rfl (support_eulerHom_subset ell b) g,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hsum : p.1 + p.2 = g := (Finset.mem_antidiagonal.mp hp).2.2
  simp only [coeff_eulerHom, ← hsum, map_add]
  ring

/-- A single exponent receives precisely its own Euler weight. -/
theorem eulerHom_single (ell : FlagExponent n →+ R) (g : FlagExponent n) (r : R) :
    eulerHom ell (single g r) = single g (ell g * r) := by
  apply ext
  funext h
  by_cases hh : h = g <;> simp [hh]

/-- Exponent-zero ordinary coefficients have no Euler contribution. -/
@[simp]
theorem eulerHom_constant (ell : FlagExponent n →+ R) (r : R) :
    eulerHom ell (constantHom n R r) = 0 := by
  rw [← single_zero_exponent, eulerHom_single, map_zero, zero_mul, single_zero]

/-- The Euler contribution has zero exponent-zero coefficient. -/
@[simp]
theorem coeff_eulerHom_zero (ell : FlagExponent n →+ R) (a : CoefficientArray n R) :
    (eulerHom ell a).coeff 0 = 0 := by simp

/-- The full symbolic derivative uses the actual logarithmic-rate arrays,
whose later exponent coordinates need not be nonnegative. -/
def symbolDerivativeHom (δ : R →+ R) (ell : Fin k → FlagExponent n →+ R)
    (logRate : Fin k → CoefficientArray n R) :
    CoefficientArray n R →+ CoefficientArray n R where
  toFun a := coefficientMap δ a + ∑ i, logRate i * eulerHom (ell i) a
  map_zero' := by simp
  map_add' a b := by
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    abel

/-- Evaluation is the coefficient derivative plus the finite sum of all
exponent-weighted logarithmic-rate contributions. -/
theorem symbolDerivativeHom_apply (δ : R →+ R) (ell : Fin k → FlagExponent n →+ R)
    (logRate : Fin k → CoefficientArray n R) (a : CoefficientArray n R) :
    symbolDerivativeHom δ ell logRate a =
      coefficientMap δ a + ∑ i, logRate i * eulerHom (ell i) a := rfl

/-- The constructed full symbolic derivative satisfies the product rule. -/
theorem symbolDerivativeHom_mul (δ : R →+ R)
    (hδ : ∀ r s, δ (r * s) = δ r * s + r * δ s)
    (ell : Fin k → FlagExponent n →+ R) (logRate : Fin k → CoefficientArray n R)
    (a b : CoefficientArray n R) :
    symbolDerivativeHom δ ell logRate (a * b) =
      symbolDerivativeHom δ ell logRate a * b + a * symbolDerivativeHom δ ell logRate b := by
  simp only [symbolDerivativeHom_apply, coefficientMap_mul δ hδ, eulerHom_mul,
    mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  have hleft : (∑ i, logRate i * (eulerHom (ell i) a * b)) =
      ∑ i, (logRate i * eulerHom (ell i) a) * b := by
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl
  have hright : (∑ i, logRate i * (a * eulerHom (ell i) b)) =
      ∑ i, a * (logRate i * eulerHom (ell i) b) := by
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl
  rw [hleft, hright]
  abel

/-- The full monomial rule includes both the differentiated ordinary
coefficient and every exponent weight times its logarithmic-rate array. -/
theorem symbolDerivativeHom_single (δ : R →+ R) (ell : Fin k → FlagExponent n →+ R)
    (logRate : Fin k → CoefficientArray n R) (g : FlagExponent n) (r : R) :
    symbolDerivativeHom δ ell logRate (single g r) =
      single g (δ r) + single g r * ∑ i, constantHom n R (ell i g) * logRate i := by
  rw [symbolDerivativeHom_apply, coefficientMap_single, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [eulerHom_single]
  calc
    logRate i * single g (ell i g * r) =
        (single g r * constantHom n R (ell i g)) * logRate i := by
      rw [← single_zero_exponent, single_mul_single, add_zero, mul_comm r]
      exact mul_comm _ _
    _ = single g r * (constantHom n R (ell i g) * logRate i) := mul_assoc _ _ _

/-- The symbolic derivative of an already zero full array is zero. -/
theorem symbolDerivativeHom_eq_zero (δ : R →+ R) (ell : Fin k → FlagExponent n →+ R)
    (logRate : Fin k → CoefficientArray n R) {a : CoefficientArray n R} (ha : a = 0) :
    symbolDerivativeHom δ ell logRate a = 0 := by
  rw [ha, map_zero]

end EulerMaps

end CoefficientArray

/-- Each coordinate of a lexicographic exponent vector is an additive
real weight; its position in the ordered flag is retained. -/
def FlagExponent.coordinateHom : {n : ℕ} → Fin n → FlagExponent n →+ ℝ
  | 0, i => Fin.elim0 i
  | _ + 1, i => Fin.cases
      { toFun := fun g => (ofLex g).1
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
      (fun j => (coordinateHom j).comp
        { toFun := fun g => (ofLex g).2
          map_zero' := rfl
          map_add' := fun _ _ => rfl }) i

@[simp]
theorem FlagExponent.coordinateHom_zero (g : FlagExponent (n + 1)) :
    coordinateHom (0 : Fin (n + 1)) g = (ofLex g).1 := rfl

@[simp]
theorem FlagExponent.coordinateHom_succ (i : Fin n) (g : FlagExponent (n + 1)) :
    coordinateHom i.succ g = coordinateHom i (ofLex g).2 := rfl

variable {Context : Type v} {c : OrdinaryChart Context}

namespace ChartGerm

/-- Real exponent coordinates as ordinary constant germs in the tagged chart. -/
def exponentWeight (i : Fin n) : FlagExponent n →+ ChartGerm c :=
  (constantHom c).toAddMonoidHom.comp (FlagExponent.coordinateHom i)

@[simp]
theorem exponentWeight_apply (i : Fin n) (g : FlagExponent n) :
    exponentWeight (c := c) i g = constantHom c (FlagExponent.coordinateHom i g) := rfl

end ChartGerm

namespace TaggedDerivative

/-- A symbolic derivative retains the ambient chart of its ordinary
coefficient derivative and of all its logarithmic-rate arrays. -/
def arrayHom (D : TaggedDerivative Context) (logRate : Fin n → CoefficientArray n (ChartGerm D.chart)) :
    CoefficientArray n (ChartGerm D.chart) →+ CoefficientArray n (ChartGerm D.chart) :=
  CoefficientArray.symbolDerivativeHom (ChartGerm.coordinateDerivativeHom D.slot)
    ChartGerm.exponentWeight logRate

/-- The actual ambient coefficient derivative and the formal exponent
contributions together obey the full array Leibniz rule. -/
theorem arrayHom_mul (D : TaggedDerivative Context)
    (logRate : Fin n → CoefficientArray n (ChartGerm D.chart))
    (a b : CoefficientArray n (ChartGerm D.chart)) :
    D.arrayHom logRate (a * b) = D.arrayHom logRate a * b + a * D.arrayHom logRate b :=
  CoefficientArray.symbolDerivativeHom_mul _ (ChartGerm.coordinateDerivative_mul D.slot) _ _ _ _

/-- Formal differentiation of one full monomial, with chart-tagged
ordinary coefficient derivative and actual logarithmic-rate arrays. -/
theorem arrayHom_single (D : TaggedDerivative Context)
    (logRate : Fin n → CoefficientArray n (ChartGerm D.chart))
    (g : FlagExponent n) (f : ChartGerm D.chart) :
    D.arrayHom logRate (CoefficientArray.single g f) =
      CoefficientArray.single g (D.apply f) + CoefficientArray.single g f *
        ∑ i, CoefficientArray.constantHom n (ChartGerm D.chart)
          (ChartGerm.constantHom D.chart (FlagExponent.coordinateHom i g)) * logRate i :=
  CoefficientArray.symbolDerivativeHom_single _ _ _ _ _

/-- An ambient symbolic derivative preserves an established zero identity. -/
theorem arrayHom_eq_zero (D : TaggedDerivative Context)
    (logRate : Fin n → CoefficientArray n (ChartGerm D.chart))
    {a : CoefficientArray n (ChartGerm D.chart)} (ha : a = 0) : D.arrayHom logRate a = 0 := by
  rw [ha, map_zero]

end TaggedDerivative

#print axioms CoefficientArray.coefficientMap
#print axioms CoefficientArray.support_coefficientMap_subset
#print axioms CoefficientArray.coefficientMap_mul
#print axioms CoefficientArray.eulerHom
#print axioms CoefficientArray.eulerHom_mul
#print axioms CoefficientArray.eulerHom_constant
#print axioms CoefficientArray.symbolDerivativeHom
#print axioms CoefficientArray.symbolDerivativeHom_mul
#print axioms CoefficientArray.symbolDerivativeHom_single
#print axioms CoefficientArray.symbolDerivativeHom_eq_zero
#print axioms FlagExponent.coordinateHom
#print axioms TaggedDerivative.arrayHom_mul
#print axioms TaggedDerivative.arrayHom_single
#print axioms TaggedDerivative.arrayHom_eq_zero

end Hilbert16.Retest
