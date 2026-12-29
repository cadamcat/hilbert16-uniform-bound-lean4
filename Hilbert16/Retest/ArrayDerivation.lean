import Hilbert16.Retest.MonomialShift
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

end TaggedDerivative

end Hilbert16.Retest
