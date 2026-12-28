import Mathlib.Analysis.Analytic.ChangeOrigin
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
/-! # Independent rational corrections from polynomial coefficient ratios -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- Slots for a selected numerator monomial, a denominator constant,
the positive normalization scale and the old Euler clock. The remaining
polynomial coefficients give independent correction profiles.
Source: 09-subdivision.tex:326–340,407–419,467–477. -/
structure CoefficientRationalData (s N q : ℕ) where
  amplitude : Fin s
  leading : Fin s
  denominatorConstant : Fin s
  oldClock : Fin s
  numerator : Fin N → Fin s
  denominator : Fin q → Fin s

def coefficientRationalFormula {K : Type*} [Field K] {s N q : ℕ}
    (C : CoefficientRationalData s N q) (U : Fin s → K) (X : Fin N → K) (D : Fin q → K) : K :=
  (U C.amplitude * U C.leading / U C.denominatorConstant / U C.oldClock) *
    (1 + ∑ k, X k * (U (C.numerator k) / U C.leading)) /
      (1 + ∑ k, D k * (U (C.denominator k) / U C.denominatorConstant))

theorem coefficientRationalFormula_zero {K : Type*} [Field K] {s N q : ℕ}
    (C : CoefficientRationalData s N q) (U : Fin s → K) :
    coefficientRationalFormula C U 0 0 =
      U C.amplitude * U C.leading / U C.denominatorConstant / U C.oldClock := by
  simp [coefficientRationalFormula]

theorem coefficientRationalFormula_map {K L : Type*} [Field K] [Field L] {s N q : ℕ}
    (φ : K →+* L) (C : CoefficientRationalData s N q)
    (U : Fin s → K) (X : Fin N → K) (D : Fin q → K) :
    φ (coefficientRationalFormula C U X D) =
      coefficientRationalFormula C (fun k => φ (U k)) (fun k => φ (X k)) (fun k => φ (D k)) := by
  simp only [coefficientRationalFormula, map_mul, map_div₀, map_add, map_one, map_sum]

def coefficientUnitArguments {K : Type*} {n N q : ℕ} (z : Fin (n + (N + q)) → K) : Fin n → K :=
  fun k => z (Fin.castAdd (N + q) k)

def coefficientNumeratorArguments {K : Type*} {n N q : ℕ} (z : Fin (n + (N + q)) → K) : Fin N → K :=
  fun k => z (Fin.natAdd n (Fin.castAdd q k))

def coefficientDenominatorArguments {K : Type*} {n N q : ℕ} (z : Fin (n + (N + q)) → K) : Fin q → K :=
  fun k => z (Fin.natAdd n (Fin.natAdd N k))

def coefficientRationalFunction {s n N q : ℕ} {U : Fin s → Space n → ℝ}
    (E : RealComplexStrongUnits U) (C : CoefficientRationalData s N q)
    (z : ComplexSpace (n + (N + q))) : ℂ :=
  coefficientRationalFormula C (fun k => E.value k (coefficientUnitArguments z))
    (coefficientNumeratorArguments z) (coefficientDenominatorArguments z)

theorem coefficientRationalFunction_real {s n N q : ℕ} {U : Fin s → Space n → ℝ}
    (E : RealComplexStrongUnits U) (C : CoefficientRationalData s N q)
    (x : Space (n + (N + q))) (hY : complexify (coefficientUnitArguments x) ∈ E.domain) :
    coefficientRationalFunction E C (complexify x) =
      (coefficientRationalFormula C (fun k => U k (coefficientUnitArguments x))
        (coefficientNumeratorArguments x) (coefficientDenominatorArguments x) : ℝ) := by
  have hargs : coefficientUnitArguments (complexify x) = complexify (coefficientUnitArguments x) := rfl
  unfold coefficientRationalFunction
  simp_rw [hargs, E.all_real_eq _ _ hY]
  exact (coefficientRationalFormula_map Complex.ofRealHom C
    (fun k => U k (coefficientUnitArguments x))
    (coefficientNumeratorArguments x) (coefficientDenominatorArguments x)).symm

#print axioms coefficientRationalFormula_map
#print axioms coefficientRationalFunction_real

end Hilbert16.ScalarSubdivision
