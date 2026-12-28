import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Values
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # Coefficient facts of the ordinary coordinate tree -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- The exponent coordinates of a tuple vanish only at the zero tuple. -/
private lemma exponentOfCoordinates_eq_zero_iff (m : ℕ) (ν : Space m) :
    exponentOfCoordinates m ν = 0 ↔ ν = 0 := by
  constructor
  · intro h
    have h' : exponentOfCoordinates m ν = exponentOfCoordinates m (0 : Space m) := by
      rw [exponentOfCoordinates_zero]
      exact h
    exact (exponentCoordinateEquiv m).injective h'
  · rintro rfl
    exact exponentOfCoordinates_zero m

/-- The terminal coefficient value of the coordinate at the zero exponent tuple
is the coordinate projection. -/
private lemma coordinateCoefficientValue_zero (n m : ℕ) (j : Fin n) :
    coordinateCoefficientValue (m := m) j (0 : Space m) =
      fun t : ComplexSpace n => t j := by
  funext w
  simp [coordinateCoefficientValue]

/-- Off the zero exponent tuple the terminal coefficient value is zero. -/
private lemma coordinateCoefficientValue_ne_zero (n m : ℕ) (j : Fin n) {ν : Space m}
    (hν : ν ≠ 0) :
    coordinateCoefficientValue (m := m) j ν = fun _ : ComplexSpace n => (0 : ℂ) := by
  funext w
  simp [coordinateCoefficientValue, hν]

/-- An embedded ordinary constant has coefficient `c` at the zero exponent
coordinates and zero at every other exponent tuple. -/
private lemma coeff_constantHom_exponent (n m : ℕ) {b : Space n}
    (c : ComplexOrdinaryGerm b) (ν : Space m) :
    (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) c).coeff
      (exponentOfCoordinates m ν) = if ν = 0 then c else 0 := by
  rw [Retest.CoefficientArray.coeff_constantHom]
  by_cases hν : ν = 0
  · rw [ite_eq_left ((exponentOfCoordinates_eq_zero_iff m ν).mpr hν), ite_eq_left hν]
  · rw [ite_eq_right (fun he => hν ((exponentOfCoordinates_eq_zero_iff m ν).mp he)),
      ite_eq_right hν]

/-- The constant array of the coordinate germ has coefficient zero off the
zero exponent tuple; the terminal coefficients are entire and represent the
array coefficients.
Source: 04-calculus.tex:210–285. -/
theorem coordinateTreeFacts (m n : ℕ) (b : Space n) (j : Fin n) :
    CoordinateTreeFacts m n b j := by
  classical
  refine
    { absent_leaf := ?_
      coefficient_analytic := ?_
      coefficient_germ := ?_ }
  · intro sign ν i hν
    have h0 : ν ≠ 0 := by
      intro h
      exact hν (by simp [h])
    change (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b)
      (coordinateGerm b j)).coeff (exponentOfCoordinates m ν) = 0
    rw [coeff_constantHom_exponent]
    exact ite_eq_right h0
  · intro ν
    by_cases hν : ν = 0
    · subst hν
      rw [coordinateCoefficientValue_zero n m j]
      exact (ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).analyticOnNhd Set.univ
    · rw [coordinateCoefficientValue_ne_zero n m j hν]
      exact analyticOnNhd_const
  · intro sign ν
    have hconst : (coordinateArray (m := m) b j sign).coeff
        (exponentOfCoordinates m ν) = if ν = 0 then coordinateGerm b j else 0 := by
      change (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b)
        (coordinateGerm b j)).coeff (exponentOfCoordinates m ν) = _
      exact coeff_constantHom_exponent n m (coordinateGerm b j) ν
    rw [hconst]
    by_cases hν : ν = 0
    · subst hν
      rw [ite_eq_left rfl, coordinateCoefficientValue_zero n m j]
      rfl
    · rw [ite_eq_right hν, coordinateCoefficientValue_ne_zero n m j hν]
      rfl

end Hilbert16.OrdinaryPacketPackages
