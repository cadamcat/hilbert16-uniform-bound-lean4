import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# Coefficients of an embedded constant at exponent coordinates
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n : ℕ} {b : Space n}

/- Proof sketch. `CoefficientArray.coeff_constantHom` (Retest/TaylorGerm.lean) and `exponentOfCoordinates m ν = 0 ↔ ν = 0`: injectivity of `exponentCoordinateEquiv m` (Blueprint/ExponentCoordinates.lean) with `exponentOfCoordinates_zero`. -/
/-- An embedded ordinary constant has coefficient `c` at the zero exponent tuple and zero elsewhere. -/
theorem constantHom_coeff_exponent (c : ComplexOrdinaryGerm b) (ν : Space m) :
    (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) c).coeff
      (exponentOfCoordinates m ν) = if ν = 0 then c else 0 := by
  rw [Retest.CoefficientArray.coeff_constantHom]
  by_cases hν : ν = 0
  · subst ν
    simp [exponentOfCoordinates_zero]
  · have h_exp : exponentOfCoordinates m ν ≠ 0 := by
      intro h_exp
      have h_eq : (exponentCoordinateEquiv m) ν = (exponentCoordinateEquiv m) 0 := by
        change exponentOfCoordinates m ν = exponentOfCoordinates m 0
        rw [h_exp, exponentOfCoordinates_zero]
      apply hν
      exact (exponentCoordinateEquiv m).injective h_eq
    simp [hν, h_exp]

end Hilbert16.OneRateLayers
