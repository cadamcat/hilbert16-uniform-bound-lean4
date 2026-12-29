import Hilbert16.Retest.IncrementAlphabet
import Hilbert16.Retest.HomogeneousTaylor
/-!
# Finite homogeneous replay under analytic extraction

A requested output coefficient bounds every source Taylor word called by
its actual finite collision fiber. Thus the full source germ evaluation
can be replaced by one finite homogeneous polynomial before extraction.
The polynomial image is computed using the proved ring-map laws and the
actual ordinary-chart composition of its ambient derivative coefficients.
-/

noncomputable section

open scoped BigOperators Pointwise

namespace Hilbert16.Retest

universe u

variable {Context : Type u} {b c d : OrdinaryChart Context} {n : ℕ}

namespace OrdinaryChartMap

/-- Scalar constant germs acquire no nonconstant Taylor coefficients. -/
@[simp]
theorem taylorGermRingHom_constant (ψ : OrdinaryChartMap b c)
    (Δ : PositiveChartIncrements n b c) (r : ℝ) :
    ψ.taylorGermRingHom Δ (ChartGerm.constantHom c r) =
      CoefficientArray.constantHom n (ChartGerm b) (ChartGerm.constantHom b r) := by
  classical
  apply CoefficientArray.ext
  funext g
  by_cases hg : g = 0
  · subst g
    simp
  · rw [taylorGermRingHom_coeff, CoefficientArray.coeff_constantHom, ite_eq_right hg]
    apply Finset.sum_eq_zero
    intro word hw
    have hw' : word ∈ coefficientWords Δ.support g := by simpa using hw
    have hne : word ≠ [] := by
      intro heq
      exact hg (by simpa [heq] using hw'.2.symm)
    rw [taylorJet_constant, ite_eq_right hne]

/-- The reciprocal factorial is the same actual scalar constant after
Taylor evaluation, with its real division performed before germ embedding. -/
@[simp]
theorem taylorGermRingHom_normalization (ψ : OrdinaryChartMap b c)
    (Δ : PositiveChartIncrements n b c) (k : ℕ) :
    ψ.taylorGermRingHom Δ (ChartGerm.taylorNormalization c k) =
      CoefficientArray.constantHom n (ChartGerm b) (ChartGerm.taylorNormalization b k) :=
  ψ.taylorGermRingHom_constant Δ _

end OrdinaryChartMap

end Hilbert16.Retest
