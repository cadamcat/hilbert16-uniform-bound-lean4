import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
/-! # Selecting prepared data with the common clock and argument tuple -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {a N K : ℕ} {C : Set (Space (a + 1))}
    {f : Fin N → Space (a + 1) → ℝ}

/-- Selecting data preserves every argument, the center and clock side.
Only the datum coefficients, powers and units are selected.
Source: 09-subdivision.tex:78–105,433–470. -/
def PreparedFamily.selectData (Q : PreparedFamily C f) (s : Fin K → Fin N)
    (g : Fin K → Space (a + 1) → ℝ) (hg : ∀ k, f (s k) = g k) : PreparedFamily C g where
  center := Q.center
  centerDefinable := Q.centerDefinable
  centerAnalytic := Q.centerAnalytic
  side := Q.side
  sideSign := Q.sideSign
  centerSign := Q.centerSign
  centerClose := Q.centerClose
  coefficient k := Q.coefficient (s k)
  coefficientDefinable k := Q.coefficientDefinable (s k)
  coefficientAnalytic k := Q.coefficientAnalytic (s k)
  coefficientZero k := Q.coefficientZero (s k)
  exponent k := Q.exponent (s k)
  argumentCount := Q.argumentCount
  argumentCoefficient := Q.argumentCoefficient
  argumentDefinable := Q.argumentDefinable
  argumentAnalytic := Q.argumentAnalytic
  argumentExponent := Q.argumentExponent
  unit k := Q.unit (s k)
  unitNeighborhood := by
    obtain ⟨W, hW, hcube, hu⟩ := Q.unitNeighborhood
    exact ⟨W, hW, hcube, fun k => hu (s k)⟩
  boundedArguments := Q.boundedArguments
  representation k z hz := by
    rw [← hg k]
    exact Q.representation (s k) z hz

/-- Every selected unit retains the same complex domain and common
reciprocal bound as the original full preparation. -/
def RealComplexStrongUnits.select {n : ℕ} {U : Fin N → Space n → ℝ}
    (E : RealComplexStrongUnits U) (s : Fin K → Fin N) :
    RealComplexStrongUnits (fun k => U (s k)) where
  domain := E.domain
  domain_open := E.domain_open
  cube := E.cube
  value k := E.value (s k)
  analytic k := E.analytic (s k)
  nonzero k := E.nonzero (s k)
  real_eq k := E.real_eq (s k)
  bound := E.bound
  bound_one := E.bound_one
  bounded k := E.bounded (s k)
  all_real_eq k := E.all_real_eq (s k)

end Hilbert16.ScalarSubdivision
