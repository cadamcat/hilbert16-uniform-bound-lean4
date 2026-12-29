import Hilbert16.AdditiveA.TerminalArray
/-!
# Shift monomials of late exponents are late
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `flagMonomial m v = CoefficientArray.monomial (exponentOfCoordinates m v)` is
`single _ 1`, supported on `exponentOfCoordinates m v`, whose coordinates are `v`
(`exponentCoordinates_ofCoordinates`). -/
/-- The shift monomial of an exponent vanishing at the nodes up to `i` is late after `i`. -/
theorem ArrayLate.flagMonomial {i : Fin m} {v : Space m} (hv : ∀ j, j ≤ i → v j = 0) :
    ArrayLate i (OneRateLayers.flagMonomial m (b := b) v) := by
  intro ν hν j hj
  have hmem : ν ∈ ({exponentOfCoordinates m v} : Set (FlagExponent m)) := by
    have hsubset := CoefficientArray.support_single_subset
      (exponentOfCoordinates m v) (1 : ComplexOrdinaryGerm b)
    apply hsubset
    simpa [OneRateLayers.flagMonomial, CoefficientArray.monomial] using hν
  have hνeq : ν = exponentOfCoordinates m v := hmem
  rw [hνeq, exponentCoordinates_ofCoordinates]
  exact hv j hj

end Hilbert16.AdditiveA
