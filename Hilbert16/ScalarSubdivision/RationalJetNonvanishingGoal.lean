import Hilbert16.Blueprint.Subdivision.ScalarForms
/-! # Finite-jet nonvanishing for nonzero rational functions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

/-- A numerator of bounded degree cannot have all its rational-function
jets through that degree vanish at a point with nonzero denominator.
Source: 09-subdivision.tex:331–336. -/
def RationalJetNonvanishingStatement : Prop :=
  ∀ (N : ℕ) (P Q : Polynomial ℂ) (z : ℂ), P.natDegree ≤ N → P ≠ 0 → Q.eval z ≠ 0 →
    ∃ k ∈ Finset.range (N + 1), iteratedDeriv k (fun w => P.eval w / Q.eval w) z ≠ 0

end Hilbert16.ScalarSubdivision
