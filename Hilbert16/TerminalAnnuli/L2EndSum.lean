import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.TerminalAnnuli.L2Displacement
/-!
# End-sums of profile amplitudes are `O(ε)`

Each profile at an interval end is below `ε`, so each end-sum is below
`r ε`. Combined with the half-margin displacement wrapper, the normalized
displacement is `O(ε)`, uniformly in the passage length.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Finset Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- An end-sum of profile amplitudes is below `card • ε`. -/
theorem profile_end_sum_le {r : ℕ} (f : Fin r → ℝ) (s : Finset (Fin r))
    (ε : ℝ) (h : ∀ j, |f j| < ε) :
    ∑ j ∈ s, |f j| ≤ s.card * ε := by
  calc ∑ j ∈ s, |f j| ≤ ∑ _j ∈ s, ε := Finset.sum_le_sum (fun j _ => (h j).le)
    _ = s.card * ε := by simp [Finset.sum_const, nsmul_eq_mul]

/-- End-sums are below `r ε`. -/
theorem profile_end_sum_le_card {r : ℕ} (f : Fin r → ℝ) (s : Finset (Fin r))
    (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ j, |f j| < ε) :
    ∑ j ∈ s, |f j| ≤ r * ε := by
  have h1 := profile_end_sum_le f s ε h
  have h2 : (s.card : ℝ) ≤ r := by
    have := Finset.card_le_univ s
    simpa using this
  linarith [mul_le_mul_of_nonneg_right h2 hε]

#print axioms profile_end_sum_le
#print axioms profile_end_sum_le_card

end Hilbert16.TerminalAnnuli
