import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.RegularSubdivision.Box.BoxRecursion
/-! # Selecting the first large state jet -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

/-- Any thresholds with total less than one detect a first large jet.
All preceding jets are strictly below their own thresholds.
Source: 09-subdivision.tex:355–363. -/
theorem exists_first_large_jet_reg {m : ℕ} {L : ℝ} (ε v : ℕ → ℝ)
    (hL : 0 < L) (hε : ∑ j ∈ Finset.range (m + 1), ε j < 1)
    (hjets : L ≤ ∑ j ∈ Finset.range (m + 1), v j) :
    ∃ i : ℕ, i ≤ m ∧ ε i * L ≤ v i ∧ ∀ j < i, v j < ε j * L := by
  have hex : ∃ i : ℕ, i ≤ m ∧ ε i * L ≤ v i := by
    by_contra hn
    push Not at hn
    have hsum : ∑ j ∈ Finset.range (m + 1), v j <
        ∑ j ∈ Finset.range (m + 1), ε j * L := by
      apply Finset.sum_lt_sum
      · intro j hj
        exact (hn j (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj)).le
      · exact ⟨0, by simp, hn 0 (Nat.zero_le _)⟩
    rw [← Finset.sum_mul] at hsum
    nlinarith
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro j hj
  by_contra! h
  exact (not_le_of_gt hj) (Nat.find_min' hex ⟨hj.le.trans (Nat.find_spec hex).1, h⟩)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

end Hilbert16.ScalarSubdivision
