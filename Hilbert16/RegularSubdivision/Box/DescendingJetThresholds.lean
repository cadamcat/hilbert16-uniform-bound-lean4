import Hilbert16.RegularSubdivision.Box.JetSelection
/-! # Jet thresholds chosen from higher to lower orders -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

/-- Any positive response to a selected higher-jet margin can be met by
the next lower threshold. All lower thresholds are smaller still, while
the complete finite list has sum less than one.
Source: 09-subdivision.tex:355–363,566–573. -/
theorem exists_descending_jet_thresholds_reg (m : ℕ) (δ : ℕ → ℝ → ℝ)
    (hδ : ∀ i : ℕ, ∀ θ : ℝ, 0 < θ → 0 < δ i θ) :
    ∃ ε : ℕ → ℝ, (∀ i ≤ m, 0 < ε i) ∧
      (∑ i ∈ Finset.range (m + 1), ε i < 1) ∧
      ∀ i < m, ε i < ε (i + 1) ∧ ε i < δ (i + 1) (ε (i + 1) / 2) := by
  let cap : ℝ := 1 / (2 * (m + 1 : ℝ))
  have hcap : 0 < cap := by dsimp only [cap]; positivity
  let b : ℕ → ℝ := fun k => Nat.rec (cap / 2)
    (fun k t => min (t / 2) (min (cap / 2) (δ (m - k) (t / 2) / 2))) k
  have hbstep (k : ℕ) :
      b (k + 1) = min (b k / 2) (min (cap / 2) (δ (m - k) (b k / 2) / 2)) := rfl
  have hbpos : ∀ k, 0 < b k := by
    intro k
    induction k with
    | zero => exact half_pos hcap
    | succ k ih =>
      exact lt_min (half_pos ih) (lt_min (half_pos hcap) (half_pos (hδ _ _ (half_pos ih))))
  have hbcap (k : ℕ) : b k ≤ cap / 2 := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact (min_le_right _ _).trans (min_le_left _ _)
  let ε : ℕ → ℝ := fun i => b (m - i)
  refine ⟨ε, fun i _ => hbpos _, ?_, ?_⟩
  · have hsum := Finset.sum_le_sum (s := Finset.range (m + 1)) (fun i _ => hbcap (m - i))
    have hm : (m + 1 : ℝ) ≠ 0 := by positivity
    have heq : (m + 1 : ℝ) * (cap / 2) = 1 / 4 := by dsimp only [cap]; field_simp; norm_num
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
    exact hsum.trans_lt (by rw [heq]; norm_num)
  · intro i hi
    have heq : m - i = (m - (i + 1)) + 1 := by omega
    have hind : m - (m - (i + 1)) = i + 1 := by omega
    change b (m - i) < b (m - (i + 1)) ∧
      b (m - i) < δ (i + 1) (b (m - (i + 1)) / 2)
    simp only [heq, hbstep, hind]
    exact ⟨(min_le_left _ _).trans_lt (half_lt_self (hbpos _)),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
        (half_lt_self (hδ _ _ (half_pos (hbpos _))))⟩

#print axioms exists_descending_jet_thresholds_reg

end Hilbert16.ScalarSubdivision
