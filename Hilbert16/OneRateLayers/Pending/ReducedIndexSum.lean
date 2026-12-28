import Hilbert16.OneRateLayers.TripleCoefficients
/-!
# Regrouping a reduced Taylor polynomial by charge
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem reducedIndexSet_monomial (P q h : ℂ) (α : Fin 3 → ℕ) :
    ∏ i, (![P, q * P, h] : ComplexSpace 3) i ^ α i =
      P ^ (α 0 + α 1) * q ^ (α 1) * h ^ (α 2) := by
  rw [Fin.prod_univ_three]
  change P ^ α 0 * (q * P) ^ α 1 * h ^ α 2 = _
  calc
    P ^ α 0 * (q * P) ^ α 1 * h ^ α 2 =
        P ^ α 0 * P ^ α 1 * q ^ α 1 * h ^ α 2 := by rw [mul_pow]; ring
    _ = P ^ (α 0 + α 1) * q ^ α 1 * h ^ α 2 := by rw [← pow_add]

/- Proof sketch. Membership: `α ∈ reducedIndexSet K J ↔ α 0 + α 1 ≤ K ∧ α 2 < J` (the range bound `K + J + 1` is automatic). Biject `reducedIndexSet K J` with the sigma set `{(k, l, j) | k ≤ K, l ≤ k, j < J}` by `α ↦ (α 0 + α 1, α 1, α 2)`, inverse `(k, l, j) ↦ ![k - l, l, j]` (`Finset.sum_bij'` or `Finset.sum_sigma'`). `Fin.prod_univ_three` and `P ^ (k - l) * (q * P) ^ l = P ^ k * q ^ l` (`pow_add`, `mul_pow`, `Nat.sub_add_cancel`); then distribute with `Finset.mul_sum`. -/
/-- The reduced Taylor polynomial in the layer exponential, the clock-weighted layer exponential and the inverse clock, evaluated on the line `(P, q P, h)`, is the finite charge sum with outside clock degree at most the charge. -/
theorem reducedIndexSet_sum (c : ℕ → ℕ → ℕ → ℂ) (P q h : ℂ) (K J : ℕ) :
    ∑ α ∈ reducedIndexSet K J, c (α 0 + α 1) (α 1) (α 2) *
        ∏ i, (![P, q * P, h] : ComplexSpace 3) i ^ α i =
      ∑ k ∈ Finset.range (K + 1), P ^ k * ∑ l ∈ Finset.range (k + 1), q ^ l *
        ∑ j ∈ Finset.range J, c k l j * h ^ j := by
  classical
  let T : Finset (Σ k : ℕ, Σ l : ℕ, ℕ) :=
    (Finset.range (K + 1)).sigma fun k =>
      (Finset.range (k + 1)).sigma fun _ => Finset.range J
  let F (t : Σ k : ℕ, Σ l : ℕ, ℕ) : ℂ :=
    P ^ t.1 * (q ^ t.2.1 * (c t.1 t.2.1 t.2.2 * h ^ t.2.2))
  have hsource :
      (∑ α ∈ reducedIndexSet K J,
          c (α 0 + α 1) (α 1) (α 2) *
            ∏ i, (![P, q * P, h] : ComplexSpace 3) i ^ α i) =
        ∑ t ∈ T, F t := by
    apply Finset.sum_bij (fun α _ => ⟨α 0 + α 1, ⟨α 1, α 2⟩⟩)
    · intro α hα
      rcases Finset.mem_filter.mp hα with ⟨_, hpred⟩
      rcases hpred with ⟨hk, hj⟩
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), ?_⟩
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_left (α 1) (α 0))), ?_⟩
      exact Finset.mem_range.mpr hj
    · intro α hα β hβ hab
      have hk : α 0 + α 1 = β 0 + β 1 := congrArg Sigma.fst hab
      have hl : α 1 = β 1 := congrArg (fun t : Σ k : ℕ, Σ l : ℕ, ℕ => t.2.1) hab
      have hj : α 2 = β 2 := congrArg (fun t : Σ k : ℕ, Σ l : ℕ, ℕ => t.2.2) hab
      funext i
      fin_cases i
      · change α 0 = β 0
        omega
      · change α 1 = β 1
        exact hl
      · change α 2 = β 2
        exact hj
    · intro t ht
      rcases Finset.mem_sigma.mp ht with ⟨hk, hrest⟩
      rcases Finset.mem_sigma.mp hrest with ⟨hl, hj⟩
      rcases t with ⟨k, ⟨l, j⟩⟩
      have hk' : k ≤ K := by simpa [Finset.mem_range] using hk
      have hl' : l ≤ k := by simpa [Finset.mem_range] using hl
      have hj' : j < J := by simpa [Finset.mem_range] using hj
      refine ⟨![k - l, l, j], ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        constructor
        · rw [Fintype.mem_piFinset]
          intro i
          fin_cases i <;> simp only [Finset.mem_range] <;> simp <;> omega
        · change (k - l) + l ≤ K ∧ j < J
          exact ⟨by omega, hj'⟩
      · simp [Nat.sub_add_cancel hl']
    · intro α hα
      dsimp [F]
      rw [reducedIndexSet_monomial]
      ring
  have hrhs :
      (∑ k ∈ Finset.range (K + 1), P ^ k *
          ∑ l ∈ Finset.range (k + 1), q ^ l *
            ∑ j ∈ Finset.range J, c k l j * h ^ j) =
        ∑ t ∈ T, F t := by
    unfold F
    simp_rw [Finset.mul_sum]
    calc
      _ = ∑ k ∈ Finset.range (K + 1),
            ∑ p ∈ (Finset.range (k + 1)).sigma (fun _ => Finset.range J),
              P ^ k * (q ^ p.1 * (c k p.1 p.2 * h ^ p.2)) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.sum_sigma']
      _ = ∑ t ∈ T,
            P ^ t.1 * (q ^ t.2.1 * (c t.1 t.2.1 t.2.2 * h ^ t.2.2)) := by
        rw [Finset.sum_sigma']
  exact hsource.trans hrhs.symm

end Hilbert16.OneRateLayers
