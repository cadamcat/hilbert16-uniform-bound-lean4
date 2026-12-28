import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # The radial weight of a jet word is at most linear in its length -/

noncomputable section

namespace Hilbert16.AdditiveA

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Induction on the word: `radialJetWeight` is the sum over the word of
`Fin.append (fun i => max (additiveSlowWeight S i) 0) (fun _ => 0)`; each term is in
`[0, |additiveSlowWeight S i|] ⊆ [0, profileWeightSum S]` (`Finset.single_le_sum`), and the
ordinary slots contribute `0` (`Fin.addCases`). Cast to `ℝ` with `push_cast`. -/
private def slotWeight (S : SlowProfileList) (p : ℕ) (i : Fin (S.count + 1 + p)) : ℚ :=
  Fin.append (fun i => max (additiveSlowWeight S i) 0) (fun _ : Fin p => 0) i

private theorem profileWeightSum_nonneg (S : SlowProfileList) : 0 ≤ profileWeightSum S := by
  unfold profileWeightSum
  exact Finset.sum_nonneg fun (i : Fin (S.count + 1)) _ => abs_nonneg (additiveSlowWeight S i : ℝ)

private theorem slotWeight_bounds (S : SlowProfileList) {p : ℕ} (i : Fin (S.count + 1 + p)) :
    0 ≤ (slotWeight S p i : ℝ) ∧ (slotWeight S p i : ℝ) ≤ profileWeightSum S := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · unfold slotWeight
    rw [Fin.append_left]
    push_cast
    refine ⟨le_max_right _ _, ?_⟩
    have h1 : max (additiveSlowWeight S a : ℝ) 0 ≤ |(additiveSlowWeight S a : ℝ)| :=
      max_le (le_abs_self _) (abs_nonneg _)
    have h2 : |(additiveSlowWeight S a : ℝ)| ≤ profileWeightSum S := by
      unfold profileWeightSum
      exact Finset.single_le_sum (f := fun j => |(additiveSlowWeight S j : ℝ)|)
        (fun (j : Fin (S.count + 1)) _ => abs_nonneg (additiveSlowWeight S j : ℝ))
        (Finset.mem_univ a)
    exact h1.trans h2
  · unfold slotWeight
    rw [Fin.append_right]
    push_cast
    exact ⟨le_rfl, profileWeightSum_nonneg S⟩

private theorem radialJetWeight_cons (S : SlowProfileList) {p : ℕ}
    (a : Fin (S.count + 1 + p)) (as : List (Fin (S.count + 1 + p))) :
    radialJetWeight S (a :: as) = slotWeight S p a + radialJetWeight S as := rfl

/-- The radial weight of a word is nonnegative and at most the total weight
sum times the length. -/
theorem radialJetWeight_bounds (S : SlowProfileList) {p : ℕ} (word : List (Fin (S.count + 1 + p))) :
    0 ≤ (radialJetWeight S word : ℝ) ∧
      (radialJetWeight S word : ℝ) ≤ profileWeightSum S * word.length := by
  induction word with
  | nil =>
    simp [radialJetWeight]
  | cons a as ih =>
    rw [radialJetWeight_cons]
    push_cast
    have h := slotWeight_bounds S (p := p) a
    refine ⟨by linarith [h.1, ih.1], ?_⟩
    have hlen : ((a :: as).length : ℝ) = (as.length : ℝ) + 1 := by
      change ((as.length + 1 : ℕ) : ℝ) = (as.length : ℝ) + 1
      push_cast
      rfl
    rw [hlen, mul_add, mul_one]
    linarith [h.2, ih.2]

end Hilbert16.AdditiveA
