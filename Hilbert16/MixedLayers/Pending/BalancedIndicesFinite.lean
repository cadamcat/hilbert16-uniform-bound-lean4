import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Finiteness of the balanced joint charge list
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma finite_box {k : ℕ} (bound : Fin k → ℕ) :
    {μ : Fin k → ℕ | ∀ i, μ i ≤ bound i}.Finite := by
  have : Finite {μ : Fin k → ℕ | ∀ i, μ i ≤ bound i} :=
    Finite.of_injective
      (fun ⟨μ, hμ⟩ i => (⟨μ i, Nat.lt_succ_of_le (hμ i)⟩ : Fin (bound i + 1)))
      (fun ⟨μ₁, h₁⟩ ⟨μ₂, h₂⟩ h => Subtype.ext (funext fun i => Fin.ext_iff.mp (congr_fun h i)))
  exact toFinite _

private lemma nat_le_of_rat_mul_lt {q : ℚ} (hq : 0 < q) {N n : ℕ} (h : q * (n : ℚ) < (N : ℚ)) :
    n ≤ N * q.den := by
  have hnum : 1 ≤ (q.num : ℚ) := by
    have : 0 < q.num := Rat.num_pos.mpr hq
    exact_mod_cast this
  have h2 : (n : ℚ) ≤ (q * (n : ℚ)) * (q.den : ℚ) := by
    calc
      (n : ℚ) = 1 * (n : ℚ) := by ring
      _ ≤ (q.num : ℚ) * (n : ℚ) := by nlinarith
      _ = (q * (q.den : ℚ)) * (n : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (q * (n : ℚ)) * (q.den : ℚ) := by ring
  have h3 : (q * (n : ℚ)) * (q.den : ℚ) ≤ (N : ℚ) * (q.den : ℚ) := by
    nlinarith
  have h4 : (n : ℚ) ≤ ((N * q.den : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast h4

private def mixedBound (S : MixedSpec) (N : ℕ) : Fin (S.left.count + S.right.count) → ℕ :=
  Fin.addCases
    (fun j => N * (S.left.intercept j).den)
    (fun j => N * (S.right.intercept j).den)

/- Proof sketch. In the damped model every intercept is a positive rational
(`S.damped_rates h`). Left charge `< N` bounds every left exponent by
`N / min intercept`; balance makes the right charge equal the left charge, so
it is `< N` too and bounds every right exponent likewise. Hence the set is
contained in the finite box `{μ | ∀ i, μ i ≤ B}` (`Set.Finite.subset` of
`Set.finite_le_nat`-style product finiteness, e.g. via `Fintype` on
`Fin _ → Fin (B + 1)`). -/
/-- The balanced nonzero joint charges below a cutoff form a finite set.
Source: `08-mixed.tex:771–800`. -/
theorem mixedBalancedIndices_finite (S : MixedSpec) (h : S.damped = true) (N : ℕ) :
    {μ : MixedFastIndex S | μ ≠ 0 ∧ mixedChartImbalance S μ = 0 ∧
      mixedChartLeftCharge S μ < N}.Finite := by
  obtain ⟨h_left_rates, h_right_rates⟩ := S.damped_rates h
  have h_sub : {μ : MixedFastIndex S | μ ≠ 0 ∧ mixedChartImbalance S μ = 0 ∧
      mixedChartLeftCharge S μ < N} ⊆ {μ : MixedFastIndex S | ∀ i, μ i ≤ mixedBound S N i} := by
    rintro μ ⟨-, h_imb, h_left⟩
    have h_right_eq : mixedChartRightCharge S μ = mixedChartLeftCharge S μ := sub_eq_zero.mp h_imb
    have h_right : mixedChartRightCharge S μ < (N : ℚ) := by rwa [h_right_eq]
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [mixedBound, Fin.addCases_left]
      have h_term_le : S.left.intercept j * (μ (Fin.castAdd S.right.count j) : ℚ) ≤ mixedChartLeftCharge S μ := by
        change S.left.intercept j * (μ (Fin.castAdd S.right.count j) : ℚ) ≤
          ∑ k, S.left.intercept k * (μ (Fin.castAdd S.right.count k) : ℚ)
        exact Finset.single_le_sum
          (fun k _ => mul_nonneg (le_of_lt (h_left_rates k).2.1) (Nat.cast_nonneg _))
          (Finset.mem_univ j)
      have h_term_lt : S.left.intercept j * (μ (Fin.castAdd S.right.count j) : ℚ) < (N : ℚ) :=
        lt_of_le_of_lt h_term_le h_left
      exact nat_le_of_rat_mul_lt (h_left_rates j).2.1 h_term_lt
    · simp only [mixedBound, Fin.addCases_right]
      have h_rterm_le : S.right.intercept j * (μ (Fin.natAdd S.left.count j) : ℚ) ≤ mixedChartRightCharge S μ := by
        change S.right.intercept j * (μ (Fin.natAdd S.left.count j) : ℚ) ≤
          ∑ k, S.right.intercept k * (μ (Fin.natAdd S.left.count k) : ℚ)
        exact Finset.single_le_sum
          (fun k _ => mul_nonneg (le_of_lt (h_right_rates k).2.1) (Nat.cast_nonneg _))
          (Finset.mem_univ j)
      have h_rterm_lt : S.right.intercept j * (μ (Fin.natAdd S.left.count j) : ℚ) < (N : ℚ) :=
        lt_of_le_of_lt h_rterm_le h_right
      exact nat_le_of_rat_mul_lt (h_right_rates j).2.1 h_rterm_lt
  exact (finite_box (mixedBound S N)).subset h_sub

end Hilbert16.MixedLayers
