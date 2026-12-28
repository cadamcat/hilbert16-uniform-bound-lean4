import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RemainderComposition
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RemainderGrowth
import Hilbert16.Blueprint.Controls
/-! # The finite Taylor depth for all requested independent derivatives -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Metric Hilbert16.Blueprint Hilbert16.AnalyticOperations.ArgumentTaylor
open scoped ContDiff

variable {s : ℕ} {f : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)}
  {y : ComplexSpace s} {ρ : ℝ}

/-- Select the Taylor depth from the gap and derivative losses.
A prescribed minimum can also cover the positive child gaps.
The derivative bound enters only the common far threshold. Source: `04-calculus.tex:632–652`. -/
theorem taylor_precision (minimum : ℕ) (op : IsOpen U) (hol : AnalyticOnNhd ℂ f U)
    (ball : closedBall y ρ ⊆ U) {c : ℝ} (pos : 0 < c) {L : ℝ} (growth : 0 ≤ L) (budget : ℝ) (r : ℕ) :
    ∃ N : ℕ, max minimum r < N ∧ ∃ threshold : ℝ, 0 ≤ threshold ∧
    ∀ T : ℝ, threshold ≤ T → ∀ {d : ℕ} (g : ComplexSpace d → ComplexSpace (s+s))
      (S : Set (ComplexSpace d)) (x : ComplexSpace d), IsOpen S → x ∈ S →
      ContDiffOn ℝ (r : ℕ∞ω) g S → MapsTo g S (room U) →
      (∀ i : ℕ, 1 ≤ i → i ≤ r → ‖iteratedFDeriv ℝ i g x‖ ≤ Real.exp (L * T) ^ i) →
      ‖increment (g x)‖ ≤ Real.exp (-c * T) →
      dist (base (g x)) y + 3 * ‖increment (g x)‖ < ρ →
      ∀ a : ℕ, a ≤ r → ‖iteratedFDeriv ℝ a (remainder N f ∘ g) x‖ ≤ Real.exp (-budget * T) := by
  have bound (N : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closedBall y ρ,
      ‖iteratedFDeriv ℂ N f z‖ ≤ M := by
    have cont : ContinuousOn (iteratedFDeriv ℂ N f) (closedBall y ρ) :=
      (hol.iteratedFDeriv N).continuousOn.mono ball
    obtain ⟨M,high⟩ := (isCompact_closedBall y ρ).exists_bound_of_continuousOn cont
    exact ⟨max M 0,le_max_right _ _,fun z hz => (high z hz).trans (le_max_left _ _)⟩
  choose M nn high using bound
  let term (N a : ℕ) := (a.factorial : ℝ) *
    (M N * 2 ^ N * (2 * ((a : ℝ) + 1)) ^ a / ((N-1).factorial : ℝ))
  have tn (N a) : 0 ≤ term N a := by
    have := nn N
    unfold term
    positivity
  let K (N : ℕ) := ∑ a ∈ Finset.range (r+1), term N a
  have kn (N) : 0 ≤ K N := Finset.sum_nonneg fun a _ => tn N a
  obtain ⟨N,lt,T₀,hT₀,decay⟩ := exists_eventual_power_decay pos L budget (max minimum r) K kn
  refine ⟨N,lt,T₀,hT₀,?_⟩
  intro T hT d g S x openS mem smooth maps derivatives small margin a size
  have neg : -c * T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pos.le) (hT₀.trans hT)
  have fine := small.trans (Real.exp_le_one_iff.mpr neg)
  have degree := size.trans (le_max_right minimum r)
  have derivs := fun i hi ile => derivatives i hi (le_trans ile size)
  apply (norm_iteratedFDeriv_remainder_comp N a (degree.trans_lt lt) op openS hol ball (high N) (nn N)
    (smooth.of_le (by exact_mod_cast size)) maps mem derivs fine margin).trans
  rw [← mul_assoc (a.factorial : ℝ)]
  apply le_trans _ (decay T hT _ (norm_nonneg _) small)
  have coeff : term N a ≤ K N :=
    Finset.single_le_sum (f := term N) (fun i _ => tn N i) (Finset.mem_range.mpr (by omega))
  have pow := pow_le_pow_of_le_one (norm_nonneg _) fine (Nat.sub_le_sub_left degree N)
  have exp := pow_le_pow_right₀ (Real.one_le_exp (mul_nonneg growth (hT₀.trans hT))) degree
  exact mul_le_mul (mul_le_mul coeff pow (by positivity) (kn N)) exp (by positivity)
    (mul_nonneg (kn N) (by positivity))

#print axioms taylor_precision

end Hilbert16.CleanRoom.Calculation
