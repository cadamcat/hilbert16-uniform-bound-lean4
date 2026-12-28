import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.Blueprint.Controls
/-! # The constant inner factor -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- A finite sum of indicator-weighted powers: the sum of `[k = 0] x ^ k` over `k < N` is `1` for `N ≥ 1`. -/
private lemma sum_ite_zero_pow (x : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range N, (if k = 0 then (1 : ℂ) else 0) * x ^ k = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp

/-- The constant `1` has an inner factor.
Proof sketch: `inner := 1`, `innerFormal k := if k = 0 then 1 else 0`, `innerInfinite α := if α = 0 then 1 else 0`,
`formalRadius := 4 r + 1`, `gevrey := 1`; analyticity of constants (`analyticOnNhd_const`); `inner_anchor` with difference `0`
(`A = c = P = 1`); `inner_formal`, `infinite_formal`: the sums are `1` once `J ≥ 1`, and for `J = 0` the window forces
`‖q‖ ≤ 0`, impossible on the inner room (`θ₀ < re q`, `0 ≤ θ₀`... use `‖q‖ ≥ re q > θ₀ ≥ 1`); `iteratedDeriv α` of a constant is
`0` for `α ≥ 1`; `inner_infinite`: the sum is `1` for `N ≥ 1`, and for `N = 0` the bound is `1 ≤ C (1 + 1)` (`‖z‖^0 = 1`).
The link has difference `0`. Source: `06-additive.tex:1162–1196`. -/
theorem exists_slowChargeInner_one {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (hr : 0 < r) (hθ₀ : 1 ≤ θ₀) :
    ∃ I : SlowChargeInner d r θ₀ α₀ room upper, SlowChargeInnerLink s₀ I (fun _ _ _ _ => (1 : ℂ)) := by
  refine ⟨{ inner := fun _ _ _ _ => 1
            innerFormal := fun k _ _ => if k = 0 then 1 else 0
            innerInfinite := fun α _ _ => if α = 0 then 1 else 0
            formalRadius := 4 * r + 1
            formalRadius_gt := by linarith
            gevrey := 1
            one_le_gevrey := le_rfl
            inner_analytic := fun _ => analyticOnNhd_const
            inner_bound := ?_
            inner_anchor := ?_
            innerFormal_analytic := fun _ => analyticOnNhd_const
            innerFormal_bound := ?_
            inner_formal := ?_
            innerInfinite_analytic := fun _ => analyticOnNhd_const
            innerInfinite_bound := ?_
            inner_infinite := ?_
            infinite_formal := ?_ }, ?_⟩
  · intro R q z w _ _ _ _ _
    simp
  · refine ⟨1, 1, 1, one_pos, one_pos, one_pos, ?_⟩
    intro R R' q z w hR
    intros
    have hR1 : (0 : ℝ) < 1 + R := by linarith
    simp only [sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg hR1.le _)) (Real.exp_pos _).le
  · intro k z w _ _
    by_cases hk : k = 0 <;> simp [hk]
  · refine ⟨1, one_pos, fun proportion hp _ => ⟨1, 1, one_pos, one_pos, fun R q z w _ _ _ _ _ J h1 h2 => ?_⟩⟩
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · rw [Nat.cast_zero, mul_zero] at h1
      have hq : ‖q‖ ≤ 0 := by nlinarith [norm_nonneg q]
      have hexp : 1 ≤ Real.exp (-(1 * ‖q‖)) := Real.one_le_exp (by linarith)
      rw [Finset.sum_range_zero, sub_zero, norm_one]
      linarith
    · rw [sum_ite_zero_pow _ hJ, sub_self, norm_zero]
      positivity
  · intro α
    refine ⟨1, fun q w _ _ => ?_⟩
    by_cases hα : α = 0 <;> simp [hα]
  · intro N
    refine ⟨1, one_pos, fun R q z w _ hqR _ _ _ => ?_⟩
    have hR : 0 < R := by linarith [norm_nonneg q]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Finset.sum_range_zero, sub_zero, norm_one, pow_zero]
      norm_num
    · rw [sum_ite_zero_pow z hN, sub_self, norm_zero]
      have h1 := pow_nonneg (norm_nonneg z) N
      have h2 := pow_nonneg (inv_nonneg.mpr hR.le) N
      linarith
  · intro α
    refine ⟨1, one_pos, fun proportion hp _ => ⟨1, 1, one_pos, one_pos, fun q w _ _ J h1 h2 => ?_⟩⟩
    by_cases hα : α = 0
    · subst hα
      simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, ite_true]
      rcases Nat.eq_zero_or_pos J with rfl | hJ
      · rw [Nat.cast_zero, mul_zero] at h1
        have hq : ‖q‖ ≤ 0 := by nlinarith [norm_nonneg q]
        have hexp : 1 ≤ Real.exp (-(1 * ‖q‖)) := Real.one_le_exp (by linarith)
        simp only [Finset.sum_range_zero, sub_zero, norm_one]
        linarith
      · rw [sum_ite_zero_pow _ hJ, sub_self, norm_zero]
        positivity
    · simp [iteratedDeriv_const, hα]
      positivity
  · refine ⟨0, 1, 1, one_pos, one_pos, ?_⟩
    intros
    simp only [sub_self, norm_zero]
    positivity

end Hilbert16.AdditiveA
