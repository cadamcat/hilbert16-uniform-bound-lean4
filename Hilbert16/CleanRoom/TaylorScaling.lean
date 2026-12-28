import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Hilbert16.CleanRoom.Multiplicity
/-! # Scaling the ordinary Taylor polynomial at a derivative center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.VisibleCenter

open Filter Polynomial
open scoped Topology

/-- At the center the coefficient of degree one below the top
vanishes. Normalize each lower derivative by its own power of
the transverse scale. Source: `05-elimination.tex:733–743,766–790`. -/
theorem scaled_term {m i : ℕ} (hi : i ≤ m) (x h s : ℝ) :
    x * h ^ i / (i.factorial : ℝ) / s ^ m =
      (x / s ^ (m-i)) * (h/s) ^ i / (i.factorial : ℝ) := by
  rw [div_pow,div_mul_div_comm,← pow_add,Nat.sub_add_cancel hi,div_right_comm]

theorem scaled_sum {m : ℕ} (hm : 1 < m) (c : ℕ → ℝ)
    (gap : c (m-1) = 0) (h s : ℝ) :
    (∑ i ∈ Finset.range (m+1), c i * h ^ i / (i.factorial : ℝ)) / s ^ m =
      ∑ i ∈ Finset.range (m-1), (c i / s ^ (m-i)) * (h/s) ^ i / (i.factorial : ℝ)
        + c m * (h/s) ^ m / (m.factorial : ℝ) := by
  rw [Finset.sum_range_succ,add_div]
  have peel : (∑ i ∈ Finset.range m, c i * h ^ i / (i.factorial : ℝ)) =
      ∑ i ∈ Finset.range (m-1), c i * h ^ i / (i.factorial : ℝ) := by
    have e := Finset.sum_range_succ (fun i => c i * h ^ i / (i.factorial : ℝ)) (m-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m),gap,zero_mul,zero_div,add_zero] at e
    exact e
  rw [peel,Finset.sum_div]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi =>
    scaled_term (by have := Finset.mem_range.mp hi; omega) (c i) h s) ?_
  simpa only [Nat.sub_self,pow_zero,div_one] using scaled_term (le_refl m) (c m) h s

theorem eval_polynomial (m : ℕ) (g b : ℝ) (γ : ℕ → ℝ) (u : ℝ) :
    (polynomial m g b γ).eval u =
      ∑ i ∈ Finset.range (m-1), γ i * (b*u) ^ i / (i.factorial : ℝ)
        + g * (b*u) ^ m / (m.factorial : ℝ) := by
  simp only [polynomial,eval_add,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow,div_mul_eq_mul_div,mul_assoc]
  · rw [mul_pow,div_mul_eq_mul_div,mul_assoc]

/-- At a bounded limiting transverse input all normalized Taylor
terms have limits on the same sequence of centers.
Source: `05-elimination.tex:766–790`. -/
theorem scaled_sum_limit {m : ℕ} (hm : 1 < m) (c : ℕ → ℕ → ℝ) (h s : ℕ → ℝ)
    (gap : ∀ a, c a (m-1) = 0)
    {g b u : ℝ} {γ : ℕ → ℝ}
    (lower : ∀ i < m-1, Tendsto (fun a => c a i / s a ^ (m-i)) atTop (𝓝 (γ i)))
    (top : Tendsto (fun a => c a m) atTop (𝓝 g))
    (step : Tendsto (fun a => h a / s a) atTop (𝓝 (b*u))) :
    Tendsto (fun a => (∑ i ∈ Finset.range (m+1),
        c a i * h a ^ i / (i.factorial : ℝ)) / s a ^ m)
      atTop (𝓝 ((polynomial m g b γ).eval u)) := by
  simp_rw [fun a => scaled_sum hm (c a) (gap a) (h a) (s a),eval_polynomial]
  refine Tendsto.add (tendsto_finsetSum _ ?_) ((top.mul (step.pow m)).div_const _)
  intro i hi
  exact ((lower i (Finset.mem_range.mp hi)).mul (step.pow i)).div_const _

#print axioms scaled_sum
#print axioms scaled_sum_limit

end Hilbert16.CleanRoom.VisibleCenter
