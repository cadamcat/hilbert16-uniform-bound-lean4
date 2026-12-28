import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.TaylorError
import Hilbert16.EliminationCenterPackages.Pending.TaylorBound
/-! # Taylor expansion at the zero of the regular derivative coordinate -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.VisibleCenter

open Set Filter Hilbert16.EliminationCenterPackages
open scoped Topology

theorem derivative_analytic {U : Set ℝ} {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f U)
    (j : ℕ) : AnalyticOnNhd ℝ (iteratedDeriv j f) U := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact fun x hx => (ih x hx).deriv

/-- On one ordinary segment use the same derivative of order
m+1 to estimate the full expansion and the linear approximation
of the derivative coordinate. Source: `05-elimination.tex:766–790`. -/
theorem derivative_remainder {U : Set ℝ} {f : ℝ → ℝ}
    (op : IsOpen U) (hf : AnalyticOnNhd ℝ f U) {m : ℕ} (hm : 1 < m)
    {z x K : ℝ} (segment : uIcc z x ⊆ U) (zero : iteratedDeriv (m-1) f z = 0)
    (bound : ∀ t ∈ uIcc z x, |iteratedDeriv (m+1) f t| ≤ K) :
    |iteratedDeriv (m-1) f x - iteratedDeriv m f z * (x-z)| ≤ K * |x-z| ^ 2 := by
  have shift : deriv (iteratedDeriv (m-1) f) = iteratedDeriv m f := by
    rw [← iteratedDeriv_succ,Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have next : iteratedDeriv 2 (iteratedDeriv (m-1) f) = iteratedDeriv (m+1) f := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,shift,iteratedDeriv_succ]
  have estimate := taylor_bound_uIcc op (derivative_analytic hf (m-1)) 1 segment
    (K := K) (by rw [show 1+1 = 2 from rfl,next]; exact bound)
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,iteratedDeriv_zero,
    iteratedDeriv_one,shift,zero,zero_mul,zero_div,zero_add,pow_one,Nat.factorial_one,
    Nat.cast_one,div_one] using estimate

/-- For an arbitrary sequence of current independent inputs, the
Taylor limit is the polynomial of the center coefficients. The
ordinary segment stays inside the calculation's own analytic
room and the last bound is uniform along the sequence.
Source: `05-elimination.tex:766–790,818–834,847–868`. -/
theorem limit_of_segments {m : ℕ} (hm : 1 < m) (G : ℕ → ℝ → ℝ)
    (x z s : ℕ → ℝ) {g u K : ℝ} {γ : ℕ → ℝ}
    (segment : ∀ᶠ a in atTop, ∃ U : Set ℝ, IsOpen U ∧ AnalyticOnNhd ℝ (G a) U ∧
      uIcc (z a) (x a) ⊆ U ∧ ∀ t ∈ uIcc (z a) (x a), |iteratedDeriv (m+1) (G a) t| ≤ K)
    (gap : ∀ a, iteratedDeriv (m-1) (G a) (z a) = 0)
    (small : Tendsto (fun a => x a - z a) atTop (𝓝 0))
    (input : Tendsto (fun a => iteratedDeriv (m-1) (G a) (x a) / s a) atTop (𝓝 u))
    (nonzero : g ≠ 0) (top : Tendsto (fun a => iteratedDeriv m (G a) (z a)) atTop (𝓝 g))
    (lower : ∀ i < m-1,
      Tendsto (fun a => iteratedDeriv i (G a) (z a) / s a ^ (m-i)) atTop (𝓝 (γ i))) :
    Tendsto (fun a => G a (x a) / s a ^ m) atTop (𝓝 ((polynomial m g g⁻¹ γ).eval u)) := by
  refine value_limit hm (fun a i => iteratedDeriv i (G a) (z a)) (fun a => G a (x a))
    (fun a => iteratedDeriv (m-1) (G a) (x a)) (fun a => x a - z a) s
    (K := K / m.factorial) (B := K) gap ?_ ?_ small input nonzero top lower
  · filter_upwards [segment] with a ha
    obtain ⟨U,op,analytic,inside,bound⟩ := ha
    rw [div_mul_eq_mul_div]
    exact taylor_bound_uIcc op analytic m inside bound
  · filter_upwards [segment] with a ha
    obtain ⟨U,op,analytic,inside,bound⟩ := ha
    exact derivative_remainder op analytic hm inside (gap a) bound

#print axioms derivative_remainder
#print axioms limit_of_segments

end Hilbert16.CleanRoom.VisibleCenter
