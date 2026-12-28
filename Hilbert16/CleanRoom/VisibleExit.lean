import Hilbert16.CleanRoom.CenterExpansion
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.TaylorScaling
/-! # The unbounded ratio and the lower multiplicity alternative -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.VisibleCenter

open Set Filter Polynomial
open scoped Topology

/-- When the visible center scale is negligible compared with
the promoted width, every lower term disappears in the new
normalization. Source: `05-elimination.tex:750–759,818–834`. -/
theorem smaller_scale {d : ℕ} (hd : 0 < d)
    {c s ρ : ℕ → ℝ} {K : ℝ} (pos : ∀ a, 0 < ρ a)
    (bound : ∀ᶠ a in atTop, |c a| ≤ K * s a ^ d)
    (ratio : Tendsto (fun a => s a / ρ a) atTop (𝓝 0)) :
    Tendsto (fun a => c a / ρ a ^ d) atTop (𝓝 0) := by
  have shrinks := (ratio.pow d).const_mul K
  rw [zero_pow hd.ne',mul_zero] at shrinks
  refine squeeze_zero_norm' ?_ shrinks
  filter_upwards [bound] with a ha
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos (pos a) _),div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ha (pow_pos (pos a) _).le

/-- In either promoted case the surviving top term has nonzero
limit, so the sequence cannot hit zero at arbitrarily late points.
The limiting input can be either sign.
Source: `05-elimination.tex:818–834,847–868`. -/
theorem promotion_exit {m : ℕ} (hm : 1 < m) (G : ℕ → ℝ → ℝ)
    (x z ρ : ℕ → ℝ) {g u K : ℝ}
    (segment : ∀ᶠ a in atTop, ∃ U : Set ℝ, IsOpen U ∧ AnalyticOnNhd ℝ (G a) U ∧
      uIcc (z a) (x a) ⊆ U ∧ ∀ t ∈ uIcc (z a) (x a), |iteratedDeriv (m+1) (G a) t| ≤ K)
    (gap : ∀ a, iteratedDeriv (m-1) (G a) (z a) = 0)
    (small : Tendsto (fun a => x a - z a) atTop (𝓝 0))
    (input : Tendsto (fun a => iteratedDeriv (m-1) (G a) (x a) / ρ a) atTop (𝓝 u))
    (sign : u ≠ 0) (nonzero : g ≠ 0)
    (top : Tendsto (fun a => iteratedDeriv m (G a) (z a)) atTop (𝓝 g))
    (lower : ∀ i < m-1,
      Tendsto (fun a => iteratedDeriv i (G a) (z a) / ρ a ^ (m-i)) atTop (𝓝 0)) :
    Tendsto (fun a => G a (x a) / ρ a ^ m) atTop
      (𝓝 (g * (g⁻¹ * u) ^ m / (m.factorial : ℝ))) ∧
      ∀ᶠ a in atTop, G a (x a) ≠ 0 := by
  have lim := limit_of_segments hm G x z ρ (γ := fun _ => 0)
    segment gap small input nonzero top lower
  simp only [eval_polynomial,zero_mul,zero_div,Finset.sum_const_zero,zero_add] at lim
  have ne : g * (g⁻¹ * u) ^ m / (m.factorial : ℝ) ≠ 0 :=
    div_ne_zero (mul_ne_zero nonzero
      (pow_ne_zero _ (mul_ne_zero (inv_ne_zero nonzero) sign)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  refine ⟨lim,?_⟩
  filter_upwards [lim.eventually_ne ne] with a ha
  exact fun eq => ha (by rw [eq,zero_div])

/-- An exact hit in the bounded-ratio case therefore selects
a zero of smaller order in the new ordinary direction.
Source: `05-elimination.tex:766–802`. -/
theorem bounded_zero {m : ℕ} (hm : 1 < m) {g u : ℝ} (hg : g ≠ 0)
    {γ : ℕ → ℝ} (survives : ∃ i < m-1, γ i ≠ 0) (F s : ℕ → ℝ)
    (limit : Tendsto (fun a => F a / s a ^ m) atTop (𝓝 ((polynomial m g g⁻¹ γ).eval u)))
    (hit : ∀ᶠ a in atTop, F a = 0) :
    (polynomial m g g⁻¹ γ).IsRoot u ∧ (polynomial m g g⁻¹ γ).rootMultiplicity u < m := by
  refine ⟨?_,smaller_order m hm g hg γ survives u⟩
  have zero : Tendsto (fun a => F a / s a ^ m) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hit.mono fun a ha => by simp only [ha,zero_div])
  exact tendsto_nhds_unique limit zero

#print axioms smaller_scale
#print axioms promotion_exit
#print axioms bounded_zero

end Hilbert16.CleanRoom.VisibleCenter
