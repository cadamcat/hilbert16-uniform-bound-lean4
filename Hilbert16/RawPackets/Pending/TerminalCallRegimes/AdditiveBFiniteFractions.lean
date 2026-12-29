import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFlowFractions
import Hilbert16.TerminalModels.BoundedActionPhysicalTies
/-! # Fixed finite fractions of the residual additive action clock

The fraction count is chosen for a bounded range of the action ratio.
Each fraction uses the same positive analytic inverse as the original
clock, including either sign of its logarithmic correction.
Source: 10-terminal.tex:530–555; 11-counting.tex:724–767.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.TerminalModels
open scoped Topology

/-- An exact action fraction is the original positive inverse with its
initial value factored out. The logarithmic correction and the action
ratio are both divided by that same initial value.
Source: 10-terminal.tex:530–540. -/
theorem additiveB_action_fraction_identity (δ M s h t : ℝ)
    (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (hs : 0 ≤ s) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    let y₀ := boundedActionTime (δ, M) s
    boundedActionTime (δ, M) (s + h * t) =
      y₀ * boundedActionTime (δ / y₀, M * h / y₀) t := by
  let y₀ := boundedActionTime (δ, M) s
  have hy₀ : 1 ≤ y₀ := boundedActionTime_ge_one δ M s hδ hM hs
  have hy₀pos : 0 < y₀ := lt_of_lt_of_le zero_lt_one hy₀
  have hδ' : |δ / y₀| < 1 / 4 := by
    rw [abs_div, abs_of_pos hy₀pos]
    apply lt_of_le_of_lt _ hδ
    exact div_le_self (abs_nonneg δ) hy₀
  have hMh : 0 ≤ M * h / y₀ := div_nonneg (mul_nonneg hM hh) hy₀pos.le
  let r := boundedActionTime (δ / y₀, M * h / y₀) t
  have hr : 1 ≤ r := boundedActionTime_ge_one _ _ _ hδ' hMh ht
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have h₀ : y₀ + δ * Real.log y₀ = 1 + M * s :=
    (boundedActionTime_spec δ M s hδ (by nlinarith [mul_nonneg hM hs])).2.1
  have h₁ : r + δ / y₀ * Real.log r = 1 + M * h / y₀ * t :=
    (boundedActionTime_spec _ _ _ hδ' (by nlinarith [mul_nonneg hMh ht])).2.1
  have heq : y₀ * r + δ * Real.log (y₀ * r) = 1 + M * (s + h * t) := by
    rw [Real.log_mul hy₀pos.ne' hrpos.ne']
    have hmul := congrArg (fun v : ℝ => y₀ * v) h₁
    field_simp [hy₀pos.ne'] at hmul
    nlinarith [hmul]
  have hdom : (δ, 1 + M * (s + h * t)) ∈ boundedActionDomain :=
    ⟨hδ, by dsimp; nlinarith [mul_nonneg hM hs, mul_nonneg hM (mul_nonneg hh ht)]⟩
  have hprod : (1 / 2 : ℝ) < y₀ * r := by
    have : 1 ≤ y₀ * r := by nlinarith
    linarith
  exact boundedActionCoordinate_recovers _ _ hdom hprod heq

end Hilbert16.RawPackets
