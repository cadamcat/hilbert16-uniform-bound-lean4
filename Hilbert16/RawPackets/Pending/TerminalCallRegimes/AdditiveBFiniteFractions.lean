import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFlowFractions
import Hilbert16.TerminalModels.BoundedActionBounds
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.BoundedActionPhysicalTies
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Fixed finite fractions of the residual additive action clock

The fraction count is chosen for a bounded range of the action ratio.
Each fraction uses the same positive analytic inverse as the original
clock, including either sign of its logarithmic correction.
Source: 10-terminal.tex:530–555; 11-counting.tex:724–767.
-/

set_option autoImplicit false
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

/-- One finite fraction count works on the entire fixed bounded ratio range.
The local ratio is small on every fraction, with its exact clock identity.
The count may depend on the ratio bound and the requested neighborhood of
one; it does not depend on the point, fraction, or logarithmic sign.
Source: 10-terminal.tex:530–555; 11-counting.tex:734–767. -/
theorem additiveB_fixed_fractions (R ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ (δ M : ℝ) (j : Fin K) (t : ℝ),
      |δ| < 1 / 4 → 0 ≤ M → M ≤ R → t ∈ Icc (0 : ℝ) 1 →
      let y₀ := boundedActionTime (δ, M) ((j : ℝ) / K)
      let μ := M / ((K : ℝ) * y₀)
      |δ / y₀| < 1 / 4 ∧ 0 ≤ μ ∧ μ < ε ∧
        boundedActionTime (δ, M) (((j : ℝ) + t) / K) =
          y₀ * boundedActionTime (δ / y₀, μ) t ∧
        1 ≤ boundedActionTime (δ / y₀, μ) t ∧
        boundedActionTime (δ / y₀, μ) t ≤ 1 + (4 / 3 : ℝ) * ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max (R / ε) 0)
  have hKpos : (0 : ℝ) < K := lt_of_le_of_lt (le_max_right _ _) hK
  have hKnat : 0 < K := by exact_mod_cast hKpos
  refine ⟨K, hKnat, ?_⟩
  intro δ M j t hδ hM hMR ht
  let y₀ := boundedActionTime (δ, M) ((j : ℝ) / K)
  have hj : 0 ≤ (j : ℝ) / K := div_nonneg (Nat.cast_nonneg _) hKpos.le
  have hy₀ : 1 ≤ y₀ := boundedActionTime_ge_one _ _ _ hδ hM hj
  have hy₀pos : 0 < y₀ := lt_of_lt_of_le zero_lt_one hy₀
  have hδ' : |δ / y₀| < 1 / 4 := by
    rw [abs_div, abs_of_pos hy₀pos]
    exact lt_of_le_of_lt (div_le_self (abs_nonneg δ) hy₀) hδ
  have hden : 0 < (K : ℝ) * y₀ := mul_pos hKpos hy₀pos
  have hμ : 0 ≤ M / ((K : ℝ) * y₀) := div_nonneg hM hden.le
  have hsmall : M / ((K : ℝ) * y₀) < ε := by
    have hRK : R / ε < K := lt_of_le_of_lt (le_max_left _ _) hK
    have hR : R < ε * K := by
      simpa only [mul_comm] using (div_lt_iff₀ hε).mp hRK
    apply (div_lt_iff₀ hden).mpr
    have hKy : (K : ℝ) ≤ K * y₀ := by nlinarith
    nlinarith
  refine ⟨hδ', hμ, hsmall, ?_,
    boundedActionTime_ge_one _ _ _ hδ' hμ ht.1, ?_⟩
  · have hid := additiveB_action_fraction_identity δ M ((j : ℝ) / K) (1 / K) t
      hδ hM hj (by positivity) ht.1
    have htime : (j : ℝ) / K + 1 / K * t = ((j : ℝ) + t) / K := by ring
    have hratio : M * (1 / (K : ℝ)) / y₀ = M / ((K : ℝ) * y₀) := by ring
    change boundedActionTime (δ, M) ((j : ℝ) / K + 1 / K * t) =
      y₀ * boundedActionTime (δ / y₀, M * (1 / K) / y₀) t at hid
    simpa only [htime, hratio] using hid
  · have hb := (boundedActionTime_bounds _ _ _ hδ' hμ ht.1).2
    have hμt : M / ((K : ℝ) * y₀) * t ≤ ε :=
      (mul_le_of_le_one_right hμ ht.2).trans hsmall.le
    linarith

end Hilbert16.RawPackets
