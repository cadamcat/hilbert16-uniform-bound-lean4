import Hilbert16.Blueprint.Controls
set_option autoImplicit false

noncomputable section

namespace Hilbert16.Blueprint

/-- A vertical witness in the restricted domain is one in the original
domain. Apply the old wider bound and enlarge its constant by the
nonnegative finite Taylor factor. No real-domain premise is required.
Source: 02-flags.tex:352–364;04-calculus.tex:141–158. -/
theorem backgroundOrder_projectionBound (N M : ℕ) (hMN : M ≤ N)
    (B : ControlledBackground N) (start K : ℝ) (hK : 0 < K) :
    ∀ a : ℕ, a ≤ M + 1 → ∀ u : ℝ,
      (∃ v : ℝ, (u : ℂ) + Complex.I * v ∈
        {z ∈ B.domain | start < z.re ∧ |z.im| < 1}) →
      ‖realJet a B.reference u‖ ≤
        B.constant + ((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) * K := by
  intro a ha u ⟨v, hv⟩
  have hv_dom : (u : ℂ) + Complex.I * v ∈ B.domain := hv.1
  have ha_le : a ≤ N + 1 := by omega
  have h_bound := B.real_jet_bound a ha_le u ⟨v, hv_dom⟩
  have h_nonneg : 0 ≤ ((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) * K :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt hK)
  linarith

end Hilbert16.Blueprint
