import Hilbert16.PackageProofs.PathEstimates.Construction.CxDerived
/-!
# Uniform vertical control of the band logarithms

`CGood i`: on every band `j ≤ i`, the vertical restrictions of the band
logarithm of node `i` and of its gaps to later nodes have derivatives of
orders `1..S` bounded polylogarithmically by the corresponding real values,
uniformly on a tail of anchors.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimates

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} (V : ControlledPathVariations X J) (S : ℕ)

variable {V S}

/-- Uniform smallness of `plog P f / f` for large `f`. -/
theorem eventually_plog_div_le (C : ℝ) (P : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x, x₀ ≤ x → C * plog P x ≤ ε * x := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (eventually_mul_plog_le_sq (C / ε) P)
  refine ⟨max x₀ 1, fun x hx => ?_⟩
  have h := hx₀ x ((le_max_left _ _).trans hx)
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have : C / ε * plog P x ≤ x := by
    have := h; rw [sq] at this
    have hx0 : 0 < x := by linarith
    nlinarith [mul_pos hx0 hx0]
  rw [div_mul_eq_mul_div, div_le_iff₀ hε] at this
  linarith

theorem close_arith {K f Λ W ε w pl : ℝ} (hK : 0 ≤ K) (hf : 1 ≤ f) (hpl : 1 ≤ pl)
    (hΛ : f / 2 ≤ Λ) (hW : 0 ≤ W) (hw : |w| ≤ W / Λ)
    (hkey : (4 * (W + 1) ^ 2 * K + 1) * pl ≤ ε * f) (hε : 0 ≤ ε) :
    K * f * pl * w ^ 2 ≤ ε ∧ K * f * pl * |w| ≤ ε * Λ := by
  have hΛ0 : 0 < Λ := by linarith
  have hf0 : 0 < f := by linarith
  have h1 : |w| * Λ ≤ W := by rwa [le_div_iff₀ hΛ0] at hw
  have h2 : |w| * f ≤ 2 * W := by nlinarith [abs_nonneg w]
  have h3 : (|w| * f) ^ 2 ≤ (2 * W) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hk1 : 4 * W ^ 2 * K * pl ≤ ε * f := by
    have : 4 * W ^ 2 * K ≤ 4 * (W + 1) ^ 2 * K + 1 := by nlinarith
    nlinarith
  have hk2 : 4 * W * K * pl ≤ ε * f := by
    have : 4 * W * K ≤ 4 * (W + 1) ^ 2 * K + 1 := by nlinarith
    nlinarith
  have hKpl : 0 ≤ K * pl := by positivity
  constructor
  · have e1 : K * f * pl * w ^ 2 * f = K * pl * (|w| * f) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    have e2 : K * pl * (|w| * f) ^ 2 ≤ K * pl * (2 * W) ^ 2 := mul_le_mul_of_nonneg_left h3 hKpl
    have e3 : K * f * pl * w ^ 2 * f ≤ ε * f := by nlinarith
    exact le_of_mul_le_mul_right e3 hf0
  · have e1 : K * f * pl * |w| * Λ ≤ K * f * pl * W := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ K * f * pl by positivity)
      linarith [show K * f * pl * (|w| * Λ) = K * f * pl * |w| * Λ by ring]
    have e2 : K * f * pl * W ≤ ε * Λ * Λ := by
      have a1 : K * f * pl * W * 4 = (4 * W * K * pl) * f := by ring
      have a2 : (4 * W * K * pl) * f ≤ ε * f * f := mul_le_mul_of_nonneg_right hk2 hf0.le
      have a3 : f * f ≤ (2 * Λ) * (2 * Λ) := mul_le_mul (by linarith) (by linarith) hf0.le (by linarith)
      have a4 : ε * f * f ≤ ε * ((2 * Λ) * (2 * Λ)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a3 hε
      nlinarith
    exact le_of_mul_le_mul_right (by linarith) hΛ0

end Hilbert16.PackageProofs.PathEstimates
