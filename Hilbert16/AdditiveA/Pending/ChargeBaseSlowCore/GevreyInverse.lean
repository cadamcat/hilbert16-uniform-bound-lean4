import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InverseCoefficients
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.TruncatedInverse
import Hilbert16.Blueprint.Controls
/-! # Inverse of a Gevrey perturbation of the identity -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint
open scoped BigOperators

/-- A formal family `∑ sⁱ T i X u` with `T 0 X u = u`, coefficients analytic on `U ×ˢ ball 0 ρ` and Gevrey bounded,
has a formal inverse `∑ sᵏ V k X v` with analytic Gevrey coefficients; its truncations at order `J` invert the truncated
family up to `K^{J+1} J! |s|^J` for `J |s| ≤ c₀`.
From the truncated inverses (`exists_truncated_inverse`) by `gevrey_inverse_of_truncated`. Direct argument: for `N ≥ 1` and `N |s| ≤ c₁ := ρ / (64 C²)`, the map `u ↦ ∑_{i<N} sⁱ T i X u - u` is `1/4`-Lipschitz on
`ball 0 (ρ/2)` (Cauchy estimate for `∂_u T i` on `ball 0 ρ`: `≤ 2 C^{i+1} i! / ρ`, and `∑_{1≤i<N} (2/ρ) C^{i+1} i! |s|^i ≤ 1/4`
using `i! |s|^i ≤ (N |s|)^i`) and moves `0` by `≤ ρ/8`, so for `‖v‖ < ρ/4` there is a unique solution `W_N(s, X, v)` in
`ball 0 (ρ/2)` of `∑_{i<N} sⁱ T i X u = v` (contraction, `ContractingWith.fixedPoint`); it is analytic in `(s, X, v)` by
the analytic inverse function theorem applied to `(s, X, u) ↦ (s, X, ∑ sⁱ T i X u)` (as in `exists_lateral_inverse`,
`Pending/LateralInverse.lean`, `analytic_inverse_at`) and uniqueness. Define `V 0 X v := v`, `V j X v := [s^j] W_{j+1}` (Taylor
coefficient at `s = 0`, `iteratedDeriv j · 0 / j!`). Coefficient locality: `[s^j] W_N = [s^j] W_{j+1}` for `N > j` (the two
equations differ by `O(s^{j+1})`, so the solutions do). Cauchy on `|s| = c₁/(j+1)`: `‖V j‖ ≤ (ρ/2) ((j+1)/c₁)^j ≤ G^{j+1} j!`
(`(j+1)^j ≤ e^{j+1} j!`). For the remainder with `c₀ := c₁ / 2`: `W_J(s) - ∑_{k<J} sᵏ V k` is the Taylor tail of `W_J` at
`|s| ≤ c₀/J`, `≤ ρ (2 J |s| / c₁)^J ≤ K^{J+1} J! |s|^J` (Cauchy on `|s| = c₁/J`), which also gives `‖∑_{k<J} sᵏ V k‖ < ρ/2`
after shrinking `c₀`; and `∑_{i<J} sⁱ T i (·)` is `2`-Lipschitz on `ball 0 (ρ/2)`, with value `v` at `W_J`.
Source: `06-additive.tex:285–294,351–364` (formal inverse of the fiber change). -/
theorem exists_gevrey_inverse {n : ℕ} {U : Set (ComplexSpace n)} (hU : IsOpen U) {ρ C : ℝ}
    (hρ : 0 < ρ) (hC : 1 ≤ C) (T : ℕ → ComplexSpace n → ℂ → ℂ)
    (han : ∀ i, AnalyticOnNhd ℂ (fun p : ComplexSpace n × ℂ => T i p.1 p.2) (U ×ˢ Metric.ball 0 ρ))
    (hbd : ∀ i X u, X ∈ U → ‖u‖ < ρ → ‖T i X u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ))
    (h0 : ∀ X u, X ∈ U → ‖u‖ < ρ → T 0 X u = u) :
    ∃ (V : ℕ → ComplexSpace n → ℂ → ℂ) (G : ℝ), 1 ≤ G ∧
      (∀ j, AnalyticOnNhd ℂ (fun p : ComplexSpace n × ℂ => V j p.1 p.2)
        (U ×ˢ Metric.ball 0 (ρ / 4))) ∧
      (∀ j X v, X ∈ U → ‖v‖ < ρ / 4 → ‖V j X v‖ ≤ G ^ (j + 1) * (j.factorial : ℝ)) ∧
      (∀ X v, V 0 X v = v) ∧
      ∃ c₀ K : ℝ, 0 < c₀ ∧ 0 < K ∧
        ∀ (J : ℕ) (X : ComplexSpace n) (v s : ℂ), 1 ≤ J → X ∈ U → ‖v‖ < ρ / 4 →
          (J : ℝ) * ‖s‖ ≤ c₀ →
            ‖∑ k ∈ Finset.range J, s ^ k * V k X v‖ < ρ / 2 ∧
            ‖∑ i ∈ Finset.range J, s ^ i * T i X (∑ k ∈ Finset.range J, s ^ k * V k X v) - v‖ ≤
              K ^ (J + 1) * (J.factorial : ℝ) * ‖s‖ ^ J := by
  obtain ⟨c₁, hc₁, W, hW⟩ := exists_truncated_inverse hU hρ hC T han hbd h0
  exact gevrey_inverse_of_truncated hU hρ hC T han hbd h0 hc₁ W hW

end Hilbert16.AdditiveA
