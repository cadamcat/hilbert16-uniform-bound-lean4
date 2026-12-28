import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
import Hilbert16.OneRateLayers.PathSupply.Pending.LineJet
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Take a vertical witness to obtain c₀ < u. The real point lies in the
larger analytic strip, even when it does not lie in D. Germ equality and
realJet_comp_line identify its reference jets with iteratedDeriv; apply
the Cauchy and finite-order bounds. The real-domain conclusion uses v=0.
Source: 02-flags.tex:352–364,389–406;04-calculus.tex:46–57,141–173. -/
theorem chartReference_projectionJets (J : ℕ) (g : ℂ → ℂ) (ref : ℝ → ℂ)
    (c₀ : ℝ) (D : Set ℂ) (Mt M₁ : ℝ)
    (hU : IsOpen {z : ℂ | c₀ - 1 < z.re ∧ |z.im| < 1})
    (hg : DifferentiableOn ℂ g {z : ℂ | c₀ - 1 < z.re ∧ |z.im| < 1})
    (hD : D ⊆ {z : ℂ | c₀ < z.re ∧ |z.im| < 1 / 2})
    (href : ∀ u : ℝ, c₀ < u → ref =ᶠ[𝓝 u] fun w => g (w : ℂ))
    (hcauchy : ∀ (a : ℕ) (z : ℂ), c₀ - 1 / 2 < z.re → |z.im| < 1 / 2 →
      ‖iteratedDeriv a g z‖ ≤ (a.factorial : ℝ) * Mt * 2 ^ a)
    (hfinite : ∀ a : ℕ, a ≤ J + 1 → (a.factorial : ℝ) * Mt * 2 ^ a ≤ M₁) :
    (∀ (a : ℕ), a ≤ J + 1 → ∀ u : ℝ,
      (∃ v : ℝ, (u : ℂ) + Complex.I * v ∈ D) → ‖realJet a ref u‖ ≤ M₁ + 1) ∧
    (∀ (a : ℕ), a ≤ J + 1 → ∀ u : ℝ,
      (u : ℂ) ∈ D → ‖realJet a ref u‖ ≤ M₁ + 1) := by
  -- The point `u` is real, so `0 + 1 * u` lies in the analytic strip once `c₀ < u`.
  have hstrip : ∀ u : ℝ, c₀ < u →
      (0 : ℂ) + 1 * (u : ℂ) ∈ {z : ℂ | c₀ - 1 < z.re ∧ |z.im| < 1} := by
    intro u hu
    change c₀ - 1 < ((0 : ℂ) + 1 * (u : ℂ)).re ∧ |((0 : ℂ) + 1 * (u : ℂ)).im| < 1
    constructor
    · simp only [zero_add, one_mul, Complex.ofReal_re]
      linarith
    · simp
  -- Real jets at a real point beyond `c₀` are the complex Taylor coefficients there.
  have hjet : ∀ (a : ℕ) (u : ℝ), c₀ < u →
      realJet a ref u = iteratedDeriv a g (u : ℂ) := by
    intro a u hu
    have hline := realJet_comp_line (g := g) hU hg (0 : ℂ) (1 : ℂ) a u (hstrip u hu)
    rw [realJet_congr_nhds (href u hu) a]
    simpa using hline
  have key : ∀ (a : ℕ), a ≤ J + 1 → ∀ u : ℝ, c₀ < u → ‖realJet a ref u‖ ≤ M₁ + 1 := by
    intro a ha u hu
    rw [hjet a u hu]
    calc ‖iteratedDeriv a g (u : ℂ)‖
        ≤ (a.factorial : ℝ) * Mt * 2 ^ a :=
          hcauchy a (u : ℂ) (by simp only [Complex.ofReal_re]; linarith) (by simp)
      _ ≤ M₁ := hfinite a ha
      _ ≤ M₁ + 1 := by linarith
  refine ⟨?_, ?_⟩
  · intro a ha u hv
    obtain ⟨v, hv⟩ := hv
    have h1 : c₀ < ((u : ℂ) + Complex.I * (v : ℂ)).re := (hD hv).1
    have h2 : ((u : ℂ) + Complex.I * (v : ℂ)).re = u := by simp
    exact key a ha u (by rw [← h2]; exact h1)
  · intro a ha u hu
    have h1 : c₀ < (u : ℂ).re := (hD hu).1
    have h2 : (u : ℂ).re = u := Complex.ofReal_re u
    exact key a ha u (by rw [← h2]; exact h1)

end Hilbert16.OneRateLayers.PathSupply
