import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.EngineCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.PowerAnnuli.LogLargeCovers
import Hilbert16.PowerAnnuli.Pending.LogStateRatio
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.CatalogPack
/-!
# Regimes of the logarithmic-power annulus

For annulus data `Du = A T u F(X)` (time power one, state power one) put
`w₀ = |A| T`. Along a subarc the clock `T` is strictly monotone, and with
`v = log u` the exact equation is `v_{w₀} = κ F(X)`, `κ = sgn A`. Subarcs are
sorted by the values of `w₀` at their two ends against a fixed cut `C`:
bounded (both ends at most `2C`), large (both ends at least `C`), and
crossing (one end below `C`, the other above `2C`). Every subarc is of one
of the three kinds.
Source: 10-terminal.tex:418-555.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint 
open Hilbert16.TerminalAnnuli hiding LiteralChartPresentation

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Bounded weights, uniformly in the cut: the tolerance depends on the frame
alone, and every cut `C` is admitted. Near `w₀ = 0` the coefficient `w₀` is an
extra tiny layer (regular one-rate rule after fixed trims), away from zero the
logarithmic length is bounded (ordinary rule with the integrated-coefficient
guard `w_e (1 - e^{-L}) < h`). The cut may depend on the factor because the
large-weight library thresholds do.
Source: 10-terminal.tex:430-468. -/
theorem unit_log_bounded_cover (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 → N.statePower = 1 →
        LiteralChartPresentation P → ∀ C : ℝ, 0 < C →
        CoversClass P (fun V curve start finish =>
          weightAt N V (curve start) ≤ 2 * C ∧ weightAt N V (curve finish) ≤ 2 * C) := by
  obtain ⟨η₁, hη₁, hSL⟩ := short_long_cover F
  refine ⟨min (1 / 2) η₁, lt_min (by norm_num) hη₁, ?_⟩
  intro d a A P ε hε hη N hfit hc hm L C hC
  have e0 : ε ≤ 1 / 2 := le_trans hη (min_le_left _ _)
  have e1 : ε ≤ η₁ := le_trans hη (min_le_right _ _)
  have hR : 1 ≤ Real.exp (2 * (2 * C)) := Real.one_le_exp (by positivity)
  refine (hSL hε e1 N hfit hc L (2 * C) (Real.exp (2 * (2 * C))) (by positivity) hR).mono
    fun V curve start finish hs h => ?_
  have hx := hs.admissible start (Set.left_mem_Icc.mpr hs.ordered.le)
  have hy := hs.admissible finish (Set.right_mem_Icc.mpr hs.ordered.le)
  obtain ⟨r1, r2⟩ := log_state_ratio e0 N hc hm (by positivity : (0 : ℝ) ≤ 2 * C)
    V curve start finish hs h.1 h.2
  refine ⟨?_, ?_, ?_, r2⟩
  · rw [abs_coefAt_log N hm V _ hx]; exact h.1
  · rw [abs_coefAt_log N hm V _ hy]; exact h.2
  · rw [← Real.exp_neg]; exact r1

/-- Large weights: the annular diagonal `F⁰ = (1 + D_p)H + R`, `w = w₀ h`,
`γ = w₀ R`, the residual `z = v - v₋ - κ(A(w) - q)` with the end tie
`e^{v₊} = e^{v₋} exp(κS + z₊)`: additive model (B) for `Q/q → ∞`, and for
bounded `M = S/q` the regular one-rate rule (`S → ∞`) or an ordinary transfer
(`S` bounded). The cut is fixed above the library thresholds of the finitely
many specs of the piece, so it depends on the factor; the tolerance does not.
Source: 10-terminal.tex:470-555. -/
theorem unit_log_large_cover (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 → N.statePower = 1 →
        LiteralChartPresentation P → ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
        CoversClass P (fun V curve start finish =>
          C ≤ weightAt N V (curve start) ∧ C ≤ weightAt N V (curve finish)) :=
  log_large_cover F

/-- Covers of finitely many classes exhausting the subarcs give a catalog. -/
theorem catalog_of_three_classes {P : ScalarIdentityPiece A}
    {c₁ c₂ c₃ : PolynomialVectorField → (ℝ → Plane) → ℝ → ℝ → Prop}
    (h₁ : CoversClass P c₁) (h₂ : CoversClass P c₂) (h₃ : CoversClass P c₃)
    (hall : ∀ V curve start finish, ScalarSubarc P V curve start finish →
      c₁ V curve start finish ∨ c₂ V curve start finish ∨ c₃ V curve start finish) :
    Nonempty (TerminalPieceCatalog P) := by
  obtain ⟨l₁, k₁⟩ := h₁
  obtain ⟨l₂, k₂⟩ := h₂
  obtain ⟨l₃, k₃⟩ := h₃
  refine catalog_of_covering (l₁ ++ l₂ ++ l₃) fun V curve start finish hs => ?_
  rcases hall V curve start finish hs with h | h | h
  · obtain ⟨L, hL, hr⟩ := k₁ V curve start finish hs h
    exact ⟨L, by simp [hL], hr⟩
  · obtain ⟨L, hL, hr⟩ := k₂ V curve start finish hs h
    exact ⟨L, by simp [hL], hr⟩
  · obtain ⟨L, hL, hr⟩ := k₃ V curve start finish hs h
    exact ⟨L, by simp [hL], hr⟩

/-- Every subarc is bounded, large or crossing. -/
theorem log_weight_trichotomy {C : ℝ} (hC : 0 ≤ C) (wL wR : ℝ) :
    (wL ≤ 2 * C ∧ wR ≤ 2 * C) ∨ (C ≤ wL ∧ C ≤ wR) ∨
      ((wL < C ∧ 2 * C < wR) ∨ (wR < C ∧ 2 * C < wL)) := by
  by_cases h1 : wL ≤ 2 * C ∧ wR ≤ 2 * C
  · exact Or.inl h1
  by_cases h2 : C ≤ wL ∧ C ≤ wR
  · exact Or.inr (Or.inl h2)
  right; right
  rcases not_and_or.mp h1 with h1 | h1 <;> rcases not_and_or.mp h2 with h2 | h2
  · exact (h2 (by linarith)).elim
  · exact Or.inr ⟨lt_of_not_ge h2, lt_of_not_ge h1⟩
  · exact Or.inl ⟨lt_of_not_ge h2, lt_of_not_ge h1⟩
  · exact (h2 (by linarith)).elim

end Hilbert16.PowerAnnuli
