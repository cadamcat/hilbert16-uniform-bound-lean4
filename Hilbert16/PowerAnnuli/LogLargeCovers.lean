import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.Cover
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Large.LargeActual
import Hilbert16.PowerAnnuli.Large.LargeCover
import Hilbert16.PowerAnnuli.LayerLarge.Cover
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.PowerAnnuli.LogLargeBase
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# Large weights of the logarithmic-power annulus

For annulus data `Du = A T u F(X)` with weight `w₀ = |A| T` above a large cut,
the annular diagonal `F⁰ = (1 + D_p) H + R` of the pure part of the factor
gives the action `w = w₀ h`, the invariant `γ = w₀ R`, the action primitive
`A(w) = w + γ log (w / q)` and the residual `z = v - v₋ - κ (A(w) - q)`,
`v = log u`, whose equation is the residual additive model (B). Since `h` is
a unit near one and `γ / w` is tiny, the action ratio `Q / q` and the
additive length `S = Q - q` are comparable to the end-weight ratio and the
weight increment. Subarcs are sorted by these physical quantities:

* end-weight ratio at least `8`: additive letters (model (B));
* end-weight ratio at most `9` and weight increment at least `S₀`: in the
  normalized action clock the equation is the zero-base regular one-rate
  model, with the fast profiles as layers at both ends;
* end-weight ratio at most `9` and weight increment at most `2 S₀`: the
  normalized equation has a bounded field on the unit interval (ordinary
  transfer).

The cut and the increment threshold depend on the factor (library
thresholds); the tolerance depends on the frame alone.
Source: 10-terminal.tex:470-555.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint
open Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Large weights with a large end-weight ratio: the residual `z` satisfies
additive model (B) in the action clock, with slow profiles the pure profiles
`Y = X⁰ h^p` and `γ / w`, left and right fast profiles anchored at the
smaller and larger action ends, and the end tie `e^{v₊} = e^{v₋} exp(κ S + z₊)`;
additive letters from the explicit-room residual library family.
Source: 10-terminal.tex:470-517. -/
theorem log_large_additive_cover (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 → N.statePower = 1 →
        Hilbert16.Blueprint.LiteralChartPresentation P → ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
        CoversClass P (fun V curve start finish =>
          C ≤ weightLo N V curve start finish ∧
            8 * weightLo N V curve start finish ≤ weightHi N V curve start finish) :=
  additive_large_cover F

/-- Large weights with a bounded end-weight ratio and a large weight
increment: in the normalized action clock `s = (A - q) / S` the residual
equation `z_s = S (y / (y + δ)) G(X, E, H, z)`, `y + δ log y = 1 + M s`, has
fast profiles `E = ê e^{-|d| S s}`, `H = D̂ e^{-|d| S (1 - s)}`: the zero-base
regular one-rate model. The increment threshold depends on the factor.
Source: 10-terminal.tex:519-530. -/
theorem log_large_layer_cover (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 → N.statePower = 1 →
        Hilbert16.Blueprint.LiteralChartPresentation P → ∃ C₀ S₀ : ℝ, 0 < C₀ ∧ 0 < S₀ ∧ ∀ C : ℝ, C₀ ≤ C →
        CoversClass P (fun V curve start finish =>
          C ≤ weightLo N V curve start finish ∧
            weightHi N V curve start finish ≤ 9 * weightLo N V curve start finish ∧
            S₀ ≤ weightHi N V curve start finish - weightLo N V curve start finish) :=
  layer_large_cover F

/-- Large weights with a bounded end-weight ratio and a bounded weight
increment: the normalized residual equation has a bounded field on the unit
interval, an ordinary transfer, for every increment bound.
Source: 10-terminal.tex:519-530. -/
theorem log_large_short_cover (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 → N.statePower = 1 →
        Hilbert16.Blueprint.LiteralChartPresentation P → ∀ S₀ : ℝ, 0 < S₀ → ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
        CoversClass P (fun V curve start finish =>
          C ≤ weightLo N V curve start finish ∧
            weightHi N V curve start finish ≤ 9 * weightLo N V curve start finish ∧
            weightHi N V curve start finish - weightLo N V curve start finish ≤ 2 * S₀) := by
  obtain ⟨η, hη, h⟩ := annulus_large_short_cover F
  refine ⟨η, hη, ?_⟩
  intro d a A P ε hε hεη N hfit hc hm L S₀ hS₀
  refine ⟨1, one_pos, fun C hC => ?_⟩
  exact (h hε hεη N hfit hc hm L C 9 (2 * S₀) (by linarith) (by norm_num) (by linarith)).mono
    fun V curve start finish _ hcl => hcl

/-- Large weights: additive letters for a large end-weight ratio, one-rate
layer letters or ordinary letters in the normalized action clock for a
bounded ratio. Source: 10-terminal.tex:470-555. -/
theorem log_large_cover (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 → N.statePower = 1 →
        Hilbert16.Blueprint.LiteralChartPresentation P → ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
        CoversClass P (fun V curve start finish =>
          C ≤ weightAt N V (curve start) ∧ C ≤ weightAt N V (curve finish)) := by
  obtain ⟨η₁, hη₁, h₁⟩ := log_large_additive_cover F
  obtain ⟨η₂, hη₂, h₂⟩ := log_large_layer_cover F
  obtain ⟨η₃, hη₃, h₃⟩ := log_large_short_cover F
  refine ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃), ?_⟩
  intro d a A P ε hε hη N hfit hc hm L
  have e₁ : ε ≤ η₁ := le_trans hη (min_le_left _ _)
  have e₂ : ε ≤ η₂ := le_trans hη (le_trans (min_le_right _ _) (min_le_left _ _))
  have e₃ : ε ≤ η₃ := le_trans hη (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨C₁, hC₁, k₁⟩ := h₁ hε e₁ N hfit hc hm L
  obtain ⟨C₂, S₀, hC₂, hS₀, k₂⟩ := h₂ hε e₂ N hfit hc hm L
  obtain ⟨C₃, hC₃, k₃⟩ := h₃ hε e₃ N hfit hc hm L S₀ hS₀
  refine ⟨max C₁ (max C₂ C₃), lt_max_of_lt_left hC₁, fun C hC => ?_⟩
  have c₁ : C₁ ≤ C := le_trans (le_max_left _ _) hC
  have c₂ : C₂ ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC
  have c₃ : C₃ ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC
  refine (k₁ C c₁).union ((k₂ C c₂).union (k₃ C c₃) fun _ _ _ _ _ h => h) ?_
  intro V curve start finish _ h
  have hlo : C ≤ weightLo N V curve start finish := le_min h.1 h.2
  by_cases hr : 8 * weightLo N V curve start finish ≤ weightHi N V curve start finish
  · exact Or.inl ⟨hlo, hr⟩
  · have hr' : weightHi N V curve start finish ≤ 9 * weightLo N V curve start finish := by
      have h0 : 0 ≤ weightLo N V curve start finish :=
        le_trans (le_trans (le_of_lt hC₁) c₁) hlo
      linarith
    by_cases hs : S₀ ≤ weightHi N V curve start finish - weightLo N V curve start finish
    · exact Or.inr (Or.inl ⟨hlo, hr', hs⟩)
    · exact Or.inr (Or.inr ⟨hlo, hr', by linarith⟩)

end Hilbert16.PowerAnnuli
