import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Long.LongCoverMain
import Hilbert16.PowerAnnuli.Short.ShortCover
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# Covers by short and long passages

Short passages are covered by the short annular letters; long passages by the
trimmed zero-base one-rate letters. Together they cover every subarc with
bounded coefficient and bounded state ratio. The tolerance depends only on
the frame; the length, coefficient and ratio bounds are arbitrary.
Source: 10-terminal.tex:76-95, 160-194, 386-398, 430-468.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint 
open Hilbert16.TerminalAnnuli hiding LiteralChartPresentation

/-- Short passages of annulus data with time power one, uniformly in the
length, coefficient and ratio bounds. The transfer of the normalized
equation is real analytic near every realized argument: real perturbations
of size fixed by the bounds keep the real trajectory and its profiles in the
frame room, where analytic dependence applies; finitely many balls with
doubled room cover the compact closure of the realized arguments.
Source: 10-terminal.tex:76-95, 160-194. -/
theorem annulus_short_cover (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 →
        LiteralChartPresentation P → ∀ Λ B R : ℝ, 0 < Λ → 0 < B → 1 ≤ R →
        CoversClass P (ShortClass N Λ B R) :=
  annulus_short_cover_proof F

/-- Long passages of annulus data with time power one: trims of a fixed
logarithmic length at both ends (short passages) bring the coefficient layer
and the decaying profiles into the rooms of finitely many zero-base one-rate
library specs, whose input and parameter boxes cover the compact set of
realized trimmed states and ordinary arguments; the letter is the two trims
around the one-rate library kernel. The length threshold depends on the
library rooms of the piece.
Source: 10-terminal.tex:160-194, 386-398, 430-468. -/
theorem annulus_long_cover (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 →
        LiteralChartPresentation P → ∀ B R : ℝ, 0 < B → 1 ≤ R →
        ∃ Λ₀ : ℝ, 0 < Λ₀ ∧ CoversClass P (LongClass N Λ₀ B R) :=
  annulus_long_cover_proof F

/-- Subarcs with bounded coefficient and bounded state ratio are short or
long passages. -/
theorem short_long_cover (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 →
        LiteralChartPresentation P → ∀ B R : ℝ, 0 < B → 1 ≤ R →
        CoversClass P (fun V curve start finish =>
          |coefAt N V (curve start)| ≤ B ∧ |coefAt N V (curve finish)| ≤ B ∧
          R⁻¹ ≤ stateAt P V (curve finish) / stateAt P V (curve start) ∧
          stateAt P V (curve finish) / stateAt P V (curve start) ≤ R) := by
  obtain ⟨η₁, hη₁, hS⟩ := annulus_short_cover F
  obtain ⟨η₂, hη₂, hL⟩ := annulus_long_cover F
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
  intro d a A P ε hε hη N hfit hc L B R hB hR
  obtain ⟨Λ₀, hΛ₀, hlong⟩ := hL hε (le_trans hη (min_le_right _ _)) N hfit hc L B R hB hR
  have hshort := hS hε (le_trans hη (min_le_left _ _)) N hfit hc L Λ₀ B R hΛ₀ hB hR
  refine CoversClass.union hshort hlong fun V curve start finish _ h => ?_
  obtain ⟨h1, h2, h3, h4⟩ := h
  by_cases hlen : Λ₀ ≤ logLength P V curve start finish
  · exact Or.inr ⟨hlen, h1, h2, h3, h4⟩
  · exact Or.inl ⟨le_of_lt (lt_of_not_ge hlen), h1, h2, h3, h4⟩

end Hilbert16.PowerAnnuli
