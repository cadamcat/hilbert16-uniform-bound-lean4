import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.TerminalModels.AnnulusBands
import Hilbert16.TerminalModels.AnnulusDefs
import Hilbert16.TerminalModels.AnnulusZones
import Hilbert16.TerminalModels.LaterFrameBasic
import Hilbert16.TerminalModels.Pending.LaterFrameSubdivision
/-! # Later frames for monomial annuli

The exponent list, the larger analytic room of the factor and the resonant
rate margin are fixed first. For a later tolerance, the part of the annulus
where every generator is small keeps the annulus, with the factor error
controlled by Cauchy bounds on the larger room; the parts where one generator
is not small are cut, after the rational weighting that makes that generator
a function of the state alone, into finitely many boxes.
Source: 09-subdivision.tex:233–254,597–650.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- An annulus passes to any piece that keeps the coordinate and the scalar
and sits inside the old region. Source: 09-subdivision.tex:233–254. -/
def annulusForm_restrict {P Q : ScalarIdentityPiece A} {ε : ℝ}
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (N : AnnulusForm P ε) :
    AnnulusForm Q ε where
  profiles := N.profiles
  factor := N.factor
  amplitude := N.amplitude
  clockPower := N.clockPower
  statePower := N.statePower
  amplitude_nonzero := fun x hx => N.amplitude_nonzero x (hsub hx)
  positive_state := fun x hx => by
    rw [hcoord]
    exact N.positive_state x (hsub hx)
  normalized := N.normalized
  profile_only := N.profile_only
  bounds := fun x hx => by
    rw [hcoord]
    exact N.bounds x (hsub hx)
  identity := fun x hx => by
    rw [hcoord, hscalar]
    exact N.identity x (hsub hx)

/-- A monomial annulus with a resonant rate margin has one frame before every
later tolerance. Source: 09-subdivision.tex:233–254 (smallness of the
generators and of the factor error from Cauchy bounds on larger boxes),
597–650 (the rate margin and the threshold fixed before the new smallness). -/
theorem annulus_later_frame {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) (N : AnnulusForm P ε) (hN : N.Regular) (hatlas : P.HasLiteralChartAtlas)
    {rateMargin : ℝ} (hrateMargin : 0 < rateMargin)
    (hno_second : N.statePower = 1 → N.clockPower = 0 →
      ∀ x ∈ P.region, ∀ q, N.profiles.clockPower q ≠ 0 →
        rateMargin ≤ |(N.profiles.clockPower q : ℝ) +
          (N.profiles.statePower q : ℝ) * N.amplitude (fun i => x (Fin.castAdd 2 i))|)
    (hrate : N.statePower = 1 → N.clockPower = 0 →
      ∀ x ∈ P.region,
        4 * ε * |N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ rateMargin ∧
        ∀ q, N.profiles.clockPower q ≠ 0 →
          4 * ε * |(N.profiles.statePower q : ℝ) *
            N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ rateMargin) :
    HasLaterFrame P ε := by
  obtain ⟨κ, hκ, D, hD⟩ := annulus_zone_split hε hε4 N hN hatlas
  refine hasLaterFrame_of_subdivision D (fun k => ?_)
  rcases hD k with h | ⟨hsub, hcoord, hscalar, hres⟩
  · exact h
  · let M := annulusForm_restrict hsub hcoord hscalar N
    have hM : M.Regular := hN
    refine annulus_nonresonant_later_frame hε hε4 M hM (hatlas.mono_eq hsub hcoord) hκ ?_ hrateMargin
      (fun h1 h2 x hx q hq => hno_second h1 h2 x (hsub hx) q hq)
      (fun h1 h2 x hx => hrate h1 h2 x (hsub hx))
    intro h1 h2 x hx
    have h := hres x hx h1 h2
    unfold annulusStateRate annulusResonantRate at h ⊢
    rw [hcoord]
    exact h

end Hilbert16.TerminalModels
