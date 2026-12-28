import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ClockBounds
import Hilbert16.TerminalAnnuli.L2Cancelled
import Hilbert16.TerminalAnnuli.L2SpecData
import Hilbert16.TerminalAnnuli.L2TrimDecay
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
/-!
# Main-kernel cancelled amplitudes via decay and displacement

Right amplitudes of the main kernel sit at the inner point `θR−Δ` in
cancelled form. The underlying profile is decayed (`B₀·exp(-(m/4)Δ)`)
and cancellation costs `exp(βmax·Z)` for displacement `|z| ≤ Z`.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Finset Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Cancelled main-kernel right amplitudes. -/
theorem l2_main_right_le (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (A0c : ℝ) (m : ℝ) (hm : 0 < m) (hsep : ∀ j, m ≤ |l2Rate C N A0c j|)
    (βmax : ℝ) (hβmax : 0 < βmax)
    (hβ : ∀ j, |(((N.profiles.statePower j : ℚ)) : ℝ)| ≤ βmax)
    (A0 : ℝ) (hδ : |A0 - A0c| < m / (2 * βmax))
    (p : Space a) (W Fv : ℝ → ℝ) (ε₀ B₀ : ℝ) (hB₀ : 0 ≤ B₀)
    (θL θR Δ vL' L' z Z : ℝ)
    (hW : ∀ ϑ ∈ Icc θL θR, HasDerivAt W (A0 * Fv ϑ) ϑ)
    (hF : ∀ ϑ ∈ Icc θL θR, |Fv ϑ - 1| ≤ ε₀)
    (hsmall : ∀ j, |(((N.profiles.statePower j : ℚ)) : ℝ) * A0| * ε₀ ≤ (m / 2) / 2)
    (hendR : ∀ j ∉ l2LeftSet C N A0c,
      |clockProfiles
        (fun j => ((C.sign * N.profiles.clockPower j : ℚ) : ℝ))
        (fun j => ((N.profiles.statePower j : ℚ) : ℝ))
        (annulusChi N p) W θR j| ≤ B₀)
    (hz : W (θR - Δ) - vL' - A0 * L' = z) (hZ : |z| ≤ Z)
    (hΔ : 0 < Δ) (hlen : θL ≤ θR - Δ)
    (j : Fin N.profiles.count) (hj : j ∉ l2LeftSet C N A0c) :
    |annulusChi N p j *
      Real.exp (((C.sign * N.profiles.clockPower j : ℚ) : ℝ) * (θR - Δ) +
        (((N.profiles.statePower j : ℚ)) : ℝ) * vL' +
        (((N.profiles.statePower j : ℚ)) : ℝ) * (A0 * L'))| ≤
      B₀ * Real.exp (-(m / 4) * Δ) * Real.exp (βmax * Z) := by
  have hdec : |clockProfiles
      (fun j => ((C.sign * N.profiles.clockPower j : ℚ) : ℝ))
      (fun j => ((N.profiles.statePower j : ℚ) : ℝ))
      (annulusChi N p) W (θR - Δ) j| ≤ B₀ * Real.exp (-(m / 4) * Δ) :=
    l2_trimmed_right_le C N A0c m hm hsep βmax hβmax hβ A0 hδ p W Fv ε₀ B₀
      θL θR Δ hW hF hsmall hendR hΔ hlen j hj
  have hβj : |(((N.profiles.statePower j : ℚ)) : ℝ)| ≤ βmax := hβ j
  have hprof : |annulusChi N p j *
      Real.exp (((C.sign * N.profiles.clockPower j : ℚ) : ℝ) * (θR - Δ) +
        (((N.profiles.statePower j : ℚ)) : ℝ) * W (θR - Δ))| ≤
      B₀ * Real.exp (-(m / 4) * Δ) := hdec
  have hle := l2_cancelled_amp_le (annulusChi N p j)
    (((C.sign * N.profiles.clockPower j : ℚ) : ℝ) * (θR - Δ))
    (((N.profiles.statePower j : ℚ)) : ℝ)
    vL' (W (θR - Δ)) A0 L' z hz βmax hβj _ hprof
  have hexp_le : Real.exp (βmax * |z|) ≤ Real.exp (βmax * Z) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hZ hβmax.le
  have hnn : 0 ≤ B₀ * Real.exp (-(m / 4) * Δ) :=
    mul_nonneg hB₀ (Real.exp_pos _).le
  have hfin : B₀ * Real.exp (-(m / 4) * Δ) * Real.exp (βmax * |z|) ≤
      B₀ * Real.exp (-(m / 4) * Δ) * Real.exp (βmax * Z) :=
    mul_le_mul_of_nonneg_left hexp_le hnn
  linarith [hle, hfin]

#print axioms l2_main_right_le

end Hilbert16.TerminalAnnuli
