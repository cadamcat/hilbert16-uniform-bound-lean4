import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests
/-! # Derivatives of the vector exponential ordinary return -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Hilbert16.Blueprint Hilbert16.OneRateLayers

open private probeInterpolant
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests

/-- A bounded exponential return has a common derivative bound wherever its
real exponent is at most one. -/
theorem norm_deriv_probeInterpolant_le {n : ℕ} (b x : Space n) {δ ρ Kb : ℝ}
    (hδ0 : 0 < δ) (hδρ : δ ≤ ρ) (hK0 : 0 ≤ Kb)
    (hx : ∀ j, |x j - b j| ≤ Kb) (τ : ℝ) (z : ℂ)
    (hexp : -δ * (z.re - τ) ≤ 1) :
    ‖deriv (probeInterpolant b x δ τ) z‖ ≤ Kb * Real.exp 1 * ρ := by
  have hd : HasDerivAt (probeInterpolant b x δ τ)
      (fun l => ((x l - b l : ℝ) : ℂ) *
        (Complex.exp (-(δ : ℂ) * (z - (τ : ℂ))) * (-(δ : ℂ)))) z := by
    refine hasDerivAt_pi.2 fun l => ?_
    have hlin : HasDerivAt (fun w : ℂ => -(δ : ℂ) * (w - (τ : ℂ))) (-(δ : ℂ)) z :=
      (((hasDerivAt_id' z).sub_const (τ : ℂ)).const_mul (-(δ : ℂ))).congr_deriv (by ring)
    exact ((hlin.cexp.const_mul ((x l - b l : ℝ) : ℂ)).const_add (b l : ℂ))
  have hre : (-(δ : ℂ) * (z - (τ : ℂ))).re = -δ * (z.re - τ) := by
    simp [Complex.mul_re]
  have hρ0 : 0 < ρ := hδ0.trans_le hδρ
  rw [hd.deriv]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  simp only [norm_mul, norm_neg, Complex.norm_exp, hre, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hδ0]
  have hE : Real.exp (-δ * (z.re - τ)) * δ ≤ Real.exp 1 * ρ :=
    mul_le_mul (Real.exp_le_exp.2 hexp) hδρ hδ0.le (Real.exp_pos _).le
  calc |x l - b l| * (Real.exp (-δ * (z.re - τ)) * δ)
      ≤ Kb * (Real.exp 1 * ρ) := mul_le_mul (hx l) hE (by positivity) hK0
    _ = Kb * Real.exp 1 * ρ := by ring

end Hilbert16.TerminalAtlas.InitialChartData
