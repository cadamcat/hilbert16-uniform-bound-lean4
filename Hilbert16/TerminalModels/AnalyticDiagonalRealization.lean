import Hilbert16.TerminalModels.AnalyticDiagonal
import Hilbert16.TerminalModels.CoordinateEuler
import Hilbert16.TerminalModels.DiagonalWords
import Hilbert16.TerminalModels.MultilinearCoordinates
import Hilbert16.TerminalModels.SeriesMultipliers
/-! # Rational diagonal decomposition of actual analytic functions -/

noncomputable section

namespace Hilbert16.TerminalModels

open scoped BigOperators Topology
open Filter

universe u

variable {𝕜 : Type u} [RCLike 𝕜] {n : ℕ}

/-- A supplied Taylor series fixes the actual primitive and resonance sums,
retaining their coefficient identities and physical resonance invariants.
Source: 10-terminal.tex:97–122. -/
theorem analytic_diagonal_realizes_series (f : (Fin n → 𝕜) → 𝕜)
    (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜) (hp : HasFPowerSeriesAt f p 0)
    (r : Fin n → ℚ) (lam : ℚ) :
    let H := (analyticDiagonalPrimitiveSeries p r lam).sum
    let R := (analyticDiagonalResonanceSeries p r lam).sum
    AnalyticAt 𝕜 H 0 ∧ AnalyticAt 𝕜 R 0 ∧
      (∀ᶠ x in 𝓝 0,
        f x = (lam : 𝕜) * H x +
          fderiv 𝕜 H x (eulerDirection (fun j => (r j : 𝕜)) x) + R x ∧
        fderiv 𝕜 R x (eulerDirection (fun j => (r j : 𝕜)) x) = -(lam : 𝕜) * R x) ∧
      (lam = 0 → H 0 = 0) := by
  let P := analyticDiagonalPrimitiveSeries p r lam
  let Q := analyticDiagonalResonanceSeries p r lam
  have hPpos : 0 < P.radius := analyticDiagonalPrimitiveSeries_radius_pos p hp.radius_pos r lam
  have hQpos : 0 < Q.radius := analyticDiagonalResonanceSeries_radius_pos p hp.radius_pos r lam
  have hP : HasFPowerSeriesAt P.sum P 0 := (P.hasFPowerSeriesOnBall hPpos).hasFPowerSeriesAt
  have hQ : HasFPowerSeriesAt Q.sum Q 0 := (Q.hasFPowerSeriesOnBall hQpos).hasFPowerSeriesAt
  refine ⟨hP.analyticAt, hQ.analyticAt, ?_, ?_⟩
  · filter_upwards [hp.eventually_hasSum, hP.eventually_hasSum, hQ.eventually_hasSum,
      Metric.eball_mem_nhds (0 : Fin n → 𝕜) hPpos,
      Metric.eball_mem_nhds (0 : Fin n → 𝕜) hQpos] with x hfx hPx hQx hxP hxQ
    simp only [zero_add] at hfx hPx hQx
    have hxP' : ‖x‖ₑ < P.radius := by
      simpa only [Metric.mem_eball, edist_zero_right] using hxP
    have hxQ' : ‖x‖ₑ < Q.radius := by
      simpa only [Metric.mem_eball, edist_zero_right] using hxQ
    have hEP := coordinateSeries_hasSum_euler p (diagonalPrimitiveMultiplier r lam)
      (fun j => (r j : 𝕜)) x hxP'
    have hEQ := coordinateSeries_hasSum_euler p (diagonalResonanceMultiplier r lam)
      (fun j => (r j : 𝕜)) x hxQ'
    constructor
    · have hcombined := ((hPx.const_smul (lam : 𝕜)).add hEP).add hQx
      have hsame : HasSum (fun m => p m (fun _ => x))
          ((lam : 𝕜) • P.sum x +
            fderiv 𝕜 P.sum x (eulerDirection (fun j => (r j : 𝕜)) x) + Q.sum x) :=
        hcombined.congr_fun (fun m => by
          simpa only [smul_eq_mul] using analytic_diagonal_coefficient_identity p r lam m (fun _ => x))
      simpa only [smul_eq_mul] using hfx.unique hsame
    · have hscaled := hQx.const_smul (-(lam : 𝕜))
      have hsame : HasSum
          (fun m => coordinateEulerSeries p (diagonalResonanceMultiplier r lam)
            (fun j => (r j : 𝕜)) m (fun _ => x)) (-(lam : 𝕜) • Q.sum x) :=
        hscaled.congr_fun (fun m => by
          simpa only [smul_eq_mul] using
            analytic_diagonal_resonance_euler_coefficients p r lam m (fun _ => x))
      simpa only [smul_eq_mul, Q, analyticDiagonalResonanceSeries] using hEQ.unique hsame
  · intro hlam
    have hconst := hP.coeff_zero (fun i => Fin.elim0 i)
    have hzero : P 0 (fun i => Fin.elim0 i) = 0 := by
      simp [P, analyticDiagonalPrimitiveSeries, coordinateSeries, coordinateExpansion,
        diagonalPrimitiveMultiplier, diagonalWordWeight, hlam]
    exact hconst.symm.trans hzero

/-- Rational diagonal inversion gives actual analytic functions with their
Fréchet Euler derivatives. The identities hold on a common neighborhood,
before any physical endpoint ties are imposed.
Source: 10-terminal.tex:97–122. -/
theorem analytic_diagonal_decomposition (f : (Fin n → 𝕜) → 𝕜)
    (hf : AnalyticAt 𝕜 f 0) (r : Fin n → ℚ) (lam : ℚ) :
    ∃ H R : (Fin n → 𝕜) → 𝕜, AnalyticAt 𝕜 H 0 ∧ AnalyticAt 𝕜 R 0 ∧
      (∀ᶠ x in 𝓝 0,
        f x = (lam : 𝕜) * H x +
          fderiv 𝕜 H x (eulerDirection (fun j => (r j : 𝕜)) x) + R x ∧
        fderiv 𝕜 R x (eulerDirection (fun j => (r j : 𝕜)) x) = -(lam : 𝕜) * R x) ∧
      (lam = 0 → H 0 = 0) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨(analyticDiagonalPrimitiveSeries p r lam).sum,
    (analyticDiagonalResonanceSeries p r lam).sum,
    analytic_diagonal_realizes_series f p hp r lam⟩

#print axioms analytic_diagonal_realizes_series
#print axioms analytic_diagonal_decomposition

end Hilbert16.TerminalModels
