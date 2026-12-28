import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.PowerAnnuli.NearRootBase
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# Analyticity of the near-root factor argument

The map `(ω', χ', Y, z) ↦ (ω'/s₀, (Y + χ') z^β, 0)` is complex analytic where
the state lies in the disk `|z - 1| < 1/2`, inside the slit plane.
Source: 10-terminal.tex:404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC)
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

private theorem proj_analyticAt {n : ℕ} (i : Fin n) (w : ComplexSpace n) :
    AnalyticAt ℂ (fun v : ComplexSpace n => v i) w :=
  (ContinuousLinearMap.proj (R := ℂ) i).analyticAt w

private theorem mem_slitPlane_of_mem_ball_half {z : ℂ}
    (hz : z ∈ ball (1 : ℂ) (1 / 2)) : z ∈ Complex.slitPlane :=
  Complex.ball_one_subset_slitPlane (ball_subset_ball (by norm_num) hz)

private theorem cpow_analyticAt {n : ℕ} (w : ComplexSpace (n + 1))
    (hw : w (Fin.last n) ∈ ball (1 : ℂ) (1 / 2)) (c : ℂ) :
    AnalyticAt ℂ (fun v : ComplexSpace (n + 1) => v (Fin.last n) ^ c) w := by
  have hbase : AnalyticAt ℂ (fun v : ComplexSpace (n + 1) => v (Fin.last n)) w :=
    proj_analyticAt (Fin.last n) w
  have hexp : AnalyticAt ℂ (fun _ : ComplexSpace (n + 1) => c) w :=
    analyticAt_const
  have hslit : w (Fin.last n) ∈ Complex.slitPlane :=
    mem_slitPlane_of_mem_ball_half hw
  exact hbase.cpow hexp hslit

/- Proof sketch. Use `analyticAt_pi_iff` (a map into `Fin n → ℂ` is analytic iff
every coordinate is) and split the index with `Fin.addCases` twice. Ordinary
coordinates: `(s₀⁻¹ : ℂ) * w i'`, a constant times a coordinate projection
(`ContinuousLinearMap.proj`, `analyticAt_const.mul`). Profile coordinates:
`(w i₁ + w i₂) * w last ^ (β : ℂ)`: sums of projections times
`AnalyticAt.cpow` (base `w last`, constant exponent), whose side condition
`w last ∈ Complex.slitPlane` follows from `‖w last - 1‖ < 1/2` (real part
`> 1/2 > 0`, `Complex.mem_slitPlane_of_pos_re` or similar). State
coordinate: constant `0`. -/
theorem nearRootArg_analyticAt (N : AnnulusData P ε) (s₀ : ℝ)
    (w : ComplexSpace (nrOrdCount N + N.profiles.count + 1))
    (hw : w (Fin.last _) ∈ ball (1 : ℂ) (1 / 2)) :
    AnalyticAt ℂ (nearRootArg N s₀) w := by
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simp only [nearRootArg, Fin.append_left, Pi.smul_apply, smul_eq_mul]
      exact analyticAt_const.mul (proj_analyticAt _ w)
    · simp only [nearRootArg, Fin.append_left, Fin.append_right]
      exact ((proj_analyticAt _ w).add (proj_analyticAt _ w)).mul
        (cpow_analyticAt w hw (((N.profiles.statePower i₂ : ℝ)) : ℂ))
  · simp only [nearRootArg, Fin.append_right]
    exact analyticAt_const

end Hilbert16.PowerAnnuli
