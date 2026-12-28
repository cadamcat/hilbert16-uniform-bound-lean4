import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.SourceDefects
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialChartVerticalCoordinates
import Hilbert16.PackageProofs.PathEstimates.HorizontalPhase
/-! # The horizontal phase bound for a holomorphic determination -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PackageProofs.PathEstimates

/-- The selected chart's holomorphic logarithms have zero anti-holomorphic
defect. The vertical real-speed estimate therefore supplies the horizontal
phase bound on the same angular range.
Source: `02-flags.tex:389–407,535–552` and `03-separation.tex:174–178`. -/
theorem initialPath_horizontalPhase_of_analytic {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    (H : PathEstimatesBase P D N width start)
    (analytic : ∀ sign j, AnalyticOnNhd ℂ ((D sign j).logarithm j) (D sign j).domain) :
    ∀ sign j, ∃ c U : ℝ, ∀ z, z ∈ angularRange P j width start → U < z.re →
      |fderiv ℝ (fun w => ((D sign j).logarithm j w).im) z 1| ≤
        Real.exp (c * P.referenceLog j z.re) := by
  apply horizontal_phase_of_logarithm_defect H.error H.constant_positive
    (fun _ _ hz => hz.1) H.determination_domain H.positive
    (fun i u hu => (H.first_bounds i u hu).2)
    (fun sign j z hz => H.vertical_real_speed sign j j z le_rfl hz)
  intro sign j
  refine ⟨0, start, fun z hz _ => ?_⟩
  let L := (D sign j).logarithm j
  have derivative := sub_eq_zero.mp
    (analyticPathSourceDefect_zero (analytic sign j z (H.determination_domain sign j hz)))
  have zero : fderiv ℝ L z 1 + Complex.I * fderiv ℝ L z Complex.I = 0 := by
    change fderiv ℝ L z Complex.I = Complex.I * fderiv ℝ L z 1 at derivative
    rw [derivative, ← mul_assoc, Complex.I_mul_I]
    ring
  change ‖fderiv ℝ L z 1 + Complex.I * fderiv ℝ L z Complex.I‖ ≤ _
  rw [zero, norm_zero]
  exact (Real.exp_pos _).le

#print axioms initialPath_horizontalPhase_of_analytic

end Hilbert16.FramePolynomial.ChartRoomAssembly
