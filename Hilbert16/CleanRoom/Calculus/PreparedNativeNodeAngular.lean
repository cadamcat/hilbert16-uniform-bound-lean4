import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PreparedAngularComponents
import Hilbert16.CleanRoom.Calculus.PreparedAngularModulus
import Hilbert16.CleanRoom.Calculus.PreparedDeterminationJets
import Hilbert16.CleanRoom.Calculus.PreparedNativeAngularEstimates
/-! # Angular control of a single actual logarithm -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The remainders for one native node apply also to the terminal
node, where there is no later gap to estimate.
Source: `02-flags.tex:352–365,389–404,532–552`. -/
theorem BandDetermination.nativeNodeAngular_of_curvature (D : BandDetermination P)
    (retained : D.domain ⊆ P.domain)
    (background : ∀ i, AnalyticOnNhd ℂ (fun z => D.background z i) D.domain)
    {u v K width δ : ℝ} (past : P.start < u)
    (realBackground : ∀ᶠ t : ℝ in 𝓝 u, ∀ i, D.background t i = (P.referenceBackground t i : ℂ))
    (segment : ∀ t ∈ uIcc 0 v, (u : ℂ) + Complex.I * t ∈ D.domain)
    (i : Fin m) (power : ℕ) {bandSpeed : ℝ}
    (valueLarge : 1 ≤ P.referenceLog i u)
    (rateLower : P.referenceLog i u / 2 ≤ P.rate i u)
    (bandRate : P.referenceLog i u / 2 ≤ bandSpeed)
    (Knonnegative : 0 ≤ K) (widthNonnegative : 0 ≤ width) (errorNonnegative : 0 ≤ δ)
    (angularWidth : |v| ≤ width / bandSpeed)
    (polylog : (1 + Real.log (P.referenceLog i u)) ^ power ≤ δ * P.referenceLog i u)
    (curvature : ∀ t ∈ uIcc 0 v, ‖iteratedDeriv 2 (D.logarithm i) ((u : ℂ) + Complex.I * t)‖ ≤
      K * P.referenceLog i u * (1 + Real.log (P.referenceLog i u)) ^ power) :
    let z := (u : ℂ) + Complex.I * (v : ℂ)
    let error := 4 * K * (width ^ 2 + width + 1) * δ
    |(D.logarithm i z).re - P.referenceLog i u| ≤ error ∧
    |(D.logarithm i z).im - v * P.rate i u| ≤ error * |v| * P.rate i u ∧
    |fderiv ℝ (fun w => (D.logarithm i w).im) z Complex.I - P.rate i u| ≤ error * P.rate i u ∧
      |fderiv ℝ (fun w => (D.logarithm i w).re) z Complex.I| ≤ error * P.rate i u := by
  intro z error
  have realHit : (u : ℂ) ∈ D.domain := by simpa using segment 0 left_mem_uIcc
  have analytic := BandDetermination.analytic_logs_of_background D retained background i
  have realValue := BandDetermination.logarithm_ofReal D past realHit realBackground.self_of_nhds i
  have realSpeed := BandDetermination.deriv_eq_rate D retained background past realHit realBackground i
  have node := holomorphic_verticalTaylor_components D.domain_open analytic segment curvature realValue realSpeed
  have pays := angularRemainder_of_polylog power valueLarge valueLarge (le_refl _) rateLower rateLower
    bandRate Knonnegative widthNonnegative errorNonnegative angularWidth polylog
  have payReal : 4 * K * width ^ 2 * δ ≤ error := by
    dsimp only [error]
    have h := mul_nonneg (show 0 ≤ 4 * K * δ by positivity) (show 0 ≤ width + 1 by linarith)
    nlinarith only [h]
  have payPhase : 4 * K * width * δ ≤ error := by
    dsimp only [error]
    have h := mul_nonneg (show 0 ≤ 4 * K * δ by positivity) (show 0 ≤ width ^ 2 + 1 by positivity)
    nlinarith only [h]
  have speedNonnegative : 0 ≤ P.rate i u := by linarith only [valueLarge, rateLower]
  have speedBudget := pays.2.1.trans (mul_le_mul_of_nonneg_right payPhase speedNonnegative)
  have phaseExpense := mul_le_mul_of_nonneg_right speedBudget (abs_nonneg v)
  exact ⟨node.1.trans (pays.1.trans payReal), node.2.1.trans (by linarith only [phaseExpense]),
    node.2.2.1.trans speedBudget, node.2.2.2.trans speedBudget⟩

#print axioms BandDetermination.nativeNodeAngular_of_curvature

end Hilbert16.CleanRoom
