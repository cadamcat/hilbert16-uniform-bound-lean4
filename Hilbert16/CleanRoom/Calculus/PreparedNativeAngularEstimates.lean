import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PreparedAngularComponents
import Hilbert16.CleanRoom.Calculus.PreparedAngularModulus
import Hilbert16.CleanRoom.Calculus.PreparedDeterminationJets
/-! # Angular errors of the actual native logarithms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- On an actual native vertical segment the real logarithm and its
speed anchor the complex Taylor estimates. The signed difference is
estimated directly on the same determination. Source:
`02-flags.tex:352–365,389–404,532–552`. -/
theorem BandDetermination.nativeAngularEstimates_of_curvature (D : BandDetermination P)
    (retained : D.domain ⊆ P.domain)
    (background : ∀ i, AnalyticOnNhd ℂ (fun z => D.background z i) D.domain)
    {u v K width δ : ℝ} (past : P.start < u)
    (realBackground : ∀ᶠ t : ℝ in 𝓝 u, ∀ i, D.background t i = (P.referenceBackground t i : ℂ))
    (segment : ∀ t ∈ uIcc 0 v, (u : ℂ) + Complex.I * t ∈ D.domain)
    (i l : Fin m) (power : ℕ) {bandSpeed : ℝ}
    (valueLarge : 1 ≤ P.referenceLog i u)
    (gapLarge : 1 ≤ P.referenceLog i u - P.referenceLog l u)
    (laterPositive : 0 ≤ P.referenceLog l u)
    (rateLower : P.referenceLog i u / 2 ≤ P.rate i u)
    (gapRateLower : (P.referenceLog i u - P.referenceLog l u) / 2 ≤ P.rate i u - P.rate l u)
    (bandRate : P.referenceLog i u / 2 ≤ bandSpeed)
    (Knonnegative : 0 ≤ K) (widthNonnegative : 0 ≤ width) (errorNonnegative : 0 ≤ δ)
    (angularWidth : |v| ≤ width / bandSpeed)
    (polylog : (1 + Real.log (P.referenceLog i u)) ^ power ≤ δ * P.referenceLog i u)
    (curvature : ∀ t ∈ uIcc 0 v, ‖iteratedDeriv 2 (D.logarithm i) ((u : ℂ) + Complex.I * t)‖ ≤
      K * P.referenceLog i u * (1 + Real.log (P.referenceLog i u)) ^ power)
    (gapCurvature : ∀ t ∈ uIcc 0 v,
      ‖iteratedDeriv 2 (fun z => D.logarithm i z - D.logarithm l z) ((u : ℂ) + Complex.I * t)‖ ≤
        K * (P.referenceLog i u - P.referenceLog l u) *
          (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ power) :
    let z := (u : ℂ) + Complex.I * (v : ℂ)
    let error := 4 * K * (width ^ 2 + width + 1) * δ
    |(D.logarithm i z).re - P.referenceLog i u| ≤ error ∧
    |(D.logarithm i z).im - v * P.rate i u| ≤ error * |v| * P.rate i u ∧
    |(D.logarithm i z - D.logarithm l z).im - v * (P.rate i u - P.rate l u)| ≤
      error * |v| * (P.rate i u - P.rate l u) ∧
    |fderiv ℝ (fun w => (D.logarithm i w).im) z Complex.I - P.rate i u| ≤ error * P.rate i u ∧
    |fderiv ℝ (fun w => (D.logarithm i w).re) z Complex.I| ≤ error * P.rate i u := by
  intro z error
  let f := P.referenceLog i u
  let g := P.referenceLog i u - P.referenceLog l u
  let speed := P.rate i u
  let gapSpeed := P.rate i u - P.rate l u
  let B := K * f * (1 + Real.log f) ^ power
  let E := K * g * (1 + Real.log g) ^ power
  have realHit : (u : ℂ) ∈ D.domain := by simpa using segment 0 left_mem_uIcc
  have analytic (q : Fin m) : AnalyticOnNhd ℂ (D.logarithm q) D.domain :=
    BandDetermination.analytic_logs_of_background D retained background q
  have analyticGap : AnalyticOnNhd ℂ (fun w => D.logarithm i w - D.logarithm l w) D.domain :=
    fun w hit => (analytic i w hit).sub (analytic l w hit)
  have realValue (q : Fin m) : D.logarithm q (u : ℂ) = (P.referenceLog q u : ℂ) :=
    BandDetermination.logarithm_ofReal D past realHit realBackground.self_of_nhds q
  have realSpeed (q : Fin m) : deriv (D.logarithm q) (u : ℂ) = (P.rate q u : ℂ) :=
    BandDetermination.deriv_eq_rate D retained background past realHit realBackground q
  have gapValue : D.logarithm i (u : ℂ) - D.logarithm l (u : ℂ) = (g : ℂ) := by
    rw [realValue i, realValue l, Complex.ofReal_sub]
  have gapRate : deriv (fun w => D.logarithm i w - D.logarithm l w) (u : ℂ) = (gapSpeed : ℂ) := by
    have d := ((analytic i _ realHit).differentiableAt.hasDerivAt).sub
      ((analytic l _ realHit).differentiableAt.hasDerivAt)
    have exactDerivative : HasDerivAt (fun w => D.logarithm i w - D.logarithm l w)
        (deriv (D.logarithm i) (u : ℂ) - deriv (D.logarithm l) (u : ℂ)) (u : ℂ) := d
    rw [exactDerivative.deriv, realSpeed i, realSpeed l, Complex.ofReal_sub]
  have node := holomorphic_verticalTaylor_components D.domain_open (analytic i)
    segment curvature (realValue i) (realSpeed i)
  have difference := holomorphic_verticalTaylor_components D.domain_open analyticGap
    segment gapCurvature gapValue gapRate
  have pays := angularRemainder_of_polylog power valueLarge gapLarge (sub_le_self _ laterPositive)
    rateLower gapRateLower bandRate Knonnegative widthNonnegative errorNonnegative angularWidth polylog
  have payReal : 4 * K * width ^ 2 * δ ≤ error := by
    dsimp only [error]
    have h := mul_nonneg (show 0 ≤ 4 * K * δ by positivity) (show 0 ≤ width + 1 by linarith)
    nlinarith only [h]
  have payPhase : 4 * K * width * δ ≤ error := by
    dsimp only [error]
    have h := mul_nonneg (show 0 ≤ 4 * K * δ by positivity) (show 0 ≤ width ^ 2 + 1 by positivity)
    nlinarith only [h]
  have speedNonnegative : 0 ≤ speed := by dsimp only [speed]; linarith only [valueLarge, rateLower]
  have gapNonnegative : 0 ≤ gapSpeed := by dsimp only [gapSpeed]; linarith only [gapLarge, gapRateLower]
  have speedBudget := mul_le_mul_of_nonneg_right payPhase speedNonnegative
  have gapBudget := mul_le_mul_of_nonneg_right payPhase gapNonnegative
  have phaseExpense : B * |v| ^ 2 ≤ error * |v| * speed := by
    have h := mul_le_mul_of_nonneg_right (pays.2.1.trans speedBudget) (abs_nonneg v)
    dsimp only [B]
    linarith only [h]
  have differenceExpense : E * |v| ^ 2 ≤ error * |v| * gapSpeed := by
    have h := mul_le_mul_of_nonneg_right (pays.2.2.1.trans gapBudget) (abs_nonneg v)
    dsimp only [E, g]
    linarith only [h]
  exact ⟨node.1.trans (pays.1.trans payReal), node.2.1.trans phaseExpense,
    difference.2.1.trans differenceExpense, node.2.2.1.trans (pays.2.1.trans speedBudget),
    node.2.2.2.trans (pays.2.1.trans speedBudget)⟩

#print axioms BandDetermination.nativeAngularEstimates_of_curvature

end Hilbert16.CleanRoom
