import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.Pending.GoodSlopeOfPhase
import Hilbert16.Separation.RateDefects
/-! # A small slope for the good contour

The real vertical derivative and the path defect control the
horizontal derivative of the angular phase. Differentiate the
good-contour equation at this point, retaining the rate in the
lower bound on the vertical derivative.
Source: `02-flags.tex:355–364,581–597`, `03-separation.tex:270–294`,
`04-calculus.tex:101–127,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology
open private band_logarithm_diff rate_differentiable abs_lateralSign fderiv_dir_expand
  sin_ge_half_of_cos_le_half hasDerivAt_good_path from Hilbert16.Separation.Pending.GoodSlopeOfPhase

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {s : Bool} {j : Fin m} {u : ℝ} {z : ℂ}

private theorem horizontalPhase (hit : z ∈ (G.room s j).domain)
    (accurate : G.error.value z.re ≤ 1 / 1024)
    (small : ‖pathDefect ((G.determination s j).logarithm j) z‖ ≤ P.rate j z.re / 1024) :
    |fderiv ℝ (fun w => ((G.determination s j).logarithm j w).im) z 1| ≤ P.rate j z.re / 512 := by
  let L := (G.determination s j).logarithm j
  have diff := band_logarithm_diff G hit j
  have re : fderiv ℝ (fun w => (L w).re) z Complex.I = (fderiv ℝ L z Complex.I).re := by
    have d : HasFDerivAt (fun w => (L w).re) (Complex.reCLM.comp (fderiv ℝ L z)) z :=
      Complex.reCLM.hasFDerivAt.comp z diff.hasFDerivAt
    rw [d.fderiv]
    rfl
  have im : fderiv ℝ (fun w => (L w).im) z 1 = (fderiv ℝ L z 1).im := by
    have d : HasFDerivAt (fun w => (L w).im) (Complex.imCLM.comp (fderiv ℝ L z)) z :=
      Complex.imCLM.hasFDerivAt.comp z diff.hasFDerivAt
    rw [d.fderiv]
    rfl
  have up := (G.vertical_real_speed s j j z le_rfl hit).trans
    (mul_le_mul_of_nonneg_right accurate (G.rates_positive s j _ hit.1).le)
  have pay := (Complex.abs_re_le_norm (pathDefect L z)).trans small
  rw [pathDefect, Complex.sub_re, Complex.I_mul_re] at pay
  rw [im]
  rw [re] at up
  exact abs_le.mpr ⟨by linarith [(abs_le.mp pay).1, (abs_le.mp up).2],
    by linarith [(abs_le.mp pay).2, (abs_le.mp up).1]⟩

set_option maxHeartbeats 1500000 in
theorem fringeSlope (past : (G.room s j).start < u) (accurate : G.error.value u ≤ 1 / 1024)
    (large : 2 * G.epsilon j ≤ P.rate j u)
    (small : ‖pathDefect ((G.determination s j).logarithm j)
      (atHeight s u ((G.room s j).good u))‖ ≤ P.rate j u / 1024) :
    |deriv (G.room s j).good u| ≤ 1 / 128 := by
  let R := G.room s j
  let γ (t) := atHeight s t (R.good t)
  let f (z) := ((G.determination s j).logarithm j z).im
  let x := fderiv ℝ f (γ u) 1
  let y := fderiv ℝ f (γ u) Complex.I
  let a := deriv R.good u
  let r := P.rate j u
  have r0 : 0 < r := G.rates_positive s j u past
  have eps := G.epsilon_positive j
  have hit : γ u ∈ R.domain := good_height_mem_band R past
  have clock : (γ u).re = u := atHeight_re _ _ _
  have hor : |x| ≤ r / 512 := by
    simpa only [clock] using horizontalPhase (G := G) hit (by rw [clock]; exact accurate) (by rw [clock]; exact small)
  have speed := G.angular_speed s j j (γ u) le_rfl hit
  rw [clock] at speed
  have vert : r / 2 ≤ |y| := by
    refine le_trans ?_ (le_abs_self y)
    change |y - r| ≤ G.error.value u * r at speed
    linarith [(abs_le.mp speed).1, mul_le_mul_of_nonneg_right accurate r0.le]
  let w := x + lateralSign s * a * y
  have phase : HasDerivAt (fun t => f (γ t)) w u := by
    have df : DifferentiableAt ℝ f (γ u) := Complex.imCLM.differentiableAt.comp _ (band_logarithm_diff G hit j)
    have h := df.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_good_path G s j past)
    rw [fderiv_dir_expand] at h
    exact h
  have equation : (fun t => Real.cos (f (γ t))) =ᶠ[𝓝 u] (fun t => G.epsilon j * (P.rate j t)⁻¹) := by
    filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr past)] with t ht
    rw [← div_eq_mul_inv]
    exact G.good_equation s j t ht
  have left : HasDerivAt (fun t => Real.cos (f (γ t))) (-Real.sin (f (γ u)) * w) u :=
    (Real.hasDerivAt_cos _).comp u phase
  have right := ((rate_differentiable P j u).hasDerivAt.inv r0.ne').const_mul (G.epsilon j)
  have eq := congrArg (fun t : ℝ => |t|) ((left.congr_of_eventuallyEq equation.symm).unique right)
  simp only [abs_mul, abs_neg, abs_div, abs_of_pos eps, abs_pow, abs_of_pos (G.rates_positive s j u past)] at eq
  have sin := sin_ge_half_of_cos_le_half (G.good_equation s j u past)
    (div_nonneg eps.le r0.le) ((div_le_iff₀ r0).mpr (by linarith))
  have ratio : |deriv (P.rate j) u| / r ^ 2 ≤ 1 / 1024 := (div_le_iff₀ (sq_pos_of_pos r0)).mpr
    ((G.second_rate_small s j j u past).trans (mul_le_mul_of_nonneg_right accurate (sq_nonneg _)))
  have along : |w| ≤ r / 1024 := by
    have le := mul_le_mul_of_nonneg_right sin (abs_nonneg w)
    change 1 / 2 * |w| ≤ |Real.sin (f (γ u))| * |w| at le
    rw [eq] at le
    linarith [mul_le_mul_of_nonneg_left ratio eps.le]
  have pay : |a| * |y| ≤ |w| + |x| := by
    have bound := abs_sub w x
    rw [show w - x = lateralSign s * a * y by unfold w; ring, abs_mul, abs_mul, abs_lateralSign, one_mul] at bound
    exact bound
  apply (mul_le_mul_iff_left₀ r0).mp
  change |a| * r ≤ _
  linarith [mul_le_mul_of_nonneg_left vert (abs_nonneg a)]

#print axioms fringeSlope

end Hilbert16.CleanRoom.Route
