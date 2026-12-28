import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledSideDomain
/-! # A harmonic weight over a good collar

The disc is centred at the target. Near its horizontal diameter
the bottom edge has the estimate from the transition. On the
remaining circular arc the weight has strictly negative real part.
Source: `03-separation.tex:959–1058`, `04-calculus.tex:407–429,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint

variable {s : Bool} {z v : ℂ} {r : ℝ}

def fringeGauge (s : Bool) (z : ℂ) (r : ℝ) (v : ℂ) : ℂ :=
  let t := (v - z) / (r : ℂ)
  (1 + 4 * (lateralSign s : ℂ) * Complex.I * t - 2 * t ^ 2) / 8

theorem fringeGauge_analytic (s : Bool) (z : ℂ) (r : ℝ) :
    AnalyticAt ℂ (fringeGauge s z r) v := by
  unfold fringeGauge
  dsimp only
  simp only [div_eq_mul_inv]
  fun_prop

theorem fringeGauge_center (s : Bool) (z : ℂ) (r : ℝ) : (fringeGauge s z r z).re = 1 / 8 := by
  norm_num [fringeGauge, div_eq_mul_inv]

theorem fringeGauge_real (s : Bool) (z : ℂ) (r : ℝ) (v : ℂ) :
    let y := signedHeight s (v - z) / r
    (fringeGauge s z r v).re = (1 - 4 * y + 4 * y ^ 2 - 2 * (‖v - z‖ / r) ^ 2) / 8 := by
  intro y
  let t := (v - z) / (r : ℂ)
  have size : ‖t‖ ^ 2 = (‖v - z‖ / r) ^ 2 := by
    simp only [t, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  have val : y = lateralSign s * t.im := by
    unfold t y signedHeight
    rw [Complex.div_ofReal_im, mul_div_assoc]
  have sq : y ^ 2 = t.im ^ 2 := by
    rw [val]
    cases s <;> simp [lateralSign]
  have h := Complex.sq_norm t
  rw [Complex.normSq_apply] at h
  change (((1 + 4 * (lateralSign s : ℂ) * Complex.I * t - 2 * t ^ 2) / 8 : ℂ)).re = _
  rw [← size, h, sq, val]
  simp [Complex.mul_re, Complex.mul_im, Complex.div_re, pow_two, Complex.normSq_apply]
  <;> ring

theorem fringeGauge_bound (pos : 0 < r) (near : ‖v - z‖ ≤ r)
    (low : -(r / 8) ≤ signedHeight s (v - z)) :
    (fringeGauge s z r v).re ≤ 1 ∧ (‖v - z‖ = r → (fringeGauge s z r v).re ≤ -(1 / 32)) := by
  let y := signedHeight s (v - z) / r
  have lower : -(1 / 8) ≤ y := (le_div_iff₀ pos).mpr (by linarith)
  have upper : y ≤ 1 := by
    apply (div_le_iff₀ pos).mpr
    have le := (Complex.abs_im_le_norm _).trans near
    rw [Complex.sub_im] at le
    cases s <;> simp [signedHeight, lateralSign] <;> linarith [(abs_le.mp le).1, (abs_le.mp le).2]
  rw [fringeGauge_real]
  have quad : y ^ 2 ≤ 7 / 8 * y + 1 / 8 := by nlinarith [mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr upper)]
  constructor
  · nlinarith [sq_nonneg (‖v - z‖ / r)]
  intro eq
  rw [eq, div_self pos.ne']
  nlinarith

#print axioms fringeGauge_analytic
#print axioms fringeGauge_bound

end Hilbert16.CleanRoom.Route
