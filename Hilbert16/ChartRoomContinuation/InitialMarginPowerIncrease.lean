import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Hilbert16.FlagContours.Trig
/-! # Comparing polynomial side margins -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.FlagContours

private theorem margin_four_of_nonneg_phase {a θ K : ℝ}
    (ha : 10 ≤ a) (θ0 : 0 ≤ θ) (θmax : θ ≤ Real.pi / 2) (Klow : 2 ≤ K) (Khigh : K ≤ 4) :
    let L : ℂ := (a : ℂ) + (θ : ℂ) * Complex.I
    (Complex.exp L / Complex.exp ((4 : ℂ) * Complex.log L)).re ≤
      (4 / K * ‖L‖ ^ (K - 4)) * (Complex.exp L / Complex.exp ((K : ℂ) * Complex.log L)).re := by
  let L : ℂ := (a : ℂ) + (θ : ℂ) * Complex.I
  let φ := Complex.arg L
  have aPos : 0 < a := by linarith
  have Kpos : 0 < K := by linarith
  have re : L.re = a := by simp [L]
  have im : L.im = θ := by simp [L]
  have normLower : a ≤ ‖L‖ := (norm_le_of_small_im (t := θ) aPos).1
  have normPos : 0 < ‖L‖ := aPos.trans_le normLower
  have logNonzero : L ≠ 0 := norm_pos_iff.mp normPos
  obtain ⟨argLower, argUpper⟩ := arg_bounds aPos θ0
  have φ0 : 0 ≤ φ := (div_nonneg θ0 normPos.le).trans argLower
  have φmax : φ ≤ θ / 4 := by
    have h : θ / ‖L‖ ≤ θ / 10 :=
      div_le_div_of_nonneg_left θ0 (by norm_num) (ha.trans normLower)
    calc
      φ ≤ Real.pi / 2 * (θ / ‖L‖) := argUpper
      _ ≤ Real.pi / 2 * (θ / 10) := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ θ / 4 := by nlinarith only [Real.pi_lt_d2, θ0]
  have phaseFour : 0 ≤ θ - 4 * φ := by linarith only [φmax]
  have phaseFourUpper : θ - 4 * φ ≤ Real.pi / 2 := by linarith only [θmax, φ0]
  have cosNonnegative := Real.cos_nonneg_of_mem_Icc
    (show θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [Real.pi_pos], θmax⟩)
  have convex := strictConcaveOn_cos_Icc.concaveOn.2
    (show θ - 4 * φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], phaseFourUpper⟩)
    (show θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [Real.pi_pos], θmax⟩)
    (show 0 ≤ K / 4 by positivity) (show 0 ≤ 1 - K / 4 by linarith) (by ring)
  simp only [smul_eq_mul] at convex
  rw [show K / 4 * (θ - 4 * φ) + (1 - K / 4) * θ = θ - K * φ by ring] at convex
  have cosBound : Real.cos (θ - 4 * φ) ≤ 4 / K * Real.cos (θ - K * φ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ Kpos]
    have rest := mul_nonneg (show 0 ≤ 1 - K / 4 by linarith) cosNonnegative
    linarith only [convex, rest]
  change (Complex.exp L / Complex.exp ((4 : ℂ) * Complex.log L)).re ≤ _
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
    re_exp_div_cpowK L 4 logNonzero, re_exp_div_cpowK L K logNonzero, im, re]
  change Real.exp a * ‖L‖ ^ (-(4 : ℝ)) * Real.cos (θ - 4 * φ) ≤ _
  calc
    _ ≤ Real.exp a * ‖L‖ ^ (-(4 : ℝ)) * (4 / K * Real.cos (θ - K * φ)) :=
      mul_le_mul_of_nonneg_left cosBound (by positivity)
    _ = _ := by
      rw [show -(4 : ℝ) = (K - 4) + -K by ring, Real.rpow_add normPos]
      ring

/-- Raising the side power to four reduces the scale margin by a factor
given by the increase in power. Source `02-flags.tex:602–619,636–697`. -/
theorem initialMargin_four_re_le {L : ℂ} {K : ℝ} (ha : 10 ≤ L.re)
    (phase : |L.im| ≤ Real.pi / 2) (Klow : 2 ≤ K) (Khigh : K ≤ 4) :
    (Complex.exp L / Complex.exp ((4 : ℂ) * Complex.log L)).re ≤
      (4 / K * ‖L‖ ^ (K - 4)) * (Complex.exp L / Complex.exp ((K : ℂ) * Complex.log L)).re := by
  by_cases h : 0 ≤ L.im
  · rw [abs_of_nonneg h] at phase
    simpa only [Complex.re_add_im] using margin_four_of_nonneg_phase ha h phase Klow Khigh
  · have him : L.im < 0 := lt_of_not_ge h
    rw [abs_of_neg him] at phase
    have bound := margin_four_of_nonneg_phase (a := L.re) (θ := -L.im) ha (neg_nonneg.mpr him.le)
      phase Klow Khigh
    dsimp only at bound
    have aPos : 0 < L.re := by linarith
    have fourSymm := margin_re_neg (t := L.im) (K := 4) aPos
    rw [show ((4 : ℝ) : ℂ) = (4 : ℂ) by norm_num] at fourSymm
    rw [fourSymm, margin_re_neg (t := L.im) (K := K) aPos, Complex.re_add_im] at bound
    have conj_eq : (L.re : ℂ) + (-L.im : ℝ) * Complex.I = (starRingEnd ℂ) L := by
      apply Complex.ext <;> simp
    simpa only [conj_eq, Complex.norm_conj] using bound

#print axioms initialMargin_four_re_le

end Hilbert16.FramePolynomial.ChartRoomAssembly
