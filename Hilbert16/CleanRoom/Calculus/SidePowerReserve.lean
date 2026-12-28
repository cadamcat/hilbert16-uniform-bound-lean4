import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.PackageProofs.RetainedContours.Construction.Trig
import Hilbert16.PackageProofs.WeightedMaximum.BandAngles
/-! # The reserve of a larger side power

The polynomial term of a barrier decreases when the side power grows. A point below the side of a
band therefore has a positive reserve in the barrier with a larger side power and a smaller side
weight, on the scale of the band up to a fixed power of its logarithm.
Source: `02-flags.tex:597–634,659–697,729–747`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- The polynomial term of a barrier with a larger power is at most half of the other one.
Source: `02-flags.tex:597–619`. -/
theorem sidePower_reserve_of_nonneg {ρ t K L : ℝ} (hρ : 10 ≤ ρ) (ht0 : 0 ≤ t) (ht : t ≤ Real.pi / 2)
    (hK : 2 ≤ K) (less : K < L) (hL : L ≤ 4) (large : 22 ≤ ρ ^ (L - K)) :
    2 * (Complex.exp ((ρ : ℂ) + t * Complex.I) /
        Complex.exp ((L : ℂ) * Complex.log ((ρ : ℂ) + t * Complex.I))).re ≤
      (Complex.exp ((ρ : ℂ) + t * Complex.I) /
        Complex.exp ((K : ℂ) * Complex.log ((ρ : ℂ) + t * Complex.I))).re := by
  have hρ0 : 0 < ρ := by linarith
  set X : ℂ := (ρ : ℂ) + t * Complex.I with hX
  have hre : X.re = ρ := by simp [hX]
  have him : X.im = t := by simp [hX]
  have hX0 : X ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [hre] at this; simp at this; linarith
  obtain ⟨hn, -⟩ := norm_le_of_small_im (t := t) hρ0
  obtain ⟨a0, a1⟩ := arg_bounds hρ0 ht0
  rw [← hX] at hn a0 a1
  rw [re_exp_div_cpowK X K hX0, re_exp_div_cpowK X L hX0, hre, him]
  have hc := margin_cos_lower hρ ht0 ht (by linarith) (less.le.trans hL) hK
  rw [← hX] at hc
  set n := ‖X‖ with hndef
  set a := Complex.arg X with ha
  have n0 : 0 < n := hρ0.trans_le hn
  have pi := Real.pi_lt_d2
  have pi3 := Real.pi_gt_three
  have arg0 : 0 ≤ a := (div_nonneg ht0 n0.le).trans a0
  have argUpper : a ≤ 5 / (2 * ρ) := by
    have h1 : t / n ≤ Real.pi / 2 / ρ := div_le_div₀ (by linarith) ht hρ0 hn
    calc a ≤ Real.pi / 2 * (t / n) := a1
      _ ≤ Real.pi / 2 * (Real.pi / 2 / ρ) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = (Real.pi ^ 2 / 2) / (2 * ρ) := by field_simp
      _ ≤ 5 / (2 * ρ) := div_le_div_of_nonneg_right (by nlinarith) (by linarith)
  set c := Real.cos (t - K * a) with hcdef
  set d := Real.cos (t - L * a) with hddef
  have c0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have change : d ≤ 11 * c := by
    have h := (abs_le.mp (Real.abs_cos_sub_cos_le (t - L * a) (t - K * a))).2
    have e : |t - L * a - (t - K * a)| = (L - K) * a := by
      rw [show t - L * a - (t - K * a) = -((L - K) * a) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (by linarith) arg0)]
    rw [e] at h
    have h2 : (L - K) * a ≤ 2 * (5 / (2 * ρ)) := mul_le_mul (by linarith) argUpper arg0 (by norm_num)
    have h3 : 2 * (5 / (2 * ρ)) = 10 * (1 / (2 * ρ)) := by ring
    linarith
  have power : n ^ (-L) * 22 ≤ n ^ (-K) := by
    have split : n ^ (-K) = n ^ (-L) * n ^ (L - K) := by rw [← Real.rpow_add n0]; ring_nf
    rw [split]
    exact mul_le_mul_of_nonneg_left
      (large.trans (Real.rpow_le_rpow hρ0.le hn (by linarith))) (Real.rpow_nonneg n0.le _)
  have e0 := Real.exp_pos ρ
  have p0 : 0 < n ^ (-L) := Real.rpow_pos_of_pos n0 _
  have inner : 2 * (n ^ (-L) * d) ≤ n ^ (-K) * c := by
    calc 2 * (n ^ (-L) * d) ≤ 2 * (n ^ (-L) * (11 * c)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left change p0.le
      _ = n ^ (-L) * 22 * c := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right power c0.le
  calc 2 * (Real.exp ρ * n ^ (-L) * d) = Real.exp ρ * (2 * (n ^ (-L) * d)) := by ring
    _ ≤ Real.exp ρ * (n ^ (-K) * c) := mul_le_mul_of_nonneg_left inner e0.le
    _ = _ := by ring

/-- The polynomial term of a barrier with a larger power is at most half of the other one, for a
phase of either sign. Source: `02-flags.tex:597–619`. -/
theorem sidePower_reserve {X : ℂ} {K L : ℝ} (hρ : 10 ≤ X.re) (phase : |X.im| ≤ Real.pi / 2)
    (hK : 2 ≤ K) (less : K < L) (hL : L ≤ 4) (large : 22 ≤ X.re ^ (L - K)) :
    2 * (Complex.exp X / Complex.exp ((L : ℂ) * Complex.log X)).re ≤
      (Complex.exp X / Complex.exp ((K : ℂ) * Complex.log X)).re := by
  have whole : X = (X.re : ℂ) + (X.im : ℂ) * Complex.I := (Complex.re_add_im X).symm
  have r0 : 0 < X.re := by linarith
  rcases le_or_gt 0 X.im with h0 | h0
  · rw [abs_of_nonneg h0] at phase
    have h := sidePower_reserve_of_nonneg hρ h0 phase hK less hL large
    rwa [← whole] at h
  · rw [abs_of_neg h0] at phase
    have h := sidePower_reserve_of_nonneg hρ (t := -X.im) (by linarith) phase hK less hL large
    have back : (X.re : ℂ) + ((-(-X.im) : ℝ) : ℂ) * Complex.I = X := by rw [neg_neg]; exact whole.symm
    rwa [← margin_re_neg (t := -X.im) (K := L) r0, ← margin_re_neg (t := -X.im) (K := K) r0, back] at h

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A point below the side of a band has a positive reserve in the barrier with a smaller weight
and a larger power, and its own scale has a positive real part of the same size.
Source: `02-flags.tex:597–634,659–697`. -/
theorem usableBand_reserve (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (inside : z ∈ (G.room sign j).domain) (below : signedHeight sign z ≤ (G.room sign j).side z.re)
    {w inner L : ℝ} (weight : w ≤ G.sideWeight) (power : G.sidePower ≤ inner) (less : inner < L)
    (hL : L ≤ 4) (small : G.error.value z.re ≤ 1) (own : 10 ≤ ((G.determination sign j).logarithm j z).re)
    (large : 22 ≤ ((G.determination sign j).logarithm j z).re ^ (L - inner)) :
    let y := ((G.determination sign j).logarithm j z).re
    Real.exp y / (8 * y ^ 5) ≤ ((G.determination sign j).barrier j w L z).re + G.error.value z.re ∧
      Real.exp y / (8 * y ^ 5) ≤ ((G.determination sign j).scale j z).re + G.error.value z.re := by
  intro y
  let D := G.determination sign j
  let X := D.logarithm j z
  have y1 : (1 : ℝ) ≤ y := by change 1 ≤ X.re; linarith [show 10 ≤ X.re from own]
  have phase : |X.im| ≤ Real.pi / 2 := 
    (Hilbert16.PackageProofs.WeightedMaximum.abs_logarithm_im_lt_pi_div_two_on_band G le_rfl inside small).le
  have positive : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·), (D.scale i z).re :=
    Finset.sum_nonneg fun i hi =>
      (Hilbert16.PackageProofs.WeightedMaximum.scale_re_pos_on_band G (r := i) (Finset.mem_filter.mp hi).2.le inside).le
  have base : -G.error.value z.re ≤ (D.barrier j G.sideWeight G.sidePower z).re := by
    have near := (abs_le.mp ((Complex.abs_re_le_norm _).trans (G.side_approximation sign j z inside))).2
    rw [Complex.sub_re] at near
    have sign0 : 0 ≤ (G.sideDefining sign j z).re := by
      rcases below.lt_or_eq with under | at_side
      · exact (G.inward_positive sign j z inside under).le
      · have e := G.side_equation sign j z.re inside.1
        rw [← at_side, atHeight_signedHeight] at e
        exact e.ge
    change (G.sideDefining sign j z).re - (D.barrier j G.sideWeight G.sidePower z).re ≤ _ at near
    linarith
  have powers : G.sidePower < L := power.trans_lt less
  have large' : 22 ≤ X.re ^ (L - G.sidePower) :=
    large.trans (Real.rpow_le_rpow_of_exponent_le y1 (by linarith))
  have gain := sidePower_reserve own phase G.sidePower_lower powers hL large'
  have lower := margin_re_lower own phase G.sidePower_lower G.sidePower_upper
  have size : Real.exp y / (4 * y ^ 5) ≤
      (Complex.exp X / Complex.exp ((G.sidePower : ℂ) * Complex.log X)).re := by
    refine le_trans ?_ lower
    have exponent : y ^ (G.sidePower + 1) ≤ y ^ 5 := by
      have h := Real.rpow_le_rpow_of_exponent_le y1 (show G.sidePower + 1 ≤ 5 by linarith [G.sidePower_upper])
      calc y ^ (G.sidePower + 1) ≤ y ^ (5 : ℝ) := h
        _ = y ^ 5 := by norm_cast
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le
      (mul_pos four_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le y1) _))
      (mul_le_mul_of_nonneg_left exponent (by norm_num))
  have half : Real.exp y / (8 * y ^ 5) = Real.exp y / (4 * y ^ 5) / 2 := by
    rw [div_div]; congr 1; ring
  have e0 : 0 ≤ Real.exp y / (4 * y ^ 5) := by positivity
  rw [barrier_re] at base
  change -G.error.value z.re ≤ (D.scale j z).re - G.sideWeight * _ -
    (Complex.exp X / Complex.exp ((G.sidePower : ℂ) * Complex.log X)).re at base
  have later := mul_le_mul_of_nonneg_right weight positive
  have large0 := mul_nonneg G.sideWeight_positive.le positive
  constructor
  · change _ ≤ (D.barrier j w L z).re + _
    rw [barrier_re]
    change _ ≤ (D.scale j z).re - w * _ - (Complex.exp X / Complex.exp ((L : ℂ) * Complex.log X)).re + _
    linarith
  · change _ ≤ (D.scale j z).re + _
    linarith

#print axioms sidePower_reserve
#print axioms usableBand_reserve

end Hilbert16.CleanRoom
