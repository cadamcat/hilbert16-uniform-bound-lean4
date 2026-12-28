import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.CharPathDefs
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.PrimitiveModels
/-! # A characteristic path from an inner endpoint to the zero-data vertex of the fiber change -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private lemma charPathLength_zero (P : Fin 5 → ℂ) (s : ℝ) :
    charPathLength P 0 s = s * ‖P 1 - P 0‖ := by
  dsimp [charPathLength]
  rw [Fin.sum_univ_four]
  norm_num

private lemma charPathLength_one (P : Fin 5 → ℂ) (s : ℝ) :
    charPathLength P 1 s = ‖P 1 - P 0‖ + s * ‖P 2 - P 1‖ := by
  dsimp [charPathLength]
  rw [Fin.sum_univ_four]
  norm_num

private lemma charPathLength_two (P : Fin 5 → ℂ) (s : ℝ) :
    charPathLength P 2 s = ‖P 1 - P 0‖ + ‖P 2 - P 1‖ + s * ‖P 3 - P 2‖ := by
  dsimp [charPathLength]
  rw [Fin.sum_univ_four]
  norm_num

private lemma charPathLength_three (P : Fin 5 → ℂ) (s : ℝ) :
    charPathLength P 3 s = ‖P 1 - P 0‖ + ‖P 2 - P 1‖ + ‖P 3 - P 2‖ + s * ‖P 4 - P 3‖ := by
  dsimp [charPathLength]
  rw [Fin.sum_univ_four]
  norm_num

private lemma re_ofReal_add_mul_I (x y : ℝ) :
    ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by
  simp

private lemma im_ofReal_add_mul_I (x y : ℝ) :
    ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by
  simp

private lemma norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  nth_rw 1 [hz]
  refine (norm_add_le _ _).trans ?_
  simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one, le_rfl]

private lemma if_upper_eq_mul (upper : Bool) (y : ℝ) :
    (if upper then y else -y) = (if upper then (1 : ℝ) else -1) * y := by
  cases upper <;> simp

private def pathNeg (w : ℂ) (V : ℝ) : Fin 5 → ℂ :=
  ![w, (V / 2 : ℝ) + (w.im : ℝ) * Complex.I,
    (V / 2 : ℝ) + (w.im : ℝ) * Complex.I,
    (V / 2 : ℝ) + (w.im : ℝ) * Complex.I,
    (V : ℝ)]

private lemma pathNeg_zero_re (w : ℂ) (V s : ℝ) :
    (charPathPoint (pathNeg w V) 0 s).re = w.re + s * (V / 2 - w.re) := by
  dsimp [charPathPoint, pathNeg]
  have hz : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  nth_rw 1 [hz]
  simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]

private lemma pathNeg_zero_im (w : ℂ) (V s : ℝ) :
    (charPathPoint (pathNeg w V) 0 s).im = w.im := by
  dsimp [charPathPoint, pathNeg]
  have hz : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  nth_rw 1 [hz]
  simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]

private lemma pathNeg_one_re (w : ℂ) (V s : ℝ) :
    (charPathPoint (pathNeg w V) 1 s).re = V / 2 := by
  dsimp [charPathPoint, pathNeg]
  simp

private lemma pathNeg_one_im (w : ℂ) (V s : ℝ) :
    (charPathPoint (pathNeg w V) 1 s).im = w.im := by
  dsimp [charPathPoint, pathNeg]
  simp

private lemma pathNeg_two_re (w : ℂ) (V s : ℝ) :
    (charPathPoint (pathNeg w V) 2 s).re = V / 2 := by
  dsimp [charPathPoint, pathNeg]
  simp

private lemma pathNeg_two_im (w : ℂ) (V s : ℝ) :
    (charPathPoint (pathNeg w V) 2 s).im = w.im := by
  dsimp [charPathPoint, pathNeg]
  simp

private lemma pathNeg_three_re (w : ℂ) (V s : ℝ) :
    (charPathPoint (pathNeg w V) 3 s).re = (1 + s) * (V / 2) := by
  dsimp [charPathPoint, pathNeg]
  simp [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma pathNeg_three_im (w : ℂ) (V s : ℝ) :
    (charPathPoint (pathNeg w V) 3 s).im = (1 - s) * w.im := by
  dsimp [charPathPoint, pathNeg]
  simp [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma pathNeg_diff_zero (w : ℂ) (V : ℝ) (hw : w.re ≤ V / 2) :
    ‖pathNeg w V 1 - pathNeg w V 0‖ = V / 2 - w.re := by
  dsimp [pathNeg]
  have hz : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  nth_rw 2 [hz]
  have hsub : ((V / 2 : ℝ) : ℂ) + (w.im : ℂ) * Complex.I - ((w.re : ℂ) + (w.im : ℂ) * Complex.I) =
      (((V / 2 - w.re : ℝ) : ℂ)) := by
    apply Complex.ext <;> simp
  rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

private lemma pathNeg_diff_one (w : ℂ) (V : ℝ) :
    ‖pathNeg w V 2 - pathNeg w V 1‖ = 0 := by
  dsimp [pathNeg]
  simp

private lemma pathNeg_diff_two (w : ℂ) (V : ℝ) :
    ‖pathNeg w V 3 - pathNeg w V 2‖ = 0 := by
  dsimp [pathNeg]
  simp

private lemma pathNeg_diff_three_le (w : ℂ) (V : ℝ) (hV : 0 ≤ V) :
    ‖pathNeg w V 4 - pathNeg w V 3‖ ≤ V / 2 + |w.im| := by
  dsimp [pathNeg]
  have hsub : ((V : ℝ) : ℂ) - (((V / 2 : ℝ) : ℂ) + (w.im : ℂ) * Complex.I) =
      ((V / 2 : ℝ) : ℂ) - (w.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp; ring
  rw [hsub]
  have htri := norm_sub_le (((V / 2 : ℝ) : ℂ)) ((w.im : ℂ) * Complex.I)
  refine htri.trans ?_
  simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one]
  rw [abs_of_nonneg (by linarith : 0 ≤ V / 2)]

private def pathPos (w : ℂ) (V σ h : ℝ) : Fin 5 → ℂ :=
  ![w, (w.re / 2 : ℝ) + (w.im : ℝ) * Complex.I,
    (w.re / 2 : ℝ) + (σ * h : ℝ) * Complex.I,
    (-V / 2 : ℝ) + (σ * h : ℝ) * Complex.I,
    (-V : ℝ)]

private lemma pathPos_zero_re (w : ℂ) (V σ h s : ℝ) :
    (charPathPoint (pathPos w V σ h) 0 s).re = (1 - s / 2) * w.re := by
  dsimp [charPathPoint, pathPos]
  have hz : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  nth_rw 1 [hz]
  simp [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma pathPos_zero_im (w : ℂ) (V σ h s : ℝ) :
    (charPathPoint (pathPos w V σ h) 0 s).im = w.im := by
  dsimp [charPathPoint, pathPos]
  have hz : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  nth_rw 1 [hz]
  simp [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]

private lemma pathPos_one_re (w : ℂ) (V σ h s : ℝ) :
    (charPathPoint (pathPos w V σ h) 1 s).re = w.re / 2 := by
  dsimp [charPathPoint, pathPos]
  simp [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]

private lemma pathPos_one_im (w : ℂ) (V σ h s : ℝ) :
    (charPathPoint (pathPos w V σ h) 1 s).im = (1 - s) * w.im + s * (σ * h) := by
  dsimp [charPathPoint, pathPos]
  simp [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma pathPos_two_re (w : ℂ) (V σ h s : ℝ) :
    (charPathPoint (pathPos w V σ h) 2 s).re = (1 - s) * (w.re / 2) - s * (V / 2) := by
  dsimp [charPathPoint, pathPos]
  simp [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma pathPos_two_im (w : ℂ) (V σ h s : ℝ) :
    (charPathPoint (pathPos w V σ h) 2 s).im = σ * h := by
  dsimp [charPathPoint, pathPos]
  simp [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]

private lemma pathPos_three_re (w : ℂ) (V σ h s : ℝ) :
    (charPathPoint (pathPos w V σ h) 3 s).re = -(1 + s) * (V / 2) := by
  dsimp [charPathPoint, pathPos]
  simp [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma pathPos_three_im (w : ℂ) (V σ h s : ℝ) :
    (charPathPoint (pathPos w V σ h) 3 s).im = (1 - s) * (σ * h) := by
  dsimp [charPathPoint, pathPos]
  simp [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma pathPos_diff_zero (w : ℂ) (V σ h : ℝ) (hw : 0 ≤ w.re) :
    ‖pathPos w V σ h 1 - pathPos w V σ h 0‖ = w.re / 2 := by
  dsimp [pathPos]
  have hsub : ((w.re / 2 : ℝ) : ℂ) + (w.im : ℂ) * Complex.I - w =
      -(((w.re / 2 : ℝ) : ℂ)) := by
    apply Complex.ext <;> simp; ring
  rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

private lemma pathPos_diff_one (w : ℂ) (V σ h : ℝ) (hσ : σ = 1 ∨ σ = -1) (hdiff : 0 ≤ h - σ * w.im) :
    ‖pathPos w V σ h 2 - pathPos w V σ h 1‖ = h - σ * w.im := by
  dsimp [pathPos]
  have hsub : ((w.re / 2 : ℝ) : ℂ) + ((σ * h : ℝ) : ℂ) * Complex.I - (((w.re / 2 : ℝ) : ℂ) + (w.im : ℂ) * Complex.I) =
      (((σ * h - w.im : ℝ) : ℂ)) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rcases hσ with rfl | rfl
  · simp only [one_mul]; exact abs_of_nonneg (by linarith)
  · have : |-1 * h - w.im| = |h - -1 * w.im| := by
      rw [show -1 * h - w.im = -(h - -1 * w.im) by ring, abs_neg]
    rw [this]; exact abs_of_nonneg (by linarith)

private lemma pathPos_diff_two (w : ℂ) (V σ h : ℝ) (hV : 0 ≤ V) (hw : 0 ≤ w.re) :
    ‖pathPos w V σ h 3 - pathPos w V σ h 2‖ = (V + w.re) / 2 := by
  dsimp [pathPos]
  have hsub : ((-V / 2 : ℝ) : ℂ) + ((σ * h : ℝ) : ℂ) * Complex.I - (((w.re / 2 : ℝ) : ℂ) + ((σ * h : ℝ) : ℂ) * Complex.I) =
      -((((V + w.re) / 2 : ℝ) : ℂ)) := by
    apply Complex.ext <;> simp; ring
  rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

private lemma pathPos_diff_three_le (w : ℂ) (V σ h : ℝ) (hV : 0 ≤ V) (hσ : σ = 1 ∨ σ = -1) (hh : 0 ≤ h) :
    ‖pathPos w V σ h 4 - pathPos w V σ h 3‖ ≤ V / 2 + h := by
  dsimp [pathPos]
  have hsub : ((-V : ℝ) : ℂ) - (((-V / 2 : ℝ) : ℂ) + ((σ * h : ℝ) : ℂ) * Complex.I) =
      -(((V / 2 : ℝ) : ℂ)) - ((σ * h : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp; ring
  rw [hsub]
  have htri := norm_sub_le (-(((V / 2 : ℝ) : ℂ))) (((σ * h : ℝ) : ℂ) * Complex.I)
  refine htri.trans ?_
  simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ V / 2),
    norm_mul, Complex.norm_I, mul_one]
  rcases hσ with rfl | rfl <;> { simp only [abs_of_nonneg hh]; norm_num }

private lemma norm_le_three_half_re_of_im_le {w : ℂ} (hw : 0 < w.re) (him : |w.im| ≤ ‖w‖ / 2) :
    ‖w‖ ≤ (3 / 2) * w.re := by
  have hnorm_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  obtain ⟨him1, him2⟩ := abs_le.mp him
  have h1 : 0 ≤ (3 * w.re - 2 * ‖w‖) * (3 * w.re + 2 * ‖w‖) := by
    have : (3 * w.re - 2 * ‖w‖) * (3 * w.re + 2 * ‖w‖) = 9 * w.re ^ 2 - 4 * ‖w‖ ^ 2 := by ring
    rw [this]
    nlinarith [norm_nonneg w, him1, him2]
  have hpos : 0 < 3 * w.re + 2 * ‖w‖ := by
    linarith [norm_nonneg w]
  have h2 : 0 ≤ 3 * w.re - 2 * ‖w‖ := by
    nlinarith
  linarith

private lemma charPath_lower_from_gain_and_norm {w ζ : ℂ} {sign ℓ : ℝ}
    (hgain : sign * (ζ - w).re ≤ -(ℓ / 4))
    (hsign : sign = -1 ∨ sign = 1)
    (hlow : ‖w‖ / 3 ≤ ‖ζ‖) :
    ℓ / 24 ≤ ‖ζ‖ := by
  have h1 : ℓ / 4 ≤ - (sign * (ζ - w).re) := by linarith
  have hsign_abs : |sign| = 1 := by
    rcases hsign with rfl | rfl <;> norm_num
  have h2 : - (sign * (ζ - w).re) ≤ ‖ζ - w‖ := by
    calc - (sign * (ζ - w).re) ≤ |- (sign * (ζ - w).re)| := le_abs_self _
    _ = |sign| * |(ζ - w).re| := by rw [abs_neg, abs_mul]
    _ = |(ζ - w).re| := by rw [hsign_abs, one_mul]
    _ ≤ ‖ζ - w‖ := Complex.abs_re_le_norm (ζ - w)
  have h3 : ‖ζ - w‖ ≤ ‖ζ‖ + ‖w‖ := norm_sub_le ζ w
  have h4 : ‖w‖ ≤ 3 * ‖ζ‖ := by linarith
  have h5 : 0 ≤ ‖ζ‖ := norm_nonneg ζ
  linarith

private lemma slope_mul_sub_gt {slope V re y : ℝ} (hM : 2 < slope) (hV : 8 * y < V)
    (hreV : re ≤ V / 2) (hy : 0 ≤ y) :
    y < slope * (V - re) := by
  have h1 : V / 2 ≤ V - re := by linarith
  have h2 : 0 < V / 2 := by linarith
  calc y < V / 8 := by linarith
  _ ≤ V / 2 := by linarith
  _ = 1 * (V / 2) := by ring
  _ < 2 * (V / 2) := by linarith
  _ ≤ 2 * (V - re) := by linarith
  _ < slope * (V - re) := by
    have : 0 < V - re := by linarith
    exact mul_lt_mul_of_pos_right hM this

private lemma obstacle_monotone {obstacle q₀ tilt re w_re bound : ℝ}
    (htilt : 0 ≤ tilt) (hre : w_re ≤ re)
    (hobs : obstacle * q₀ - tilt * w_re < bound) :
    obstacle * q₀ - tilt * re < bound := by
  have : - tilt * re ≤ - tilt * w_re := by nlinarith
  linarith

private lemma leg3_slope {slope V s y : ℝ} (hM : 2 < slope) (hV : 8 * y < V)
    (hs : s < 1) (hy : 0 ≤ y) :
    (1 - s) * y < slope * (V - (1 + s) * (V / 2)) := by
  have hsub : V - (1 + s) * (V / 2) = (1 - s) * (V / 2) := by ring
  rw [hsub]
  have hpos : 0 < 1 - s := by linarith
  have hV2 : y < slope * (V / 2) := by
    calc y < V / 8 := by linarith
    _ < 2 * (V / 2) := by linarith
    _ < slope * (V / 2) := by
      have : 0 < V / 2 := by linarith
      exact mul_lt_mul_of_pos_right hM this
  have := mul_lt_mul_of_pos_left hV2 hpos
  linarith

private lemma leg0_gain {s A : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A) :
    s * A / 4 ≤ s * A := by
  have : 0 ≤ s * A := mul_nonneg hs hA
  linarith

private lemma leg1_gain {A : ℝ} (hA : 0 ≤ A) :
    A / 4 ≤ A := by
  linarith

private lemma leg3_gain {V w_re R₁ s ℓ : ℝ} (hV : 8 * R₁ < V)
    (hw_re : w_re ≤ R₁) (hs0 : 0 ≤ s) (_hs1 : s ≤ 1)
    (hRpos : 0 < R₁)
    (hℓ : ℓ ≤ (V / 2 - w_re) + s * (V / 2 + R₁)) :
    ℓ / 4 ≤ (V / 2 - w_re) + s * (V / 2) := by
  have h1 : 0 ≤ V / 2 - w_re := by linarith
  have h2 : V / 2 + R₁ ≤ V := by linarith
  have h3 : s * (V / 2 + R₁) ≤ s * V := mul_le_mul_of_nonneg_left h2 hs0
  have h4 : 0 ≤ s * V := mul_nonneg hs0 (by linarith)
  have h5 : s * (V / 2) = (s * V) / 2 := by ring
  rw [h5]
  linarith

private lemma leg3_obstacle {obstacle tilt q₀ R₁ V s B : ℝ}
    (htilt : 0 < tilt) (hobs : obstacle < tilt / 4) (hq0_pos : 0 < q₀)
    (hqR : 4 * q₀ < R₁) (hRpos : 0 < R₁)
    (hV : 8 * R₁ < V) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hB : -(tilt / 64 * R₁) < B) :
    obstacle * q₀ - tilt * ((1 + s) * (V / 2)) < (1 - s) * B := by
  have hq0 : q₀ < R₁ / 4 := by linarith
  have hobs_q0 : obstacle * q₀ < (tilt / 16) * R₁ := by
    have h1 : obstacle * q₀ < (tilt / 4) * (R₁ / 4) := by nlinarith
    linarith
  have hV_re : 4 * R₁ < (1 + s) * (V / 2) := by
    have : 1 * (4 * R₁) < 1 * (V / 2) := by linarith
    have : 1 * (V / 2) ≤ (1 + s) * (V / 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have htilt_re : 4 * tilt * R₁ < tilt * ((1 + s) * (V / 2)) := by
    have : tilt * (4 * R₁) < tilt * ((1 + s) * (V / 2)) := mul_lt_mul_of_pos_left hV_re htilt
    linarith
  have hT : 0 < tilt * R₁ := mul_pos htilt hRpos
  have hleft : obstacle * q₀ - tilt * ((1 + s) * (V / 2)) < -(tilt / 64 * R₁) := by
    have hstep : obstacle * q₀ - tilt * ((1 + s) * (V / 2)) < (tilt / 16) * R₁ - 4 * tilt * R₁ := by linarith
    have hnum : (tilt / 16) * R₁ - 4 * tilt * R₁ = - (63 / 16) * (tilt * R₁) := by ring
    have htarget : -(tilt / 64 * R₁) = - (1 / 64) * (tilt * R₁) := by ring
    have : (tilt / 16) * R₁ - 4 * tilt * R₁ < -(tilt / 64 * R₁) := by
      rw [hnum, htarget]
      nlinarith
    linarith
  have hright : -(tilt / 64 * R₁) ≤ (1 - s) * B := by
    by_cases hB0 : 0 ≤ B
    · have : 0 ≤ (1 - s) * B := mul_nonneg (by linarith) hB0
      have : -(tilt / 64 * R₁) < 0 := by
        have : 0 < tilt * R₁ := mul_pos htilt hRpos
        linarith
      linarith
    · have hneg : B < 0 := not_le.mp hB0
      have : (1 - s) * B ≥ 1 * B := by
        have : (1 - s) * B - 1 * B = s * -B := by ring
        have : 0 ≤ s * -B := mul_nonneg hs0 (by linarith)
        linarith
      linarith
  linarith

private lemma leg_len_le {ℓ V R₁ F : ℝ} (hV : V = F * R₁) (hℓ : ℓ ≤ V + R₁)
    (hVpos : 0 < V) (hRpos : 0 < R₁) (_hFpos : 0 < F) :
    ℓ ≤ 3 * (F + 2) * R₁ := by
  have : 3 * (F + 2) * R₁ = 3 * V + 6 * R₁ := by
    calc 3 * (F + 2) * R₁ = 3 * (F * R₁) + 6 * R₁ := by ring
    _ = 3 * V + 6 * R₁ := by rw [hV]
  linarith

private lemma leg0_len_bound {V w_re s R₁ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hw : 0 ≤ w_re) (hV : 0 ≤ V) (hR : 0 ≤ R₁) :
    s * (V / 2 - w_re) ≤ V + R₁ := by
  have h1 : s * (V / 2 - w_re) ≤ s * (V / 2) := mul_le_mul_of_nonneg_left (by linarith) hs0
  have h2 : s * (V / 2) ≤ 1 * (V / 2) := mul_le_mul_of_nonneg_right hs1 (by linarith)
  linarith

private lemma leg3_len_bound {V w_re s R₁ : ℝ} (hs1 : s ≤ 1) (hw : 0 ≤ w_re) (hV : 0 ≤ V) (hR : 0 ≤ R₁) :
    (V / 2 - w_re) + s * (V / 2 + R₁) ≤ V + R₁ := by
  have h1 : s * (V / 2 + R₁) ≤ 1 * (V / 2 + R₁) := mul_le_mul_of_nonneg_right hs1 (by linarith)
  linarith

private lemma leg3_re_ge_R1 {V R₁ s : ℝ} (hV : 8 * R₁ < V) (hs0 : 0 ≤ s) (hR : 0 < R₁) :
    R₁ ≤ (1 + s) * (V / 2) := by
  have hV_pos : 0 < V := by linarith
  have : 1 * (V / 2) ≤ (1 + s) * (V / 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

private lemma exists_charPath_sign_neg {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (upper : Bool) {q₀ R₁ : ℝ}
    (hq₀ : L.geometry.threshold < q₀) (hR₁ : 4 * q₀ < R₁) {w : ℂ}
    (hw : w ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₁ upper)
    (hre : 0 < w.re) (hwR : ‖w‖ ≤ R₁) (hz : w / 2 ∈ L.geometry.innerRoom upper q₀ R₁)
    (hang : -(L.geometry.tilt / 64 * w.re) < (if upper then w.im else -w.im))
    (hsign : S.sign = -1) :
    ∃ P : Fin 5 → ℂ, P 0 = w ∧ P 4 = fiberVertex L R₁ ∧
      ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
        ((k : ℕ) < 3 ∨ s < 1 →
          charPathPoint P k s ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
            L.geometry.tilt q₀ R₁ upper) ∧
        ‖w‖ / 3 ≤ ‖charPathPoint P k s‖ ∧ charPathLength P k s / 24 ≤ ‖charPathPoint P k s‖ ∧
        S.sign * (charPathPoint P k s - w).re ≤ -(charPathLength P k s / 4) ∧
        charPathLength P k s ≤ 3 * (L.geometry.factor + 2) * R₁ := by
  have hF : 8 < L.geometry.factor := L.geometry.factor_large
  have hM : 2 < L.geometry.slope := L.geometry.slope_large
  have htilt_pos : 0 < L.geometry.tilt := L.geometry.tilt_positive
  have htilt_lt : L.geometry.tilt < 1 / 8 := L.geometry.tilt_small
  have hobs_pos : 0 < L.geometry.obstacle := L.geometry.obstacle_positive
  have hobs_lt : L.geometry.obstacle < L.geometry.tilt / 4 := L.geometry.obstacle_small
  have hth : 1 < L.geometry.threshold := L.geometry.threshold_large
  have hq0_pos : 0 < q₀ := by linarith
  have hR1_pos : 0 < R₁ := by linarith
  have hV_pos : 0 < L.geometry.factor * R₁ := mul_pos (by linarith) hR1_pos
  have hVR : 8 * R₁ < L.geometry.factor * R₁ := mul_lt_mul_of_pos_right hF hR1_pos
  have hw_re_le_norm : w.re ≤ ‖w‖ := Complex.re_le_norm w
  have hw_im_le_norm : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have hw_re_le_R1 : w.re ≤ R₁ := hw_re_le_norm.trans hwR
  have hw_im_le_R1 : |w.im| ≤ R₁ := hw_im_le_norm.trans hwR
  have hw_im_lt_V : 8 * |w.im| < L.geometry.factor * R₁ := by linarith
  have hw_obs : L.geometry.obstacle * q₀ - L.geometry.tilt * w.re < (if upper then w.im else -w.im) := by
    have := hw.2.2.2
    rwa [abs_of_pos hre] at this
  set V := L.geometry.factor * R₁
  set P := pathNeg w V
  use P
  refine ⟨rfl, ?_, ?_⟩
  · dsimp only [P]
    unfold fiberVertex
    simp only [hsign, ite_true]
    rfl
  intro k s hs
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hdiff0 : ‖P 1 - P 0‖ = V / 2 - w.re := pathNeg_diff_zero w V (by linarith)
  have hdiff1 : ‖P 2 - P 1‖ = 0 := pathNeg_diff_one w V
  have hdiff2 : ‖P 3 - P 2‖ = 0 := pathNeg_diff_two w V
  have hdiff3_le : ‖P 4 - P 3‖ ≤ V / 2 + |w.im| := pathNeg_diff_three_le w V (by linarith)
  have hP_diff3_norm_le : ‖P 4 - P 3‖ ≤ V / 2 + R₁ := by linarith
  fin_cases k
  · dsimp
    have hpt_re := pathNeg_zero_re w V s
    have hpt_im := pathNeg_zero_im w V s
    have hlen : charPathLength P 0 s = s * (V / 2 - w.re) := by
      rw [charPathLength_zero, hdiff0]
    have hgain : S.sign * (charPathPoint P 0 s - w).re ≤ -(charPathLength P 0 s / 4) := by
      rw [hsign, hlen, Complex.sub_re, hpt_re]
      have hle := leg0_gain hs0 (by linarith : 0 ≤ V / 2 - w.re)
      linarith
    have hlow : ‖w‖ / 3 ≤ ‖charPathPoint P 0 s‖ := by
      have hnorm := norm_le_abs_re_add_abs_im w
      rw [abs_of_pos hre] at hnorm
      have h1 : w.re ≤ (charPathPoint P 0 s).re := by
        rw [hpt_re]
        have : 0 ≤ s * (V / 2 - w.re) := mul_nonneg hs0 (by linarith)
        linarith
      have h2 : |w.im| = |(charPathPoint P 0 s).im| := by rw [hpt_im]
      have h3 : (charPathPoint P 0 s).re ≤ ‖charPathPoint P 0 s‖ := Complex.re_le_norm _
      have h4 : |(charPathPoint P 0 s).im| ≤ ‖charPathPoint P 0 s‖ := Complex.abs_im_le_norm _
      linarith
    refine ⟨?_, hlow, ?_, hgain, ?_⟩
    · intro _
      dsimp [additivePolygon]
      have h_re_pos : 0 < (charPathPoint P 0 s).re := by
        rw [hpt_re]
        have : 0 ≤ s * (V / 2 - w.re) := mul_nonneg hs0 (by linarith)
        linarith
      have h_re_le_V2 : (charPathPoint P 0 s).re ≤ V / 2 := by
        rw [hpt_re]; nlinarith
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · rw [hpt_im, abs_of_pos h_re_pos]
        exact slope_mul_sub_gt hM hw_im_lt_V h_re_le_V2 (abs_nonneg _)
      · rw [hpt_im, abs_of_pos h_re_pos]
        have : w.re ≤ (charPathPoint P 0 s).re := by
          rw [hpt_re]
          have : 0 ≤ s * (V / 2 - w.re) := mul_nonneg hs0 (by linarith)
          linarith
        exact obstacle_monotone (by linarith) this hw_obs
    · exact charPath_lower_from_gain_and_norm hgain (Or.inl hsign) hlow
    · have hbound := @leg0_len_bound V w.re s R₁ hs0 hs1 (by linarith) (by linarith) (by linarith)
      rw [hlen]
      exact leg_len_le rfl hbound hV_pos hR1_pos (by linarith)
  · dsimp
    have hpt_re := pathNeg_one_re w V s
    have hpt_im := pathNeg_one_im w V s
    have hlen : charPathLength P 1 s = V / 2 - w.re := by
      rw [charPathLength_one, hdiff0, hdiff1]; ring
    have hgain : S.sign * (charPathPoint P 1 s - w).re ≤ -(charPathLength P 1 s / 4) := by
      rw [hsign, hlen, Complex.sub_re, hpt_re]
      have hle := leg1_gain (by linarith : 0 ≤ V / 2 - w.re)
      linarith
    have hlow : ‖w‖ / 3 ≤ ‖charPathPoint P 1 s‖ := by
      have h1 : ‖w‖ ≤ (charPathPoint P 1 s).re := by rw [hpt_re]; linarith
      have h2 : (charPathPoint P 1 s).re ≤ ‖charPathPoint P 1 s‖ := Complex.re_le_norm _
      linarith
    refine ⟨?_, hlow, ?_, hgain, ?_⟩
    · intro _
      dsimp [additivePolygon]
      have h_re_pos : 0 < (charPathPoint P 1 s).re := by rw [hpt_re]; linarith
      have h_re_le_V2 : (charPathPoint P 1 s).re ≤ V / 2 := by rw [hpt_re]
      refine ⟨by rw [hpt_re]; linarith, by rw [hpt_re]; linarith, ?_, ?_⟩
      · rw [hpt_im, abs_of_pos h_re_pos]
        exact slope_mul_sub_gt hM hw_im_lt_V h_re_le_V2 (abs_nonneg _)
      · rw [hpt_im, abs_of_pos h_re_pos]
        have : w.re ≤ (charPathPoint P 1 s).re := by rw [hpt_re]; linarith
        exact obstacle_monotone (by linarith) this hw_obs
    · exact charPath_lower_from_gain_and_norm hgain (Or.inl hsign) hlow
    · rw [hlen]
      exact leg_len_le rfl (by linarith) hV_pos hR1_pos (by linarith)
  · dsimp
    have hpt_re := pathNeg_two_re w V s
    have hpt_im := pathNeg_two_im w V s
    have hlen : charPathLength P 2 s = V / 2 - w.re := by
      rw [charPathLength_two, hdiff0, hdiff1, hdiff2]; ring
    have hgain : S.sign * (charPathPoint P 2 s - w).re ≤ -(charPathLength P 2 s / 4) := by
      rw [hsign, hlen, Complex.sub_re, hpt_re]
      have hle := leg1_gain (by linarith : 0 ≤ V / 2 - w.re)
      linarith
    have hlow : ‖w‖ / 3 ≤ ‖charPathPoint P 2 s‖ := by
      have h1 : ‖w‖ ≤ (charPathPoint P 2 s).re := by rw [hpt_re]; linarith
      have h2 : (charPathPoint P 2 s).re ≤ ‖charPathPoint P 2 s‖ := Complex.re_le_norm _
      linarith
    refine ⟨?_, hlow, ?_, hgain, ?_⟩
    · intro _
      dsimp [additivePolygon]
      have h_re_pos : 0 < (charPathPoint P 2 s).re := by rw [hpt_re]; linarith
      have h_re_le_V2 : (charPathPoint P 2 s).re ≤ V / 2 := by rw [hpt_re]
      refine ⟨by rw [hpt_re]; linarith, by rw [hpt_re]; linarith, ?_, ?_⟩
      · rw [hpt_im, abs_of_pos h_re_pos]
        exact slope_mul_sub_gt hM hw_im_lt_V h_re_le_V2 (abs_nonneg _)
      · rw [hpt_im, abs_of_pos h_re_pos]
        have : w.re ≤ (charPathPoint P 2 s).re := by rw [hpt_re]; linarith
        exact obstacle_monotone (by linarith) this hw_obs
    · exact charPath_lower_from_gain_and_norm hgain (Or.inl hsign) hlow
    · rw [hlen]
      exact leg_len_le rfl (by linarith) hV_pos hR1_pos (by linarith)
  · dsimp
    have hpt_re := pathNeg_three_re w V s
    have hpt_im := pathNeg_three_im w V s
    have hlen_le : charPathLength P 3 s ≤ (V / 2 - w.re) + s * (V / 2 + R₁) := by
      rw [charPathLength_three, hdiff0, hdiff1, hdiff2]
      have : s * ‖P 4 - P 3‖ ≤ s * (V / 2 + R₁) := mul_le_mul_of_nonneg_left hP_diff3_norm_le hs0
      linarith
    have hgain : S.sign * (charPathPoint P 3 s - w).re ≤ -(charPathLength P 3 s / 4) := by
      rw [hsign, Complex.sub_re, hpt_re]
      have hle := leg3_gain hVR hw_re_le_R1 hs0 hs1 hR1_pos hlen_le
      linarith
    have hlow : ‖w‖ / 3 ≤ ‖charPathPoint P 3 s‖ := by
      have h1 : ‖w‖ ≤ (charPathPoint P 3 s).re := by
        rw [hpt_re]
        have := leg3_re_ge_R1 hVR hs0 hR1_pos
        linarith [hwR]
      have h2 : (charPathPoint P 3 s).re ≤ ‖charPathPoint P 3 s‖ := Complex.re_le_norm _
      linarith
    refine ⟨?_, hlow, ?_, hgain, ?_⟩
    · intro hks
      have hs_lt : s < 1 := by
        rcases hks with hk | hs_lt
        · exfalso; revert hk; decide
        · exact hs_lt
      dsimp [additivePolygon]
      have h_re_pos : 0 < (charPathPoint P 3 s).re := by
        rw [hpt_re]
        have := leg3_re_ge_R1 hVR hs0 hR1_pos
        linarith
      have h_re_lt_V : (charPathPoint P 3 s).re < V := by
        rw [hpt_re]
        have : (1 + s) * (V / 2) < 2 * (V / 2) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
        linarith
      refine ⟨by rw [hpt_re]; linarith, h_re_lt_V, ?_, ?_⟩
      · rw [hpt_im, abs_of_pos h_re_pos]
        have : |(1 - s) * w.im| = (1 - s) * |w.im| := by rw [abs_mul, abs_of_nonneg (by linarith)]
        rw [this, hpt_re]
        exact leg3_slope hM hw_im_lt_V hs_lt (abs_nonneg _)
      · rw [hpt_im, abs_of_pos h_re_pos, hpt_re]
        have heq : (if upper then (1 - s) * w.im else -((1 - s) * w.im)) = (1 - s) * (if upper then w.im else -w.im) := by
          cases upper <;> simp
        rw [heq]
        have hhang : -(L.geometry.tilt / 64 * R₁) < (if upper then w.im else -w.im) := by
          have : L.geometry.tilt / 64 * w.re ≤ L.geometry.tilt / 64 * R₁ := mul_le_mul_of_nonneg_left hw_re_le_R1 (by linarith)
          linarith [hang]
        exact leg3_obstacle htilt_pos hobs_lt hq0_pos hR₁ hR1_pos hVR hs0 hs1 hhang
    · exact charPath_lower_from_gain_and_norm hgain (Or.inl hsign) hlow
    · have hbound := @leg3_len_bound V w.re s R₁ hs1 (by linarith) (by linarith) (by linarith)
      have hle : charPathLength P 3 s ≤ V + R₁ := hlen_le.trans hbound
      exact leg_len_le rfl hle hV_pos hR1_pos (by linarith)

private lemma leg_len_le3 {ℓ V R₁ F : ℝ} (hV : V = F * R₁) (hℓ : ℓ ≤ V + 3 * R₁)
    (hVpos : 0 < V) (hRpos : 0 < R₁) :
    ℓ ≤ 3 * (F + 2) * R₁ := by
  have : 3 * (F + 2) * R₁ = 3 * V + 6 * R₁ := by
    calc 3 * (F + 2) * R₁ = 3 * (F * R₁) + 6 * R₁ := by ring
    _ = 3 * V + 6 * R₁ := by rw [hV]
  linarith

private lemma pos_sigma_sq (upper : Bool) (h : ℝ) :
    (if upper then (1 : ℝ) else -1) * ((if upper then (1 : ℝ) else -1) * h) = h := by
  cases upper <;> { dsimp; ring }

private lemma pos_sigma_abs (upper : Bool) :
    |(if upper then (1 : ℝ) else -1)| = (1 : ℝ) := by
  cases upper <;> simp

private lemma pos_sigma_cases (upper : Bool) :
    (if upper then (1 : ℝ) else -1) = 1 ∨ (if upper then (1 : ℝ) else -1) = -1 := by
  cases upper <;> simp

private lemma pos_sigma_im (upper : Bool) (y : ℝ) :
    (if upper then y else -y) = (if upper then (1 : ℝ) else -1) * y := by
  cases upper <;> { dsimp; ring }

private lemma pos_upper_im_eq (upper : Bool) (y : ℝ) :
    (if upper then (if upper then (1 : ℝ) else -1) * y else -((if upper then (1 : ℝ) else -1) * y)) = y := by
  cases upper <;> { dsimp; ring }

private lemma leg2_pos_im_norm (upper : Bool) {h : ℝ} (hh : 0 ≤ h) :
    |(if upper then (1 : ℝ) else -1) * h| = h := by
  cases upper
  · dsimp; rw [neg_one_mul, abs_neg, abs_of_nonneg hh]
  · dsimp; rw [one_mul, abs_of_nonneg hh]

private lemma leg3_pos_im_norm (upper : Bool) {s h : ℝ} (hs1 : s ≤ 1) (hh : 0 ≤ h) :
    |(1 - s) * ((if upper then (1 : ℝ) else -1) * h)| = (1 - s) * h := by
  cases upper
  · dsimp
    rw [neg_one_mul, show (1 - s) * -h = -((1 - s) * h) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (by linarith) hh)]
  · dsimp
    rw [one_mul, abs_of_nonneg (mul_nonneg (by linarith) hh)]

private lemma leg3_pos_upper_im (upper : Bool) {s h : ℝ} :
    (if upper then (1 - s) * ((if upper then (1 : ℝ) else -1) * h)
     else -((1 - s) * ((if upper then (1 : ℝ) else -1) * h))) = (1 - s) * h := by
  cases upper <;> { dsimp; ring }

private lemma leg0_pos_re_bounds {s w_re V R₁ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hw : 0 < w_re) (hwR : w_re ≤ R₁) (hVR : R₁ < V) :
    0 < (1 - s / 2) * w_re ∧
    (1 - s / 2) * w_re < V ∧
    w_re / 2 ≤ (1 - s / 2) * w_re ∧
    (1 - s / 2) * w_re ≤ w_re := by
  have h1 : 1 / 2 ≤ 1 - s / 2 := by linarith
  have h2 : 1 - s / 2 ≤ 1 := by linarith
  have hpos : 0 < (1 - s / 2) * w_re := by
    have : 0 < (1 / 2) * w_re := by linarith
    have : (1 / 2) * w_re ≤ (1 - s / 2) * w_re := mul_le_mul_of_nonneg_right h1 (by linarith)
    linarith
  have hle : (1 - s / 2) * w_re ≤ R₁ := by
    calc (1 - s / 2) * w_re ≤ 1 * w_re := mul_le_mul_of_nonneg_right h2 (by linarith)
    _ = w_re := by ring
    _ ≤ R₁ := hwR
  have hlt : (1 - s / 2) * w_re < V := hle.trans_lt hVR
  have hhalf : w_re / 2 ≤ (1 - s / 2) * w_re := by
    have : (1 / 2) * w_re ≤ (1 - s / 2) * w_re := mul_le_mul_of_nonneg_right h1 (by linarith)
    linarith
  have hle_w : (1 - s / 2) * w_re ≤ w_re := by
    calc (1 - s / 2) * w_re ≤ 1 * w_re := mul_le_mul_of_nonneg_right h2 (by linarith)
    _ = w_re := by ring
  exact ⟨hpos, hlt, hhalf, hle_w⟩

private lemma leg2_pos_re_bounds {s w_re V : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hw : 0 ≤ w_re) (hV : 0 < V) (hwV : w_re ≤ V) :
    -(V / 2) ≤ (1 - s) * (w_re / 2) - s * (V / 2) ∧
    (1 - s) * (w_re / 2) - s * (V / 2) ≤ w_re / 2 ∧
    |(1 - s) * (w_re / 2) - s * (V / 2)| ≤ V / 2 := by
  have h1 : -(V / 2) ≤ (1 - s) * (w_re / 2) - s * (V / 2) := by
    have : (1 - s) * (-(V / 2)) ≤ (1 - s) * (w_re / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have : (1 - s) * (-(V / 2)) - s * (V / 2) = -(V / 2) := by ring
    linarith
  have h2 : (1 - s) * (w_re / 2) - s * (V / 2) ≤ w_re / 2 := by
    have : (1 - s) * (w_re / 2) ≤ 1 * (w_re / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have : 0 ≤ s * (V / 2) := mul_nonneg hs0 (by linarith)
    linarith
  have h3 : |(1 - s) * (w_re / 2) - s * (V / 2)| ≤ V / 2 := by
    refine abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨h1, h2, h3⟩

private lemma leg3_pos_re_bounds {s V : ℝ} (hs0 : 0 ≤ s) (hs_lt : s < 1) (hV : 0 < V) :
    -V < -(1 + s) * (V / 2) ∧
    -(1 + s) * (V / 2) < V ∧
    |-(1 + s) * (V / 2)| = (1 + s) * (V / 2) := by
  have : (1 + s) * (V / 2) < 2 * (V / 2) :=
    mul_lt_mul_of_pos_right (by linarith) (by linarith)
  have hpos : 0 < (1 + s) * (V / 2) := mul_pos (by linarith) (by linarith)
  have h1 : -V < -(1 + s) * (V / 2) := by linarith
  have h2 : -(1 + s) * (V / 2) < V := by linarith
  have h3 : |-(1 + s) * (V / 2)| = (1 + s) * (V / 2) := by
    have : -(1 + s) * (V / 2) = -((1 + s) * (V / 2)) := by ring
    rw [this, abs_neg, abs_of_pos hpos]
  exact ⟨h1, h2, h3⟩

private lemma pos_h_sub_le {w : ℂ} {upper : Bool} {tilt : ℝ}
    (hw : 0 < w.re) (htilt : tilt ≤ 1 / 8)
    (hang : -(tilt / 64 * w.re) < (if upper then w.im else -w.im)) :
    max ((if upper then (1 : ℝ) else -1) * w.im) (‖w‖ / 2) - (if upper then (1 : ℝ) else -1) * w.im ≤ w.re := by
  set σy := (if upper then (1 : ℝ) else -1) * w.im
  have hσ_hang : -(tilt / 64 * w.re) < σy := by
    have : (if upper then w.im else -w.im) = σy := pos_sigma_im upper w.im
    linarith [hang]
  by_cases hcase : ‖w‖ / 2 ≤ σy
  · have : max σy (‖w‖ / 2) = σy := max_eq_left hcase
    linarith
  · have hnot : σy < ‖w‖ / 2 := not_le.mp hcase
    have : max σy (‖w‖ / 2) = ‖w‖ / 2 := max_eq_right (le_of_lt hnot)
    rw [this]
    by_cases h0 : 0 ≤ σy
    · have him : |w.im| ≤ ‖w‖ / 2 := by
        have : |σy| = |w.im| := by
          dsimp [σy]
          rw [abs_mul, pos_sigma_abs upper, one_mul]
        rw [← this, abs_of_nonneg h0]
        linarith
      have hnorm := norm_le_three_half_re_of_im_le hw him
      linarith
    · have hneg : σy < 0 := not_le.mp h0
      have him : |w.im| ≤ ‖w‖ / 2 := by
        have heq : |σy| = |w.im| := by
          dsimp [σy]
          rw [abs_mul, pos_sigma_abs upper, one_mul]
        have : |σy| = -σy := abs_of_neg hneg
        rw [← heq, this]
        have : -σy < tilt / 64 * w.re := by linarith
        have h1 : tilt / 64 * w.re ≤ (1 / 512) * w.re :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h2 : w.re ≤ ‖w‖ := Complex.re_le_norm w
        linarith
      have hnorm := norm_le_three_half_re_of_im_le hw him
      have : -σy < tilt / 64 * w.re := by linarith
      have : tilt / 64 * w.re ≤ (1 / 512) * w.re :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith

private lemma pos_abs_im_le_h {w : ℂ} {upper : Bool} {tilt : ℝ}
    (hw : 0 < w.re) (htilt : tilt < 1 / 8)
    (hang : -(tilt / 64 * w.re) < (if upper then w.im else -w.im)) :
    |w.im| ≤ max ((if upper then (1 : ℝ) else -1) * w.im) (‖w‖ / 2) := by
  set σ := if upper then (1 : ℝ) else -1
  have hσ_abs : |σ| = 1 := pos_sigma_abs upper
  have hσ_im : |w.im| = |σ * w.im| := by
    rw [abs_mul, hσ_abs, one_mul]
  have h_hang : -(tilt / 64 * w.re) < σ * w.im := by
    have : (if upper then w.im else -w.im) = σ * w.im := pos_sigma_im upper w.im
    linarith [hang]
  by_cases h0 : 0 ≤ σ * w.im
  · rw [hσ_im, abs_of_nonneg h0]
    exact le_max_left _ _
  · have hneg : σ * w.im < 0 := not_le.mp h0
    rw [hσ_im, abs_of_neg hneg]
    have : -(σ * w.im) < tilt / 64 * w.re := by linarith
    have h1 : tilt / 64 * w.re ≤ (1 / 512) * w.re :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have _h2 : w.re ≤ ‖w‖ := Complex.re_le_norm w
    have : -(σ * w.im) ≤ ‖w‖ / 2 := by linarith [norm_nonneg w]
    exact this.trans (le_max_right _ _)

private lemma obstacle_at_half_re {obstacle tilt q₀ : ℝ} {w : ℂ} {upper : Bool}
    (htilt_pos : 0 < tilt) (_htilt_small : tilt < 1 / 8)
    (hobs_lt : obstacle < tilt / 4)
    (hq0_pos : 0 < q₀)
    (hw_obs_half : obstacle * q₀ - tilt * (w.re / 2) < (if upper then w.im / 2 else -(w.im / 2)))
    (hang : -(tilt / 64 * w.re) < (if upper then w.im else -w.im))
    (hw_re_pos : 0 < w.re) (hq0_lt_w : q₀ < ‖w‖) :
    obstacle * q₀ - tilt * (w.re / 2) < (if upper then w.im else -w.im) := by
  set σy := if upper then w.im else -w.im
  have hhalf : (if upper then w.im / 2 else -(w.im / 2)) = σy / 2 := by
    cases upper
    · dsimp [σy]; ring
    · dsimp [σy]
  rw [hhalf] at hw_obs_half
  by_cases hσ : 0 ≤ σy
  · linarith
  · have hneg : σy < 0 := not_le.mp hσ
    have h_abs_y : |w.im| = -σy := by
      have : |σy| = |w.im| := by cases upper <;> simp [σy]
      rw [← this, abs_of_neg hneg]
    have him_le : |w.im| ≤ ‖w‖ / 2 := by
      rw [h_abs_y]
      have : -σy < tilt / 64 * w.re := by linarith
      have h1 : tilt / 64 * w.re ≤ (1 / 512) * w.re :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h2 : w.re ≤ ‖w‖ := Complex.re_le_norm w
      linarith
    have hnorm := norm_le_three_half_re_of_im_le hw_re_pos him_le
    have hq0_le : q₀ < (3 / 2) * w.re := hq0_lt_w.trans_le hnorm
    have h1 : obstacle * q₀ < (3 / 8) * (tilt * w.re) := by
      have hq : obstacle * q₀ < (tilt / 4) * ((3 / 2) * w.re) := by
        have h1 : obstacle * q₀ < (tilt / 4) * q₀ := mul_lt_mul_of_pos_right hobs_lt hq0_pos
        have h2 : (tilt / 4) * q₀ < (tilt / 4) * ((3 / 2) * w.re) :=
          mul_lt_mul_of_pos_left hq0_le (by linarith)
        linarith
      have : (tilt / 4) * ((3 / 2) * w.re) = (3 / 8) * (tilt * w.re) := by ring
      linarith
    have h2 : obstacle * q₀ - tilt * (w.re / 2) < -(1 / 8) * (tilt * w.re) := by
      have : tilt * (w.re / 2) = (1 / 2) * (tilt * w.re) := by ring
      linarith
    have h3 : -(1 / 8) * (tilt * w.re) ≤ -(tilt / 64 * w.re) := by
      have : -(tilt / 64 * w.re) = -(1 / 64) * (tilt * w.re) := by ring
      have _hT : 0 < tilt * w.re := mul_pos htilt_pos hw_re_pos
      linarith
    linarith [hang]

private lemma norm_ge_third_of_re_half_and_im {ζ w : ℂ} (hre : w.re / 2 ≤ ζ.re) (him : |w.im| = |ζ.im|)
    (hw : 0 < w.re) :
    ‖w‖ / 3 ≤ ‖ζ‖ := by
  by_cases h : |w.im| ≤ ‖w‖ / 2
  · have hnorm := norm_le_three_half_re_of_im_le hw h
    have h1 : ‖w‖ / 3 ≤ ζ.re := by linarith
    have h2 : ζ.re ≤ ‖ζ‖ := Complex.re_le_norm ζ
    linarith
  · have hnot : ‖w‖ / 2 < |w.im| := not_le.mp h
    have h1 : ‖w‖ / 3 ≤ |ζ.im| := by rw [← him]; linarith [norm_nonneg w]
    have h2 : |ζ.im| ≤ ‖ζ‖ := Complex.abs_im_le_norm ζ
    linarith

private lemma leg1_norm_lower {ζ w : ℂ}
    (hre : ζ.re = w.re / 2)
    (hw : 0 < w.re)
    (hcase : |w.im| ≤ ‖w‖ / 2) :
    ‖w‖ / 3 ≤ ‖ζ‖ := by
  have hnorm := norm_le_three_half_re_of_im_le hw hcase
  have h1 : ‖w‖ / 3 ≤ ζ.re := by rw [hre]; linarith
  have h2 : ζ.re ≤ ‖ζ‖ := Complex.re_le_norm ζ
  linarith

private lemma leg1_norm_lower_of_ge {ζ w : ℂ} {σ h s : ℝ}
    (hσσ : σ * (σ * h) = h) (hσ_abs : |σ| = 1) (hh : ‖w‖ / 2 ≤ h)
    (him : ζ.im = (1 - s) * w.im + s * (σ * h))
    (hs0 : 0 ≤ s) (_hs1 : s ≤ 1)
    (h_im_ge : ‖w‖ / 2 ≤ σ * w.im) :
    ‖w‖ / 3 ≤ ‖ζ‖ := by
  have h_σ_im : ‖w‖ / 2 ≤ σ * ζ.im := by
    rw [him]
    have : σ * ((1 - s) * w.im + s * (σ * h)) = (1 - s) * (σ * w.im) + s * (σ * (σ * h)) := by ring
    rw [this, hσσ]
    have h1 : (1 - s) * (‖w‖ / 2) ≤ (1 - s) * (σ * w.im) :=
      mul_le_mul_of_nonneg_left h_im_ge (by linarith)
    have h2 : s * (‖w‖ / 2) ≤ s * h :=
      mul_le_mul_of_nonneg_left hh hs0
    linarith
  have hle : |σ * ζ.im| ≤ ‖ζ‖ := by
    rw [abs_mul, hσ_abs, one_mul]
    exact Complex.abs_im_le_norm ζ
  have : ‖w‖ / 3 ≤ σ * ζ.im := by linarith [norm_nonneg w]
  linarith [le_abs_self (σ * ζ.im)]

private lemma leg1_pos_norm_lower {ζ w : ℂ} {upper : Bool} {tilt h s : ℝ}
    (hre : ζ.re = w.re / 2) (hw_re : 0 < w.re) (htilt : tilt < 1 / 8)
    (hang : -(tilt / 64 * w.re) < (if upper then w.im else -w.im))
    (hh : ‖w‖ / 2 ≤ h)
    (him : ζ.im = (1 - s) * w.im + s * ((if upper then (1 : ℝ) else -1) * h))
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖w‖ / 3 ≤ ‖ζ‖ := by
  set σ := if upper then (1 : ℝ) else -1
  by_cases hcase : |w.im| ≤ ‖w‖ / 2
  · exact leg1_norm_lower hre hw_re hcase
  · have _hnot : ‖w‖ / 2 < |w.im| := not_le.mp hcase
    have hσ_abs : |σ| = 1 := pos_sigma_abs upper
    have hσ_y : (if upper then w.im else -w.im) = σ * w.im := pos_sigma_im upper w.im
    have h_σ_nonneg : 0 ≤ σ * w.im := by
      by_contra! hneg
      have : - (σ * w.im) < tilt / 64 * w.re := by linarith [hang, hσ_y]
      have h1 : tilt / 64 * w.re ≤ (1 / 512) * w.re :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h2 : |σ * w.im| = - (σ * w.im) := abs_of_neg hneg
      have h3 : |σ * w.im| = |w.im| := by rw [abs_mul, hσ_abs, one_mul]
      linarith [Complex.re_le_norm w]
    have _h_abs_eq : σ * w.im = |w.im| := by
      have : |σ * w.im| = |w.im| := by rw [abs_mul, hσ_abs, one_mul]
      rw [← this, abs_of_nonneg h_σ_nonneg]
    have h_im_ge : ‖w‖ / 2 ≤ σ * w.im := by linarith
    have hσσ : σ * (σ * h) = h := pos_sigma_sq upper h
    exact leg1_norm_lower_of_ge hσσ hσ_abs hh him hs0 hs1 h_im_ge

private lemma leg1_pos_im_le_h {w : ℂ} {upper : Bool} {h s : ℝ}
    (him_le_h : |w.im| ≤ h)
    (hh_nonneg : 0 ≤ h) (hs0 : 0 ≤ s) (_hs1 : s ≤ 1) :
    |(1 - s) * w.im + s * ((if upper then (1 : ℝ) else -1) * h)| ≤ h := by
  set σ := if upper then (1 : ℝ) else -1
  have htri := abs_add_le ((1 - s) * w.im) (s * (σ * h))
  refine htri.trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - s), abs_of_nonneg hs0]
  have hσ_abs : |σ| = 1 := pos_sigma_abs upper
  rw [hσ_abs, one_mul, abs_of_nonneg hh_nonneg]
  have : (1 - s) * |w.im| ≤ (1 - s) * h := mul_le_mul_of_nonneg_left him_le_h (by linarith)
  linarith

private lemma leg1_pos_upper_im_ge {w : ℂ} {upper : Bool} {h s : ℝ}
    (h_le_h : (if upper then (1 : ℝ) else -1) * w.im ≤ h) (hs0 : 0 ≤ s) :
    (if upper then w.im else -w.im) ≤
    (if upper then (1 - s) * w.im + s * ((if upper then (1 : ℝ) else -1) * h)
     else -((1 - s) * w.im + s * ((if upper then (1 : ℝ) else -1) * h))) := by
  set σ := if upper then (1 : ℝ) else -1
  have h1 : (if upper then w.im else -w.im) = σ * w.im := pos_sigma_im upper w.im
  have h2 : (if upper then (1 - s) * w.im + s * (σ * h)
             else -((1 - s) * w.im + s * (σ * h))) = σ * ((1 - s) * w.im + s * (σ * h)) :=
    pos_sigma_im upper _
  rw [h1, h2]
  have : σ * ((1 - s) * w.im + s * (σ * h)) = (1 - s) * (σ * w.im) + s * (σ * (σ * h)) := by ring
  rw [this, pos_sigma_sq upper h]
  have : s * (σ * w.im) ≤ s * h := mul_le_mul_of_nonneg_left h_le_h hs0
  linarith

private lemma leg0_pos_gain {s w_re : ℝ} (hs0 : 0 ≤ s) (hw : 0 ≤ w_re) :
    s * (w_re / 2) / 4 ≤ s * (w_re / 2) := by
  have : 0 ≤ s * (w_re / 2) := mul_nonneg hs0 (by linarith)
  linarith

private lemma leg1_pos_gain {w_re s h_sub ℓ : ℝ} (hw : 0 ≤ w_re) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h_sub_le : h_sub ≤ w_re) (hℓ : ℓ = w_re / 2 + s * h_sub) :
    ℓ / 4 ≤ w_re / 2 := by
  have : s * h_sub ≤ 1 * w_re := by
    calc s * h_sub ≤ s * w_re := mul_le_mul_of_nonneg_left h_sub_le hs0
    _ ≤ 1 * w_re := mul_le_mul_of_nonneg_right hs1 hw
  linarith

private lemma leg2_pos_gain {w_re V s h_sub ℓ : ℝ} (hw : 0 ≤ w_re) (hV : 0 ≤ V)
    (hs0 : 0 ≤ s) (_hs1 : s ≤ 1)
    (h_sub_le : h_sub ≤ w_re)
    (hℓ : ℓ = w_re / 2 + h_sub + s * ((V + w_re) / 2)) :
    ℓ / 4 ≤ w_re / 2 + s * ((V + w_re) / 2) := by
  have _h1 : (w_re / 2 + h_sub) / 4 ≤ w_re / 2 := by linarith
  have _h2 : (s * ((V + w_re) / 2)) / 4 ≤ s * ((V + w_re) / 2) := by
    have : 0 ≤ s * ((V + w_re) / 2) := mul_nonneg hs0 (by linarith)
    linarith
  linarith

private lemma leg3_pos_gain {w_re V R₁ s h_diff h ℓ : ℝ} (hw : 0 ≤ w_re) (hwR : w_re ≤ R₁)
    (hR : 0 < R₁) (hV : 8 * R₁ < V) (hs0 : 0 ≤ s) (_hs1 : s ≤ 1)
    (hh : h ≤ R₁) (h_diff_le : h_diff ≤ w_re)
    (hℓ : ℓ ≤ w_re / 2 + h_diff + (V + w_re) / 2 + s * (V / 2 + h)) :
    ℓ / 4 ≤ w_re + (1 + s) * (V / 2) := by
  have _hV_pos : 0 < V := by linarith
  have h1 : w_re / 2 + h_diff + (V + w_re) / 2 ≤ V / 2 + 2 * R₁ := by linarith
  have h2 : s * (V / 2 + h) ≤ s * V := by
    have : V / 2 + h ≤ V := by linarith
    have := mul_le_mul_of_nonneg_left this hs0
    linarith
  have _h3 : ℓ ≤ V / 2 + 2 * R₁ + s * V := by linarith
  have _h4 : (V / 2 + 2 * R₁) / 4 ≤ V / 2 := by linarith
  have _h5 : (s * V) / 4 ≤ (1 + s) * (V / 2) - V / 2 := by
    have : (1 + s) * (V / 2) - V / 2 = (s * V) / 2 := by ring
    rw [this]
    have : 0 ≤ s * V := mul_nonneg hs0 (by linarith)
    linarith
  linarith

private lemma leg3_pos_obstacle {obstacle tilt q₀ R₁ V s h : ℝ}
    (htilt : 0 < tilt) (hobs : obstacle < tilt / 4) (hq0_pos : 0 < q₀)
    (_hqR : 4 * q₀ < R₁) (hRpos : 0 < R₁)
    (hV : 8 * R₁ < V) (hs0 : 0 ≤ s) (_hs1 : s ≤ 1)
    (hh : 0 ≤ h) :
    obstacle * q₀ - tilt * ((1 + s) * (V / 2)) < (1 - s) * h := by
  have _hq0 : q₀ < R₁ / 4 := by linarith
  have _hobs_q0 : obstacle * q₀ < (tilt / 16) * R₁ := by
    have h1 : obstacle * q₀ < (tilt / 4) * (R₁ / 4) := by nlinarith
    linarith
  have hV_re : 4 * R₁ < (1 + s) * (V / 2) := by
    have : 1 * (4 * R₁) < 1 * (V / 2) := by linarith
    have : 1 * (V / 2) ≤ (1 + s) * (V / 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have _htilt_re : 4 * tilt * R₁ < tilt * ((1 + s) * (V / 2)) := by
    have : tilt * (4 * R₁) < tilt * ((1 + s) * (V / 2)) := mul_lt_mul_of_pos_left hV_re htilt
    linarith
  have _hT : 0 < tilt * R₁ := mul_pos htilt hRpos
  have hleft : obstacle * q₀ - tilt * ((1 + s) * (V / 2)) < 0 := by
    calc obstacle * q₀ - tilt * ((1 + s) * (V / 2)) < (tilt / 16) * R₁ - 4 * tilt * R₁ := by linarith
    _ < 0 := by
      have : (tilt / 16) * R₁ - 4 * tilt * R₁ = - (63 / 16) * (tilt * R₁) := by ring
      rw [this]
      nlinarith
  have hright : 0 ≤ (1 - s) * h := mul_nonneg (by linarith) hh
  linarith

private lemma exists_charPath_sign_pos {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (upper : Bool) {q₀ R₁ : ℝ}
    (hq₀ : L.geometry.threshold < q₀) (hR₁ : 4 * q₀ < R₁) {w : ℂ}
    (hw : w ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₁ upper)
    (hre : 0 < w.re) (hwR : ‖w‖ ≤ R₁) (hz : w / 2 ∈ L.geometry.innerRoom upper q₀ R₁)
    (hang : -(L.geometry.tilt / 64 * w.re) < (if upper then w.im else -w.im))
    (hsign : S.sign = 1) :
    ∃ P : Fin 5 → ℂ, P 0 = w ∧ P 4 = fiberVertex L R₁ ∧
      ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
        ((k : ℕ) < 3 ∨ s < 1 →
          charPathPoint P k s ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
            L.geometry.tilt q₀ R₁ upper) ∧
        ‖w‖ / 3 ≤ ‖charPathPoint P k s‖ ∧ charPathLength P k s / 24 ≤ ‖charPathPoint P k s‖ ∧
        S.sign * (charPathPoint P k s - w).re ≤ -(charPathLength P k s / 4) ∧
        charPathLength P k s ≤ 3 * (L.geometry.factor + 2) * R₁ := by
  have hF : 8 < L.geometry.factor := L.geometry.factor_large
  have hM : 2 < L.geometry.slope := L.geometry.slope_large
  have htilt_pos : 0 < L.geometry.tilt := L.geometry.tilt_positive
  have htilt_lt : L.geometry.tilt < 1 / 8 := L.geometry.tilt_small
  have hobs_pos : 0 < L.geometry.obstacle := L.geometry.obstacle_positive
  have hobs_lt : L.geometry.obstacle < L.geometry.tilt / 4 := L.geometry.obstacle_small
  have _hth : 1 < L.geometry.threshold := L.geometry.threshold_large
  have hq0_pos : 0 < q₀ := by linarith
  have hR1_pos : 0 < R₁ := by linarith
  have hV_pos : 0 < L.geometry.factor * R₁ := mul_pos (by linarith) hR1_pos
  have hVR : 8 * R₁ < L.geometry.factor * R₁ := mul_lt_mul_of_pos_right hF hR1_pos
  have hw_re_le_norm : w.re ≤ ‖w‖ := Complex.re_le_norm w
  have _hw_im_le_norm : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have hw_re_le_R1 : w.re ≤ R₁ := hw_re_le_norm.trans hwR
  have _hw_im_le_R1 : |w.im| ≤ R₁ := _hw_im_le_norm.trans hwR
  have _hw_im_lt_V : 8 * |w.im| < L.geometry.factor * R₁ := by linarith
  have hq0_lt_w : q₀ < ‖w‖ := by
    have := hz.2.1
    have : ‖w / 2‖ = ‖w‖ / 2 := by simp
    linarith
  set V := L.geometry.factor * R₁
  have hV_eq : L.geometry.factor * R₁ = V := rfl
  have hV_neg_eq : -L.geometry.factor * R₁ = -V := by rw [neg_mul, hV_eq]
  set σ := if upper then (1 : ℝ) else -1
  set h := max (σ * w.im) (‖w‖ / 2)
  have hh_nonneg : 0 ≤ h := by dsimp [h]; linarith [le_max_right (σ * w.im) (‖w‖ / 2), norm_nonneg w]
  have hh_ge_w2 : ‖w‖ / 2 ≤ h := by dsimp [h]; exact le_max_right _ _
  have hh_gt_q0 : q₀ / 2 < h := by linarith
  have hh_le_R1 : h ≤ R₁ := by
    dsimp [h]
    refine max_le ?_ (by linarith [hwR])
    calc σ * w.im ≤ |σ * w.im| := le_abs_self _
    _ = |w.im| := by
      rw [abs_mul, pos_sigma_abs upper, one_mul]
    _ ≤ ‖w‖ := Complex.abs_im_le_norm w
    _ ≤ R₁ := hwR
  have hh_diff_nonneg : 0 ≤ h - σ * w.im := by dsimp [h]; linarith [le_max_left (σ * w.im) (‖w‖ / 2)]
  have hh_diff_le : h - σ * w.im ≤ w.re := by
    have : (if upper then (1 : ℝ) else -1) * w.im = σ * w.im := rfl
    rw [← this]
    exact pos_h_sub_le hre (by linarith) hang
  have him_le_h : |w.im| ≤ h := pos_abs_im_le_h hre htilt_lt hang
  have _hσ_y : (if upper then w.im else -w.im) = σ * w.im := pos_sigma_im upper w.im
  set P := pathPos w V σ h
  use P
  refine ⟨rfl, ?_, ?_⟩
  · dsimp only [P]
    unfold fiberVertex
    split_ifs with h_neg
    · exfalso; linarith [hsign, h_neg]
    · rfl
  intro k s hs
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hdiff0 : ‖P 1 - P 0‖ = w.re / 2 := pathPos_diff_zero w V σ h (by linarith)
  have hdiff1 : ‖P 2 - P 1‖ = h - σ * w.im := pathPos_diff_one w V σ h (pos_sigma_cases upper) hh_diff_nonneg
  have hdiff2 : ‖P 3 - P 2‖ = (V + w.re) / 2 := pathPos_diff_two w V σ h (by linarith) (by linarith)
  have hdiff3_le : ‖P 4 - P 3‖ ≤ V / 2 + h := pathPos_diff_three_le w V σ h (by linarith) (pos_sigma_cases upper) hh_nonneg
  fin_cases k
  · dsimp
    have hpt_re := pathPos_zero_re w V σ h s
    have hpt_im := pathPos_zero_im w V σ h s
    have hlen : charPathLength P 0 s = s * (w.re / 2) := by
      rw [charPathLength_zero, hdiff0]
    have hgain : S.sign * (charPathPoint P 0 s - w).re ≤ -(charPathLength P 0 s / 4) := by
      rw [hsign, hlen, one_mul, Complex.sub_re, hpt_re]
      have : (1 - s / 2) * w.re - w.re = -(s * (w.re / 2)) := by ring
      rw [this]
      have hle := leg0_pos_gain hs0 (by linarith : 0 ≤ w.re)
      linarith
    have hlow : ‖w‖ / 3 ≤ ‖charPathPoint P 0 s‖ := by
      have hre_le : w.re / 2 ≤ (charPathPoint P 0 s).re := by
        rw [hpt_re]
        have : (1 - s / 2) * w.re - w.re / 2 = (1 - s) * (w.re / 2) := by ring
        have : 0 ≤ (1 - s) * (w.re / 2) := mul_nonneg (by linarith) (by linarith)
        linarith
      have him_eq : |w.im| = |(charPathPoint P 0 s).im| := by rw [hpt_im]
      exact norm_ge_third_of_re_half_and_im hre_le him_eq hre
    refine ⟨?_, hlow, ?_, hgain, ?_⟩
    · intro _
      dsimp [additivePolygon]
      rw [hV_neg_eq, hV_eq]
      obtain ⟨h_re_pos, h_re_lt_V, h_re_ge_half, h_re_le_w⟩ :=
        leg0_pos_re_bounds hs0 hs1 hre hw_re_le_R1 (by linarith : R₁ < V)
      refine ⟨by rw [hpt_re]; linarith, by rw [hpt_re]; exact h_re_lt_V, ?_, ?_⟩
      · rw [hpt_im, hpt_re, abs_of_pos h_re_pos]
        have hw_slope : |w.im| < L.geometry.slope * (V - w.re) := by
          have := hw.2.2.1
          rwa [abs_of_pos hre, hV_eq] at this
        have : L.geometry.slope * (V - w.re) ≤ L.geometry.slope * (V - (1 - s / 2) * w.re) :=
          mul_le_mul_of_nonneg_left (by linarith [h_re_le_w]) (by linarith)
        linarith
      · rw [hpt_im, hpt_re, abs_of_pos h_re_pos]
        have hw_obs_half := hz.1.2.2.2
        have hre_half_pos : 0 < (w / 2).re := by
          have : (w / 2).re = w.re / 2 := by simp
          linarith
        rw [abs_of_pos hre_half_pos] at hw_obs_half
        have h_im_half : (w / 2).im = w.im / 2 := by simp
        have h_re_half : (w / 2).re = w.re / 2 := by simp
        rw [h_im_half, h_re_half] at hw_obs_half
        have hobs_half := obstacle_at_half_re htilt_pos htilt_lt hobs_lt hq0_pos hw_obs_half hang hre hq0_lt_w
        have : L.geometry.obstacle * q₀ - L.geometry.tilt * ((1 - s / 2) * w.re) ≤
            L.geometry.obstacle * q₀ - L.geometry.tilt * (w.re / 2) := by
          have : - L.geometry.tilt * ((1 - s / 2) * w.re) ≤ - L.geometry.tilt * (w.re / 2) := by
            have : L.geometry.tilt * (w.re / 2) ≤ L.geometry.tilt * ((1 - s / 2) * w.re) :=
              mul_le_mul_of_nonneg_left h_re_ge_half (by linarith)
            linarith
          linarith
        linarith
    · exact charPath_lower_from_gain_and_norm hgain (Or.inr hsign) hlow
    · rw [hlen]
      have : s * (w.re / 2) ≤ V + 3 * R₁ := by
        have : s * (w.re / 2) ≤ 1 * (R₁ / 2) := by
          have : s * (w.re / 2) ≤ 1 * (w.re / 2) := mul_le_mul_of_nonneg_right hs1 (by linarith)
          linarith
        linarith
      exact leg_len_le3 rfl this hV_pos hR1_pos
  · dsimp
    have hpt_re := pathPos_one_re w V σ h s
    have hpt_im := pathPos_one_im w V σ h s
    have hlen : charPathLength P 1 s = w.re / 2 + s * (h - σ * w.im) := by
      rw [charPathLength_one, hdiff0, hdiff1]
    have hgain : S.sign * (charPathPoint P 1 s - w).re ≤ -(charPathLength P 1 s / 4) := by
      rw [hsign, one_mul, Complex.sub_re, hpt_re]
      have : w.re / 2 - w.re = -(w.re / 2) := by ring
      rw [this]
      have hle := leg1_pos_gain (by linarith : 0 ≤ w.re) hs0 hs1 hh_diff_le hlen
      linarith
    have hlow : ‖w‖ / 3 ≤ ‖charPathPoint P 1 s‖ :=
      leg1_pos_norm_lower hpt_re hre htilt_lt hang hh_ge_w2 hpt_im hs0 hs1
    refine ⟨?_, hlow, ?_, hgain, ?_⟩
    · intro _
      dsimp [additivePolygon]
      rw [hV_neg_eq, hV_eq]
      have h_re_pos : 0 < (charPathPoint P 1 s).re := by rw [hpt_re]; linarith
      refine ⟨by rw [hpt_re]; linarith, by rw [hpt_re]; linarith, ?_, ?_⟩
      · have him_le_h_pt : |(charPathPoint P 1 s).im| ≤ h := by
          rw [hpt_im]
          exact leg1_pos_im_le_h him_le_h hh_nonneg hs0 hs1
        have h_h_lt : h < L.geometry.slope * (V - R₁) := by
          calc h ≤ R₁ := hh_le_R1
          _ < L.geometry.slope * (V - R₁) := by
            have : R₁ < L.geometry.factor * R₁ / 8 := by linarith
            exact slope_mul_sub_gt hM (by linarith) (by linarith) (by linarith)
        calc |(charPathPoint P 1 s).im| ≤ h := him_le_h_pt
        _ < L.geometry.slope * (V - R₁) := h_h_lt
        _ ≤ L.geometry.slope * (V - |(charPathPoint P 1 s).re|) := by
          rw [abs_of_pos h_re_pos, hpt_re]
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      · rw [abs_of_pos h_re_pos, hpt_re]
        have hw_obs_half := hz.1.2.2.2
        have hre_half_pos : 0 < (w / 2).re := by
          have : (w / 2).re = w.re / 2 := by simp
          linarith
        rw [abs_of_pos hre_half_pos] at hw_obs_half
        have h_im_half : (w / 2).im = w.im / 2 := by simp
        have h_re_half : (w / 2).re = w.re / 2 := by simp
        rw [h_im_half, h_re_half] at hw_obs_half
        have hobs_half := obstacle_at_half_re htilt_pos htilt_lt hobs_lt hq0_pos hw_obs_half hang hre hq0_lt_w
        have h_σ_im_ge : (if upper then w.im else -w.im) ≤
            (if upper then (charPathPoint P 1 s).im else -(charPathPoint P 1 s).im) := by
          rw [hpt_im]
          exact leg1_pos_upper_im_ge (le_max_left _ _) hs0
        linarith
    · exact charPath_lower_from_gain_and_norm hgain (Or.inr hsign) hlow
    · rw [hlen]
      have : w.re / 2 + s * (h - σ * w.im) ≤ V + 3 * R₁ := by
        have : s * (h - σ * w.im) ≤ 1 * R₁ := by
          calc s * (h - σ * w.im) ≤ s * w.re := mul_le_mul_of_nonneg_left hh_diff_le hs0
          _ ≤ 1 * w.re := mul_le_mul_of_nonneg_right hs1 (by linarith)
          _ ≤ 1 * R₁ := by linarith
        linarith
      exact leg_len_le3 rfl this hV_pos hR1_pos
  · dsimp
    have hpt_re := pathPos_two_re w V σ h s
    have hpt_im := pathPos_two_im w V σ h s
    have hlen : charPathLength P 2 s = w.re / 2 + (h - σ * w.im) + s * ((V + w.re) / 2) := by
      rw [charPathLength_two, hdiff0, hdiff1, hdiff2]
    have hgain : S.sign * (charPathPoint P 2 s - w).re ≤ -(charPathLength P 2 s / 4) := by
      rw [hsign, one_mul, Complex.sub_re, hpt_re]
      have : (1 - s) * (w.re / 2) - s * (V / 2) - w.re = -(w.re / 2 + s * ((V + w.re) / 2)) := by ring
      rw [this]
      have hle := leg2_pos_gain (by linarith : 0 ≤ w.re) hV_pos.le hs0 hs1 hh_diff_le hlen
      linarith
    have h_im_norm : |(charPathPoint P 2 s).im| = h := by
      rw [hpt_im]
      exact leg2_pos_im_norm upper hh_nonneg
    have hlow : ‖w‖ / 3 ≤ ‖charPathPoint P 2 s‖ := by
      have h1 : ‖w‖ / 3 ≤ |(charPathPoint P 2 s).im| := by
        rw [h_im_norm]
        linarith [norm_nonneg w]
      have h2 : |(charPathPoint P 2 s).im| ≤ ‖charPathPoint P 2 s‖ := Complex.abs_im_le_norm _
      linarith
    refine ⟨?_, hlow, ?_, hgain, ?_⟩
    · intro _
      dsimp [additivePolygon]
      rw [hV_neg_eq, hV_eq]
      obtain ⟨h_re_ge, h_re_le, _h_abs_re⟩ :=
        leg2_pos_re_bounds hs0 hs1 (by linarith) hV_pos (hw_re_le_R1.trans (by linarith))
      refine ⟨by rw [hpt_re]; linarith [h_re_ge],
              by rw [hpt_re]; linarith [h_re_le, hw_re_le_R1], ?_, ?_⟩
      · rw [h_im_norm]
        calc h ≤ R₁ := hh_le_R1
        _ < L.geometry.slope * (V - V / 2) := by
          have : V - V / 2 = V / 2 := by ring
          rw [this]
          have : 8 * R₁ < V := hVR
          calc R₁ < 2 * (V / 2) := by linarith
          _ < L.geometry.slope * (V / 2) := mul_lt_mul_of_pos_right hM (by linarith)
        _ ≤ L.geometry.slope * (V - |(charPathPoint P 2 s).re|) := by
          rw [hpt_re]
          exact mul_le_mul_of_nonneg_left (by linarith [_h_abs_re]) (by linarith)
      · rw [hpt_im]
        have heq : (if upper then σ * h else -(σ * h)) = h := pos_upper_im_eq upper h
        rw [heq]
        have : L.geometry.obstacle * q₀ - L.geometry.tilt * |(charPathPoint P 2 s).re| < h := by
          have _htilt_abs : 0 ≤ L.geometry.tilt * |(charPathPoint P 2 s).re| :=
            mul_nonneg (by linarith) (abs_nonneg _)
          have : L.geometry.obstacle * q₀ < (1 / 2) * q₀ := by
            calc L.geometry.obstacle * q₀ < (L.geometry.tilt / 4) * q₀ := mul_lt_mul_of_pos_right hobs_lt hq0_pos
            _ < (1 / 8 / 4) * q₀ := mul_lt_mul_of_pos_right (by linarith) hq0_pos
            _ < (1 / 2) * q₀ := by linarith
          linarith [hh_gt_q0]
        exact this
    · exact charPath_lower_from_gain_and_norm hgain (Or.inr hsign) hlow
    · rw [hlen]
      have : w.re / 2 + (h - σ * w.im) + s * ((V + w.re) / 2) ≤ V + 3 * R₁ := by
        have : s * ((V + w.re) / 2) ≤ 1 * ((V + R₁) / 2) := by
          have : (V + w.re) / 2 ≤ (V + R₁) / 2 := by linarith
          have : s * ((V + w.re) / 2) ≤ s * ((V + R₁) / 2) :=
            mul_le_mul_of_nonneg_left this hs0
          have : s * ((V + R₁) / 2) ≤ 1 * ((V + R₁) / 2) :=
            mul_le_mul_of_nonneg_right hs1 (by linarith)
          linarith
        linarith
      exact leg_len_le3 rfl this hV_pos hR1_pos
  · dsimp
    have hpt_re := pathPos_three_re w V σ h s
    have hpt_im := pathPos_three_im w V σ h s
    have hlen_le : charPathLength P 3 s ≤ w.re / 2 + (h - σ * w.im) + (V + w.re) / 2 + s * (V / 2 + h) := by
      rw [charPathLength_three, hdiff0, hdiff1, hdiff2]
      have : s * ‖P 4 - P 3‖ ≤ s * (V / 2 + h) := mul_le_mul_of_nonneg_left hdiff3_le hs0
      linarith
    have hgain : S.sign * (charPathPoint P 3 s - w).re ≤ -(charPathLength P 3 s / 4) := by
      rw [hsign, one_mul, Complex.sub_re, hpt_re]
      have : -(1 + s) * (V / 2) - w.re = -(w.re + (1 + s) * (V / 2)) := by ring
      rw [this]
      have hle := leg3_pos_gain (by linarith : 0 ≤ w.re) hw_re_le_R1 hR1_pos hVR hs0 hs1 hh_le_R1 hh_diff_le hlen_le
      linarith
    have hlow : ‖w‖ / 3 ≤ ‖charPathPoint P 3 s‖ := by
      have h1 : ‖w‖ ≤ -(charPathPoint P 3 s).re := by
        rw [hpt_re]
        have : - (-(1 + s) * (V / 2)) = (1 + s) * (V / 2) := by ring
        rw [this]
        have := leg3_re_ge_R1 hVR hs0 hR1_pos
        linarith [hwR]
      have h2 : -(charPathPoint P 3 s).re ≤ |(charPathPoint P 3 s).re| := by
        have := neg_le_abs (charPathPoint P 3 s).re
        exact this
      have h3 : |(charPathPoint P 3 s).re| ≤ ‖charPathPoint P 3 s‖ := Complex.abs_re_le_norm _
      linarith
    refine ⟨?_, hlow, ?_, hgain, ?_⟩
    · intro hks
      have hs_lt : s < 1 := by
        rcases hks with hk | hs_lt
        · exfalso; revert hk; decide
        · exact hs_lt
      dsimp [additivePolygon]
      rw [hV_neg_eq, hV_eq]
      obtain ⟨h_re_lt_V, h_re_lt_pos_V, h_abs_re⟩ := leg3_pos_re_bounds hs0 hs_lt hV_pos
      refine ⟨by rw [hpt_re]; exact h_re_lt_V,
              by rw [hpt_re]; exact h_re_lt_pos_V, ?_, ?_⟩
      · have h_im_norm : |(charPathPoint P 3 s).im| = (1 - s) * h := by
          rw [hpt_im]
          exact leg3_pos_im_norm upper hs1 hh_nonneg
        rw [h_im_norm, hpt_re, h_abs_re]
        have h_slope := leg3_slope hM (by linarith : 8 * R₁ < V) hs_lt (by linarith : 0 ≤ R₁)
        calc (1 - s) * h ≤ (1 - s) * R₁ := mul_le_mul_of_nonneg_left hh_le_R1 (by linarith)
        _ < L.geometry.slope * (V - (1 + s) * (V / 2)) := h_slope
      · rw [hpt_im, hpt_re, h_abs_re]
        have heq : (if upper then (1 - s) * (σ * h) else -((1 - s) * (σ * h))) = (1 - s) * h :=
          leg3_pos_upper_im upper
        rw [heq]
        exact leg3_pos_obstacle htilt_pos hobs_lt hq0_pos hR₁ hR1_pos hVR hs0 hs1 hh_nonneg
    · exact charPath_lower_from_gain_and_norm hgain (Or.inr hsign) hlow
    · have : charPathLength P 3 s ≤ V + 3 * R₁ := by
        have : w.re / 2 + (h - σ * w.im) + (V + w.re) / 2 ≤ V / 2 + 2 * R₁ := by
          linarith [hh_diff_le, hw_re_le_R1]
        have : s * (V / 2 + h) ≤ 1 * (V / 2 + R₁) := by
          have : V / 2 + h ≤ V / 2 + R₁ := by linarith
          have : s * (V / 2 + h) ≤ s * (V / 2 + R₁) := mul_le_mul_of_nonneg_left this hs0
          have : s * (V / 2 + R₁) ≤ 1 * (V / 2 + R₁) := mul_le_mul_of_nonneg_right hs1 (by linarith)
          linarith
        linarith [hlen_le]
      exact leg_len_le3 rfl this hV_pos hR1_pos

/-- For an endpoint `w` of the right half of the polygon, of modulus at most the outer modulus, whose half is in the inner room
and which satisfies the angle condition of the inner clocks, there is a path of four segments from `w` to the zero-data vertex of the
fiber change that stays in the polygon (except at its final point), stays at modulus at least `max (‖w‖/3, ℓ/24)` (`ℓ` the arc length
from `w`), and moves in the damped direction: `sign · Re (ζ - w) ≤ -ℓ/4`; its total length is at most `20 R₁`.
Proof sketch: `σ := if upper then 1 else -1`, `V := factor R₁`, `w = x + i y`, `x > 0`. Sign `-1` (vertex `V`): `P₁ := V/2 + i y`,
`P₂ = P₃ := P₁`, `P₄ := V` (horizontal to the right, then straight to the vertex; on the first leg `re` grows from `x ≤ R₁ < V/2`;
polygon: `|y| ≤ R₁ < slope (V - re)` and the obstacle condition only weakens as `re` grows; second leg inside the wedge at the vertex
since `|y| < slope · V/2`; `sign·Re` decreases by the length on the first leg and by `≥ 0.97 ×` the length on the second).
Sign `+1` (vertex `-V`): `P₁ := x/2 + i y`; `P₂ := x/2 + i σ h`, `h := max (σ y) (‖w‖/2)`; `P₃ := -V/2 + i σ h`; `P₄ := -V`. Leg 1 stays above
the obstacle line (`σ y > -(tilt/64) x` and `obstacle q₀ < tilt ‖w‖/4` with `q₀ < ‖w‖`, `‖w/2‖ < 2 q₀`… use the inner room of `w/2`:
`q₀/2 < ‖w‖/2 < 2 q₀`); leg 2 is vertical upwards (absent if `σ y ≥ ‖w‖/2`, then `x` may be small; otherwise `x ≥ (√3/2)‖w‖` and the
leg has length `≤ ‖w‖/2 + tilt x/64`); legs 3–4 at height `h ≥ ‖w‖/2 > obstacle q₀`. Gains: leg 1 `-x/2`, leg 2 none but its length is
`≤ 0.6 ‖w‖ ≤ x/0.7·…` so `sign Re (ζ - w) ≤ -ℓ/4` holds throughout (worst case `x ≈ ‖w‖`: `ℓ ≈ ‖w‖`, gain `‖w‖/2`). Lower bounds:
leg 1 `|ζ| ≥ max (x/2, |y|) ≥ ‖w‖/3`; leg 2 `|ζ| ≥ x/2 ≥ ‖w‖/3` (when present) or `≥ h`; legs 3–4 `≥ h ≥ ‖w‖/2` and `≥ |re|`;
`ℓ/24 ≤ |ζ|` from `|ζ| ≥ |ζ - w| - ‖w‖ ≥ ℓ/4 - ‖w‖` and `|ζ| ≥ ‖w‖/3`. Lengths `≤ 3 R₁ + 2 V/2·… ≤ 20 R₁` (`factor` is not bounded above:
replace `V/2` by `R₁ · 9/2`… if needed, cap the horizontal legs at `re = ±4 R₁` and end with a real leg to the vertex — then drop the length
bound or state it as `≤ 3 (factor + 2) R₁`). Source: `06-additive.tex:193–228,696–726`. -/
theorem exists_charPath {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (upper : Bool) {q₀ R₁ : ℝ}
    (hq₀ : L.geometry.threshold < q₀) (hR₁ : 4 * q₀ < R₁) {w : ℂ}
    (hw : w ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₁ upper)
    (hre : 0 < w.re) (hwR : ‖w‖ ≤ R₁) (hz : w / 2 ∈ L.geometry.innerRoom upper q₀ R₁)
    (hang : -(L.geometry.tilt / 64 * w.re) < (if upper then w.im else -w.im)) :
    ∃ P : Fin 5 → ℂ, P 0 = w ∧ P 4 = fiberVertex L R₁ ∧
      ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
        ((k : ℕ) < 3 ∨ s < 1 →
          charPathPoint P k s ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
            L.geometry.tilt q₀ R₁ upper) ∧
        ‖w‖ / 3 ≤ ‖charPathPoint P k s‖ ∧ charPathLength P k s / 24 ≤ ‖charPathPoint P k s‖ ∧
        S.sign * (charPathPoint P k s - w).re ≤ -(charPathLength P k s / 4) ∧
        charPathLength P k s ≤ 3 * (L.geometry.factor + 2) * R₁ := by
  rcases S.sign_choice with hsign | hsign
  · exact exists_charPath_sign_neg L upper hq₀ hR₁ hw hre hwR hz hang hsign
  · exact exists_charPath_sign_pos L upper hq₀ hR₁ hw hre hwR hz hang hsign

end Hilbert16.AdditiveA
