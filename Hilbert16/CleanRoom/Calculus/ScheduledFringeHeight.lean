import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.OuterPhase
/-! # Distance from the good contour to the owning fringe

Positivity of the real scale bounds the increase in phase after
the good contour. The lower bound on angular speed converts the
remaining angular margin to a height difference.
Source: `02-flags.tex:581–630`, `03-separation.tex:115–147`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {s : Bool} {j : Fin m} {u : ℝ} {z : ℂ}

theorem fringeHeight (hit : z ∈ (G.room s j).domain)
    (accurate : G.error.value z.re ≤ 1 / 2) :
    signedHeight s z ≤ (G.room s j).good z.re + 4 * G.epsilon j / P.rate j z.re ^ 2 := by
  let R := G.room s j
  let u := z.re
  let v := signedHeight s z
  let a := R.good u
  let r := P.rate j u
  let f := signedPhase G s j j u
  have pos : 0 < r := G.rates_positive s j u hit.1
  have eps := G.epsilon_positive j
  change v ≤ a + 4 * G.epsilon j / r ^ 2
  rcases le_total v a with low|high
  · exact low.trans (le_add_of_nonneg_right (by positivity))
  have top : f v < Real.pi / 2 := (signedPhase_mem_first_quadrant_of_ge_good G hit.1
    ⟨high, hit.2.2⟩ (by linarith)).2
  obtain ⟨left, right⟩ : 0 < f a ∧ f a < Real.pi / 2 := G.good_phase s j u hit.1
  have eq : Real.cos (f a) = G.epsilon j / r := by
    have h := G.good_equation s j u hit.1
    unfold f signedPhase a R r
    cases s <;> simpa only [lateralSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul, Real.cos_neg] using h
  have margin : Real.pi / 2 - f a ≤ 2 * (G.epsilon j / r) := by
    have le := Real.mul_le_sin (by linarith : 0 ≤ Real.pi / 2 - f a) (by linarith)
    rw [Real.sin_pi_div_two_sub, eq] at le
    have half : (1 / 2 : ℝ) ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
    linarith [mul_le_mul_of_nonneg_right half (sub_nonneg.mpr right.le)]
  have room (t) (ht : t ∈ Icc a v) : atHeight s u t ∈ R.domain := by
    have lo := ((atHeight_mem_band_iff _ _ _).mp (good_height_mem_band R hit.1)).2.1
    exact (atHeight_mem_band_iff _ _ _).mpr ⟨hit.1, lo.trans_le ht.1, ht.2.trans_lt hit.2.2⟩
  have slope : r / 2 * (v - a) ≤ f v - f a := by
    apply (convex_Icc a v).mul_sub_le_image_sub_of_le_deriv
      (fun t ht => (hasDerivAt_signedPhase G (l := j) (room t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hasDerivAt_signedPhase G (l := j) (room t (interior_subset ht))).differentiableAt.differentiableWithinAt)
    · intro t ht
      have inside := room t (interior_subset ht)
      rw [(hasDerivAt_signedPhase G (l := j) inside).deriv]
      have clock := G.angular_speed s j j _ le_rfl inside
      rw [atHeight_re] at clock
      linarith [(abs_le.mp clock).1, mul_le_mul_of_nonneg_right accurate pos.le]
    · exact ⟨le_rfl, high⟩
    · exact ⟨high, le_rfl⟩
    · exact high
  rw [← sub_le_iff_le_add', le_div_iff₀ (sq_pos_of_pos pos)]
  have small : r / 2 * (v - a) ≤ 2 * (G.epsilon j / r) := by linarith
  have h := mul_le_mul_of_nonneg_right small pos.le
  rw [mul_assoc (2 : ℝ), div_mul_cancel₀ _ pos.ne'] at h
  linarith

#print axioms fringeHeight

end Hilbert16.CleanRoom.Route
