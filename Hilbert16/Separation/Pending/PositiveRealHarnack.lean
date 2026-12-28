import Mathlib.Analysis.Complex.Schwarz
/-!
Harnack comparison for a holomorphic function with nonnegative real part on a
disk: within a quarter of the radius its real part is at most twice the value
at the centre. In particular the real part of an inward bias in its sector
changes by at most a factor two along a short segment deep inside the strip.
Source: 03-separation.tex:413–433.
-/

open Metric

namespace Hilbert16.Separation

open Complex
open scoped ComplexConjugate

/-- On the closed right half-plane, `|ζ - a| ≤ |ζ + conj a|`. -/
private lemma norm_sub_le_norm_add_conj {ζ a : ℂ} (hζ : 0 ≤ ζ.re) (ha : 0 ≤ a.re) :
    ‖ζ - a‖ ≤ ‖ζ + conj a‖ := by
  have hsq : ‖ζ - a‖ ^ 2 ≤ ‖ζ + conj a‖ ^ 2 := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, add_re, add_im, conj_re, conj_im]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma add_conj_ne_zero_of_re_nonneg_of_re_pos {ζ a : ℂ}
    (hζ : 0 ≤ ζ.re) (ha : 0 < a.re) : ζ + conj a ≠ 0 := by
  intro h
  have : (ζ + conj a).re = 0 := by simp [h]
  rw [add_re, conj_re] at this
  linarith

/-- `(1 + t) / (1 - t) ≤ 5 / 3` whenever `t ≤ 1 / 4`. -/
private lemma one_add_div_one_sub_le_five_thirds {t : ℝ} (ht : t ≤ 1 / 4) :
    (1 + t) / (1 - t) ≤ 5 / 3 := by
  have hden : (0 : ℝ) < 1 - t := by linarith
  have hnum : 1 + t ≤ 5 / 4 := by linarith
  have hden' : 3 / 4 ≤ 1 - t := by linarith
  calc
    (1 + t) / (1 - t) ≤ (5 / 4) / (1 - t) := div_le_div_of_nonneg_right hnum hden.le
    _ ≤ (5 / 4) / (3 / 4) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden'
    _ = 5 / 3 := by norm_num

/-- Real part after inverting the Cayley map at a point of modulus at most `1 / 4`. -/
private lemma re_le_five_thirds_of_cayley {a ζ u : ℂ} (ha : 0 < a.re) (hζ : 0 ≤ ζ.re)
    (hu : u = (ζ - a) / (ζ + conj a)) (hun : ‖u‖ ≤ 1 / 4) : ζ.re ≤ (5 / 3) * a.re := by
  have hden : ζ + conj a ≠ 0 := add_conj_ne_zero_of_re_nonneg_of_re_pos hζ ha
  have hlt : ‖u‖ < 1 := hun.trans_lt (by norm_num)
  have h1u : (1 : ℂ) - u ≠ 0 := by
    intro h
    have : ‖u‖ = 1 := by simpa [sub_eq_zero.mp h] using (norm_one : ‖(1 : ℂ)‖ = 1)
    exact hlt.ne this
  have hmul : ζ * (1 - u) = a + conj a * u := by
    rw [hu]
    set d := ζ + conj a
    have hd : d ≠ 0 := hden
    apply mul_right_cancel₀ hd
    have hL : (ζ * (1 - (ζ - a) / d)) * d = ζ * (a + conj a) := by
      calc
        (ζ * (1 - (ζ - a) / d)) * d
            = (ζ * ((d - (ζ - a)) / d)) * d := by
              congr 1
              rw [← div_self hd, div_sub_div_same]
        _ = ζ * (d - (ζ - a)) := by
              rw [mul_div_assoc', div_mul_cancel₀ _ hd]
        _ = ζ * (a + conj a) := by
              congr 1
              simp only [d]
              ring
    have hR : (a + conj a * ((ζ - a) / d)) * d = ζ * (a + conj a) := by
      field_simp [hd]
      ring
    exact hL.trans hR.symm
  have hre : ζ.re * ‖1 - u‖ ^ 2 = ((a + conj a * u) * conj (1 - u)).re := by
    have hcomp : ζ * (‖1 - u‖ ^ 2 : ℝ) = (a + conj a * u) * conj (1 - u) := by
      calc
        ζ * (‖1 - u‖ ^ 2 : ℝ) = ζ * (normSq (1 - u) : ℝ) := by rw [Complex.sq_norm]
        _ = ζ * ((1 - u) * conj (1 - u)) := by rw [← mul_conj (1 - u)]
        _ = ζ * (1 - u) * conj (1 - u) := by rw [mul_assoc]
        _ = (a + conj a * u) * conj (1 - u) := by rw [hmul]
    simpa only [re_mul_ofReal] using congr_arg Complex.re hcomp
  have hprod : ((a + conj a * u) * conj (1 - u)).re = a.re * (1 - ‖u‖ ^ 2) := by
    rw [Complex.sq_norm, normSq_apply]
    simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, conj_re, conj_im, one_re, one_im]
    ring
  have hdenpos : 0 < ‖(1 : ℂ) - u‖ := norm_pos_iff.mpr h1u
  set t : ℝ := ‖u‖
  have ht : t ≤ 1 / 4 := hun
  have htri : 1 - t ≤ ‖(1 : ℂ) - u‖ := by simpa [t] using norm_sub_norm_le (1 : ℂ) u
  have hsq : (1 - t) ^ 2 ≤ ‖(1 : ℂ) - u‖ ^ 2 :=
    (sq_le_sq₀ (by linarith [hlt]) (norm_nonneg _)).mpr htri
  have hformula : ζ.re = a.re * (1 - t ^ 2) / ‖(1 : ℂ) - u‖ ^ 2 := by
    rw [eq_div_iff_mul_eq (pow_ne_zero 2 hdenpos.ne')]
    simpa [t] using hre.trans hprod
  have hnum_nonneg : 0 ≤ a.re * (1 - t ^ 2) := by
    have ht0 : 0 ≤ t := norm_nonneg u
    have htsq : t ^ 2 ≤ (1 / 4) ^ 2 := (sq_le_sq₀ ht0 (by norm_num)).mpr ht
    nlinarith [ha]
  calc
    ζ.re = a.re * (1 - t ^ 2) / ‖(1 : ℂ) - u‖ ^ 2 := hformula
    _ ≤ a.re * (1 - t ^ 2) / (1 - t) ^ 2 := by
      refine div_le_div_of_nonneg_left hnum_nonneg ?_ hsq
      exact pow_pos (by linarith [hlt]) 2
    _ = a.re * ((1 + t) / (1 - t)) := by
      have hne : 1 - t ≠ 0 := (by linarith [hlt] : (0 : ℝ) < 1 - t).ne'
      field_simp [hne]
      ring
    _ ≤ a.re * (5 / 3) :=
      mul_le_mul_of_nonneg_left (one_add_div_one_sub_le_five_thirds ht) ha.le
    _ = (5 / 3) * a.re := by ring

/-- Quarter-disk bound with constant `5 / 3`, when the real part is positive at the centre. -/
private lemma re_le_five_thirds_mul_re_of_re_pos {f : ℂ → ℂ} {z w : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball z R)) (hpos : ∀ x ∈ ball z R, 0 ≤ (f x).re)
    (hw : ‖w - z‖ ≤ R / 4) (hz : 0 < (f z).re) : (f w).re ≤ (5 / 3) * (f z).re := by
  have hwball : w ∈ ball z R := by
    rw [mem_ball_iff_norm]
    exact hw.trans_lt (div_lt_self hR (by norm_num))
  set a : ℂ := f z
  have ha : 0 < a.re := hz
  let g : ℂ → ℂ := fun x => (f x - a) / (f x + conj a)
  have hden : ∀ x ∈ ball z R, f x + conj a ≠ 0 := fun x hx =>
    add_conj_ne_zero_of_re_nonneg_of_re_pos (hpos x hx) ha
  have hg : DifferentiableOn ℂ g (ball z R) := fun x hx =>
    ((hf x hx).sub_const a).div ((hf x hx).add_const (conj a)) (hden x hx)
  have hgz : g z = 0 := by simp [g, a, sub_self, zero_div]
  have hmaps : Set.MapsTo g (ball z R) (closedBall (g z) 1) := by
    intro x hx
    rw [mem_closedBall_iff_norm, hgz, sub_zero]
    change ‖(f x - a) / (f x + conj a)‖ ≤ 1
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr (hden x hx))).mpr
      (norm_sub_le_norm_add_conj (hpos x hx) ha.le)
  have hsch : ‖g w‖ ≤ ‖w - z‖ / R := by
    have hdist := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := (1 : ℝ)) hg hmaps hwball
    have hnorm : ‖g w - g z‖ ≤ (1 / R) * ‖w - z‖ := by simpa only [dist_eq_norm] using hdist
    rw [hgz, sub_zero] at hnorm
    calc
      ‖g w‖ ≤ (1 / R) * ‖w - z‖ := hnorm
      _ = ‖w - z‖ / R := by field_simp
  have hun : ‖g w‖ ≤ 1 / 4 := by
    calc
      ‖g w‖ ≤ ‖w - z‖ / R := hsch
      _ ≤ (R / 4) / R := div_le_div_of_nonneg_right hw hR.le
      _ = 1 / 4 := by field_simp [hR.ne']
  simpa [a] using re_le_five_thirds_of_cayley ha (hpos w hwball) (by simp [g]) hun

/-- Harnack comparison of real parts at a quarter of the radius. -/
theorem re_le_two_mul_re_of_re_nonneg {f : ℂ → ℂ} {z w : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball z R))
    (hpos : ∀ x ∈ ball z R, 0 ≤ (f x).re) (hw : ‖w - z‖ ≤ R / 4) :
    (f w).re ≤ 2 * (f z).re := by
  have hshift : ∀ ε : ℝ, 0 < ε → (f z).re = 0 → (f w).re ≤ ε := by
    intro ε hε hzero
    have hpos' : ∀ x ∈ ball z R, 0 ≤ (f x + (ε : ℂ)).re := fun x hx => by
      simp only [add_re, ofReal_re]
      linarith [hpos x hx, hε]
    have hcenter : 0 < (f z + (ε : ℂ)).re := by simpa [add_re, ofReal_re, hzero] using hε
    have hfive := re_le_five_thirds_mul_re_of_re_pos hR (hf.add_const (ε : ℂ)) hpos' hw hcenter
    have : (f w).re + ε ≤ (5 / 3) * ε := by simpa [add_re, ofReal_re, hzero] using hfive
    linarith
  by_cases hzero : (f z).re = 0
  · rw [hzero, mul_zero]
    by_contra hgt
    have hfw : 0 < (f w).re := lt_of_not_ge hgt
    linarith [hshift ((f w).re / 2) (half_pos hfw) hzero]
  · have hz : 0 < (f z).re := by
      refine lt_of_le_of_ne (hpos z (mem_ball_self hR)) ?_
      intro h
      exact hzero h.symm
    calc
      (f w).re ≤ (5 / 3) * (f z).re :=
        re_le_five_thirds_mul_re_of_re_pos hR hf hpos hw hz
      _ ≤ 2 * (f z).re := mul_le_mul_of_nonneg_right (by norm_num) hz.le

end Hilbert16.Separation
