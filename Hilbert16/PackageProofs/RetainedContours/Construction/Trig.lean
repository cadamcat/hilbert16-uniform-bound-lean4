import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
/-!
# Elementary angular inequalities

Cosine comparisons near the vertical direction, the arcsine near zero, and
the real part of `exp L / L^K` for a logarithm `L` with large real part and
phase in `[-π/2, π/2]`.
-/

noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Real

theorem cos_le_cos_add (a b : ℝ) : cos b ≤ cos a + |a - b| := by
  have := abs_cos_sub_cos_le b a
  rw [abs_sub_comm b a] at this
  linarith [(abs_le.1 this).2]

theorem arcsin_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ arcsin x ∧ arcsin x ≤ π / 2 * x := by
  have h0 : 0 ≤ arcsin x := arcsin_nonneg.2 hx0
  have h1 : arcsin x ≤ π / 2 := arcsin_le_pi_div_two x
  have hs : sin (arcsin x) = x := sin_arcsin (by linarith) hx1
  constructor
  · have := sin_le h0
    rwa [hs] at this
  · have := mul_le_sin h0 h1
    rw [hs] at this
    have hpi : 0 < π := pi_pos
    have : arcsin x ≤ x / (2 / π) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc arcsin x ≤ x / (2 / π) := this
      _ = π / 2 * x := by field_simp

/-- Two-sided comparison of the cosine with the distance to `π/2`. -/
theorem cos_bounds_near_vertical {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) :
    2 / π * (π / 2 - θ) ≤ cos θ ∧ cos θ ≤ π / 2 - θ := by
  have hc : cos θ = sin (π / 2 - θ) := (sin_pi_div_two_sub θ).symm
  rw [hc]
  exact ⟨mul_le_sin (by linarith) (by linarith), sin_le (by linarith)⟩

/-- Below the level `arccos c`, the cosine stays at least `c`. -/
theorem le_cos_of_le_arccos {c θ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hθ0 : -(π / 2) ≤ θ) (hθ : θ ≤ arccos c) : min c (cos θ) ≤ cos θ ∧
      (0 ≤ θ → c ≤ cos θ) := by
  refine ⟨min_le_right _ _, fun h => ?_⟩
  have hπ : arccos c ≤ π := arccos_le_pi c
  have := cos_le_cos_of_nonneg_of_le_pi h hπ hθ
  rwa [cos_arccos (by linarith) hc1] at this

theorem cos_arccos_of {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : cos (arccos c) = c :=
  cos_arccos (by linarith) hc1

theorem arccos_mem {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    0 < arccos c ∧ arccos c < π / 2 :=
  ⟨arccos_pos.2 hc1, arccos_lt_pi_div_two.2 hc0⟩

/-- Distance of `arccos c` below `π/2`. -/
theorem pi_div_two_sub_arccos {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c ≤ π / 2 - arccos c ∧ π / 2 - arccos c ≤ π / 2 * c := by
  rw [arccos_eq_pi_div_two_sub_arcsin, sub_sub_cancel]
  exact arcsin_bounds hc0 hc1

/-- Lower levels are reached first. -/
theorem arccos_sub_arccos {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    b - a ≤ arccos a - arccos b := by
  rw [arccos_eq_pi_div_two_sub_arcsin, arccos_eq_pi_div_two_sub_arcsin]
  -- arcsin b - arcsin a ≥ b - a since sin is 1-Lipschitz
  have hA : arcsin a ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨neg_pi_div_two_le_arcsin a, arcsin_le_pi_div_two a⟩
  have hB : arcsin b ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨neg_pi_div_two_le_arcsin b, arcsin_le_pi_div_two b⟩
  have hsa : sin (arcsin a) = a := sin_arcsin (by linarith) (by linarith)
  have hsb : sin (arcsin b) = b := sin_arcsin (by linarith) hb
  have hl := abs_sin_sub_sin_le (arcsin b) (arcsin a)
  rw [hsa, hsb] at hl
  have hmono : arcsin a ≤ arcsin b := arcsin_le_arcsin hab
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hl
  linarith

/-- The sine near the vertical direction. -/
theorem sin_ge_of_cos_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) {c : ℝ} (hc : |cos θ| ≤ c)
    (hc1 : c ≤ 1) : 1 - c ^ 2 ≤ sin θ := by
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 h1
  have hsq := sin_sq_add_cos_sq θ
  have hcc : cos θ ^ 2 ≤ c ^ 2 := by
    have := sq_abs (cos θ); rw [← this]
    exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  nlinarith

/-! ### The polynomial margin `exp L / L^K` -/

open Complex in
theorem norm_exp_div_cpowK (L : ℂ) (K : ℝ) (hL : L ≠ 0) :
    ‖exp L / exp ((K : ℂ) * log L)‖ = Real.exp L.re * ‖L‖ ^ (-K) := by
  rw [norm_div, Complex.norm_exp, Complex.norm_exp]
  have hre : ((K : ℂ) * log L).re = K * Real.log ‖L‖ := by
    simp [Complex.log_re]
  rw [hre, Real.rpow_def_of_pos (norm_pos_iff.2 hL), div_eq_mul_inv, ← Real.exp_neg]
  congr 1; ring_nf

open Complex in
theorem re_exp_div_cpowK (L : ℂ) (K : ℝ) (hL : L ≠ 0) :
    (exp L / exp ((K : ℂ) * log L)).re =
      Real.exp L.re * ‖L‖ ^ (-K) * Real.cos (L.im - K * arg L) := by
  rw [← Complex.exp_sub, Complex.exp_re]
  have hre : (L - (K : ℂ) * log L).re = L.re - K * Real.log ‖L‖ := by
    simp [Complex.log_re]
  have him : (L - (K : ℂ) * log L).im = L.im - K * arg L := by
    simp [Complex.log_im]
  rw [hre, him, Real.rpow_def_of_pos (norm_pos_iff.2 hL), ← Real.exp_add]
  congr 2; ring

/-- The argument of a point of the right half plane with small imaginary part. -/
theorem arg_bounds {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) :
    t / ‖(ρ : ℂ) + t * Complex.I‖ ≤ Complex.arg ((ρ : ℂ) + t * Complex.I) ∧
      Complex.arg ((ρ : ℂ) + t * Complex.I) ≤ π / 2 * (t / ‖(ρ : ℂ) + t * Complex.I‖) := by
  set L : ℂ := (ρ : ℂ) + t * Complex.I with hL
  have hLre : L.re = ρ := by simp [hL]
  have hLim : L.im = t := by simp [hL]
  have hnorm : 0 < ‖L‖ := by
    rw [norm_pos_iff]; intro h; rw [h] at hLre; simp at hLre; linarith
  have harg : Complex.arg L = Real.arcsin (L.im / ‖L‖) :=
    Complex.arg_of_re_nonneg (by rw [hLre]; exact hρ.le)
  have hle : t ≤ ‖L‖ := by
    have := Complex.abs_im_le_norm L
    rw [hLim, abs_of_nonneg ht] at this; exact this
  rw [harg, hLim]
  exact arcsin_bounds (div_nonneg ht hnorm.le) ((div_le_one hnorm).2 hle)

theorem norm_le_of_small_im {ρ t : ℝ} (hρ : 0 < ρ) :
    ρ ≤ ‖(ρ : ℂ) + t * Complex.I‖ ∧ ‖(ρ : ℂ) + t * Complex.I‖ ≤ ρ + |t| := by
  constructor
  · have := Complex.abs_re_le_norm ((ρ : ℂ) + t * Complex.I)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at this
    rwa [abs_of_pos hρ] at this
  · calc ‖(ρ : ℂ) + t * Complex.I‖ ≤ ‖(ρ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = ρ + |t| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ]

/-- The cosine factor of the polynomial margin, for nonnegative phase. -/
theorem margin_cos_lower {ρ t K : ℝ} (hρ : 10 ≤ ρ) (ht0 : 0 ≤ t) (ht : t ≤ π / 2)
    (hK0 : 0 ≤ K) (hK : K ≤ 4) (hK2 : 2 ≤ K) :
    1 / (2 * ρ) ≤ Real.cos (t - K * Complex.arg ((ρ : ℂ) + t * Complex.I)) := by
  have hρ0 : 0 < ρ := by linarith
  set φ := Complex.arg ((ρ : ℂ) + t * Complex.I) with hφ
  obtain ⟨hφ1, hφ2⟩ := arg_bounds hρ0 ht0
  obtain ⟨hn1, hn2⟩ := norm_le_of_small_im (t := t) hρ0
  set n := ‖(ρ : ℂ) + t * Complex.I‖ with hn
  have hn0 : 0 < n := by linarith
  have hpi : π < 3.15 := pi_lt_d2
  have hpi' : 3 < π := pi_gt_three
  have htn : t / n ≤ t / ρ := div_le_div_of_nonneg_left ht0 hρ0 hn1
  -- K φ ≤ 2 π t / ρ ≤ 0.63 t
  have hKφ : K * φ ≤ 2 * π * (t / ρ) := by
    have h1 : φ ≤ π / 2 * (t / ρ) := le_trans hφ2 (by
      apply mul_le_mul_of_nonneg_left htn (by positivity))
    have hφ0 : 0 ≤ φ := le_trans (div_nonneg ht0 hn0.le) hφ1
    calc K * φ ≤ 4 * (π / 2 * (t / ρ)) := mul_le_mul hK h1 hφ0 (by norm_num)
      _ = 2 * π * (t / ρ) := by ring
  have hφ0 : 0 ≤ φ := le_trans (div_nonneg ht0 hn0.le) hφ1
  have htρ : t / ρ ≤ t / 10 := div_le_div_of_nonneg_left ht0 (by norm_num) hρ
  have hKφ' : K * φ ≤ 0.63 * t := by
    have : 2 * π * (t / ρ) ≤ 2 * 3.15 * (t / 10) := by
      apply mul_le_mul (by linarith) htρ (div_nonneg ht0 hρ0.le) (by norm_num)
    linarith
  have hKφ0 : 0 ≤ K * φ := mul_nonneg hK0 hφ0
  have harg0 : 0 ≤ t - K * φ := by linarith
  have harg1 : t - K * φ ≤ π / 2 := by linarith
  by_cases ht1 : t ≤ 1
  · -- the cosine is bounded below by `cos 1`
    have hc : Real.cos 1 ≤ Real.cos (t - K * φ) :=
      cos_le_cos_of_nonneg_of_le_pi harg0 (by linarith) (by linarith)
    have hc1 : (2 : ℝ) / 5 ≤ Real.cos 1 := by
      have := Real.cos_bound (x := 1) (by norm_num)
      norm_num at this
      have h2 := (abs_le.1 this).1
      linarith
    have : 1 / (2 * ρ) ≤ 2 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  · -- the margin `K φ` is of size `1/ρ`
    push Not at ht1
    have hb := (cos_bounds_near_vertical harg0 harg1).1
    have hφl : 1 / (ρ + π / 2) ≤ φ := by
      have h1 : 1 / n ≤ t / n := div_le_div_of_nonneg_right ht1.le hn0.le
      have h2 : 1 / (ρ + π / 2) ≤ 1 / n := by
        apply one_div_le_one_div_of_le hn0
        calc n ≤ ρ + |t| := hn2
          _ = ρ + t := by rw [abs_of_nonneg ht0]
          _ ≤ ρ + π / 2 := by linarith
      linarith
    have hKφl : 2 / (ρ + π / 2) ≤ K * φ := by
      calc 2 / (ρ + π / 2) = 2 * (1 / (ρ + π / 2)) := by ring
        _ ≤ K * φ := mul_le_mul hK2 hφl (by positivity) hK0
    have : 1 / (2 * ρ) ≤ 2 / π * (2 / (ρ + π / 2)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3 : 2 / π * (2 / (ρ + π / 2)) ≤ 2 / π * (π / 2 - (t - K * φ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    linarith

/-- The polynomial margin is positive of the size `exp ρ / ρ^(K+1)`. -/
theorem margin_re_lower_of_nonneg {ρ t K : ℝ} (hρ : 10 ≤ ρ) (ht0 : 0 ≤ t) (ht : t ≤ π / 2)
    (hK2 : 2 ≤ K) (hK : K ≤ 4) :
    Real.exp ρ / (4 * ρ ^ (K + 1)) ≤
      (Complex.exp ((ρ : ℂ) + t * Complex.I) /
        Complex.exp ((K : ℂ) * Complex.log ((ρ : ℂ) + t * Complex.I))).re := by
  have hρ0 : 0 < ρ := by linarith
  set L : ℂ := (ρ : ℂ) + t * Complex.I with hL
  have hLre : L.re = ρ := by simp [hL]
  have hLim : L.im = t := by simp [hL]
  obtain ⟨hn1, hn2⟩ := norm_le_of_small_im (t := t) hρ0
  have hL0 : L ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [hLre] at this; simp at this; linarith
  rw [re_exp_div_cpowK L K hL0, hLre, hLim]
  have hc := margin_cos_lower hρ ht0 ht (by linarith) hK hK2
  set n := ‖L‖ with hn
  have hn0 : 0 < n := by linarith
  have hpi : π < 3.15 := pi_lt_d2
  have hnle : n ≤ ρ * (1.16 : ℝ) := by
    have : |t| ≤ π / 2 := by rw [abs_of_nonneg ht0]; exact ht
    nlinarith [hn2]
  -- `n ^ (-K) ≥ (1.16 ρ) ^ (-K) ≥ ρ ^ (-K) / 2`
  have hpow : ρ ^ (-K) / 2 ≤ n ^ (-K) := by
    have h1 : (ρ * 1.16) ^ (-K) ≤ n ^ (-K) :=
      Real.rpow_le_rpow_of_nonpos hn0 hnle (by linarith)
    have h2 : (ρ * 1.16) ^ (-K) = ρ ^ (-K) * (1.16 : ℝ) ^ (-K) :=
      Real.mul_rpow hρ0.le (by norm_num)
    have h3 : (1.16 : ℝ) ^ (-(4 : ℝ)) ≤ (1.16 : ℝ) ^ (-K) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h4 : (1 : ℝ) / 2 ≤ (1.16 : ℝ) ^ (-(4 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num)]
      have : (1.16 : ℝ) ^ (4 : ℝ) = 1.16 ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast]; norm_num
      rw [this]; norm_num
    have hρK : 0 < ρ ^ (-K) := Real.rpow_pos_of_pos hρ0 _
    nlinarith
  have hsplit : ρ ^ (K + 1) = ρ ^ K * ρ := by
    rw [Real.rpow_add hρ0, Real.rpow_one]
  have hneg : ρ ^ (-K) = (ρ ^ K)⁻¹ := Real.rpow_neg hρ0.le K
  have hρK : 0 < ρ ^ K := Real.rpow_pos_of_pos hρ0 K
  have he : 0 < Real.exp ρ := Real.exp_pos ρ
  rw [hsplit]
  have key : Real.exp ρ / (4 * (ρ ^ K * ρ)) = Real.exp ρ * (ρ ^ (-K) / 2) * (1 / (2 * ρ)) := by
    rw [hneg]; field_simp; ring
  rw [key]
  apply mul_le_mul (mul_le_mul_of_nonneg_left hpow he.le) hc (by positivity)
  exact mul_nonneg he.le (Real.rpow_nonneg hn0.le _)

/-- The margin only sees the size of the phase. -/
theorem margin_re_neg {ρ t K : ℝ} (hρ : 0 < ρ) :
    (Complex.exp ((ρ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) /
        Complex.exp ((K : ℂ) * Complex.log ((ρ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I))).re =
      (Complex.exp ((ρ : ℂ) + t * Complex.I) /
        Complex.exp ((K : ℂ) * Complex.log ((ρ : ℂ) + t * Complex.I))).re := by
  have hconj : (ρ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I =
      (starRingEnd ℂ) ((ρ : ℂ) + (t : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp
  have hne : ∀ x : ℝ, (ρ : ℂ) + (x : ℂ) * Complex.I ≠ 0 := by
    intro x h; have := congrArg Complex.re h; simp at this; linarith
  have harg : Complex.arg ((ρ : ℂ) + (t : ℂ) * Complex.I) ≠ Real.pi := by
    intro h
    have := Complex.arg_eq_pi_iff.1 h
    simp at this; linarith [this.1]
  rw [re_exp_div_cpowK _ K (hne (-t)), re_exp_div_cpowK _ K (hne t), hconj,
    Complex.arg_conj, if_neg harg, Complex.norm_conj]
  simp only [Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, zero_add,
    mul_one, zero_mul, add_zero, Complex.add_re, Complex.mul_re, sub_zero]
  rw [show -t - K * -Complex.arg ((ρ : ℂ) + (t : ℂ) * Complex.I) =
    -(t - K * Complex.arg ((ρ : ℂ) + (t : ℂ) * Complex.I)) by ring, Real.cos_neg]

/-- The polynomial margin for a logarithm with phase in `[-π/2, π/2]`. -/
theorem margin_re_lower {L : ℂ} {K : ℝ} (hρ : 10 ≤ L.re) (ht : |L.im| ≤ π / 2)
    (hK2 : 2 ≤ K) (hK : K ≤ 4) :
    Real.exp L.re / (4 * L.re ^ (K + 1)) ≤
      (Complex.exp L / Complex.exp ((K : ℂ) * Complex.log L)).re := by
  have hL : L = (L.re : ℂ) + (L.im : ℂ) * Complex.I := (Complex.re_add_im L).symm
  rcases le_or_gt 0 L.im with h0 | h0
  · rw [hL]; simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero] at *
    rw [abs_of_nonneg h0] at ht
    exact margin_re_lower_of_nonneg hρ h0 ht hK2 hK
  · have hL' : L = (L.re : ℂ) + ((-(-L.im) : ℝ) : ℂ) * Complex.I := by
      rw [neg_neg]; exact hL
    rw [abs_of_neg h0] at ht
    have key := margin_re_lower_of_nonneg (K := K) hρ (t := -L.im) (by linarith) ht hK2 hK
    rw [← margin_re_neg (by linarith), ← hL'] at key
    exact key

end Hilbert16.PackageProofs.RetainedContours
