import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.GoodPhase
/-!
# Later real parts below the good contour, compared with the fringe
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Concavity of the sine on `[0, π]`: `sin (t x) ≤ t sin x` for `t ≥ 1` and `t x ≤ π`. -/
private theorem belowGood_sin_mul_le {x t : ℝ} (hx : 0 ≤ x) (ht : 1 ≤ t)
    (htx : t * x ≤ Real.pi) : Real.sin (t * x) ≤ t * Real.sin x := by
  have ht0 : 0 < t := by linarith
  have hp : t * x ∈ Icc (0 : ℝ) Real.pi := ⟨mul_nonneg ht0.le hx, htx⟩
  have hq : (0 : ℝ) ∈ Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have ha : (0 : ℝ) ≤ 1 / t := by positivity
  have hb : (0 : ℝ) ≤ 1 - 1 / t := by
    have h1 : 1 / t ≤ 1 := by
      rw [div_le_one ht0]
      exact ht
    linarith
  have key := strictConcaveOn_sin_Icc.concaveOn.2 hp hq ha hb (by ring)
  have h1 : 1 / t * (t * x) = x := by
    rw [← mul_assoc, one_div_mul_cancel ht0.ne', one_mul]
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero, h1] at key
  calc Real.sin (t * x) = t * (1 / t * Real.sin (t * x)) := by
        rw [← mul_assoc, mul_one_div_cancel ht0.ne', one_mul]
    _ ≤ t * Real.sin x := mul_le_mul_of_nonneg_left key ht0.le

/-- Sine comparison for phase gaps: if `0 ≤ δ ≤ t δF`, `δ ≤ π/2`, `0 ≤ δF ≤ π/2` and `t ≥ 1`,
then `sin δ ≤ t sin δF`. -/
private theorem belowGood_sin_gap {δ δF t : ℝ} (ht : 1 ≤ t) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ t * δF) (hδF0 : 0 ≤ δF) (hδFπ : δF ≤ Real.pi / 2) :
    Real.sin δ ≤ t * Real.sin δF := by
  have hpi := Real.pi_pos
  by_cases htx : t * δF ≤ Real.pi / 2
  · have h1 : Real.sin δ ≤ Real.sin (t * δF) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) htx hδ
    exact h1.trans (belowGood_sin_mul_le hδF0 ht (by linarith))
  · rw [not_le] at htx
    have hj : 2 / Real.pi * δF ≤ Real.sin δF := Real.mul_le_sin hδF0 hδFπ
    have ht0 : 0 ≤ t := by linarith
    have hmul : t * (2 / Real.pi * δF) ≤ t * Real.sin δF := mul_le_mul_of_nonneg_left hj ht0
    have hlow : 1 < t * (2 / Real.pi * δF) := by
      have h2 : t * (2 / Real.pi * δF) = 2 / Real.pi * (t * δF) := by ring
      rw [h2]
      have h3 : 2 / Real.pi * (Real.pi / 2) = 1 := by
        field_simp
      have h4 : 2 / Real.pi * (Real.pi / 2) < 2 / Real.pi * (t * δF) :=
        mul_lt_mul_of_pos_left htx (by positivity)
      linarith
    linarith [Real.sin_le_one δ]

/-- Cosine ratio of ordered phases: when the gap between the first two phases is at most `t`
times the gap between the last two, `cos φl cos φiF ≤ cos φi (cos φiF + t cos φlF)`. -/
private theorem belowGood_cos_ratio {φi φl φiF φlF t : ℝ} (ht : 1 ≤ t)
    (hl : 0 ≤ φl) (hli : φl ≤ φi) (hiF : φi ≤ φiF) (hF : φiF < Real.pi / 2)
    (hlF : 0 ≤ φlF) (hlFi : φlF ≤ φiF) (hδ : φi - φl ≤ t * (φiF - φlF)) :
    Real.cos φl * Real.cos φiF ≤ Real.cos φi * (Real.cos φiF + t * Real.cos φlF) := by
  have hpi := Real.pi_pos
  have ht0 : 0 ≤ t := by linarith
  have hφi0 : 0 ≤ φi := hl.trans hli
  have hφi_lt : φi < Real.pi / 2 := lt_of_le_of_lt hiF hF
  have hδ0 : 0 ≤ φi - φl := by linarith
  have hδπ : φi - φl ≤ Real.pi / 2 := by linarith
  have hδF0 : 0 ≤ φiF - φlF := by linarith
  have hδFπ : φiF - φlF ≤ Real.pi / 2 := by linarith
  have hcos_i : 0 ≤ Real.cos φi :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hφi_lt.le
  have hcos_iF : 0 ≤ Real.cos φiF :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hF.le
  have hcos_δF : 0 ≤ Real.cos (φiF - φlF) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hδFπ
  have hsin_i : 0 ≤ Real.sin φi :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφi0 (by linarith)
  have hsin_δF : 0 ≤ Real.sin (φiF - φlF) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδF0 (by linarith)
  have hsin_fi : 0 ≤ Real.sin (φiF - φi) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at hsin_fi
  have hcos_δ : Real.cos (φi - φl) ≤ 1 := Real.cos_le_one _
  have hsin_gap := belowGood_sin_gap ht hδ0 hδ hδF0 hδFπ
  have hl_eq : Real.cos φl =
      Real.cos φi * Real.cos (φi - φl) + Real.sin φi * Real.sin (φi - φl) := by
    rw [← Real.cos_sub]
    congr 1
    ring
  have hlF_eq : Real.cos φlF =
      Real.cos φiF * Real.cos (φiF - φlF) + Real.sin φiF * Real.sin (φiF - φlF) := by
    rw [← Real.cos_sub]
    congr 1
    ring
  have hfi : Real.sin φi * Real.cos φiF ≤ Real.cos φi * Real.sin φiF := by
    linarith
  have E1 : Real.cos φi * Real.cos (φi - φl) * Real.cos φiF ≤ Real.cos φi * Real.cos φiF := by
    have h := mul_le_mul_of_nonneg_left hcos_δ (mul_nonneg hcos_i hcos_iF)
    linarith
  have E2 : Real.sin φi * Real.sin (φi - φl) * Real.cos φiF ≤
      Real.sin φi * (t * Real.sin (φiF - φlF)) * Real.cos φiF :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_gap hsin_i) hcos_iF
  have E3 : Real.sin φi * Real.cos φiF * (t * Real.sin (φiF - φlF)) ≤
      Real.cos φi * Real.sin φiF * (t * Real.sin (φiF - φlF)) :=
    mul_le_mul_of_nonneg_right hfi (mul_nonneg ht0 hsin_δF)
  have E4 : 0 ≤ t * Real.cos φi * (Real.cos φiF * Real.cos (φiF - φlF)) :=
    mul_nonneg (mul_nonneg ht0 hcos_i) (mul_nonneg hcos_iF hcos_δF)
  rw [hl_eq, hlF_eq]
  linarith [E1, E2, E3, E4]

/-- The real part of a band determination is the exponential of the real part of its
logarithm, times the cosine of the imaginary part. -/
private theorem belowGood_scale_re (G : AngularGeometry P) (sign : Bool) (j r : Fin m)
    (z : ℂ) :
    ((G.determination sign j).scale r z).re =
      Real.exp ((G.determination sign j).logarithm r z).re *
        Real.cos ((G.determination sign j).logarithm r z).im := by
  simp only [BandDetermination.scale, Complex.exp_re]

/-- The cosine of the imaginary part of a band logarithm at an atHeight point equals the cosine
of the signed phase. -/
private theorem belowGood_cos_logarithm (G : AngularGeometry P) (sign : Bool) (j r : Fin m)
    (u v : ℝ) :
    Real.cos (((G.determination sign j).logarithm r (atHeight sign u v)).im) =
      Real.cos (Hilbert16.Separation.signedPhase G sign j r u v) := by
  unfold Hilbert16.Separation.signedPhase
  cases sign <;> simp [lateralSign]

/-- The real part of a band logarithm at an atHeight point lies within the angular error of the
reference logarithm. -/
private theorem belowGood_re_close (G : AngularGeometry P) {sign : Bool} {j r : Fin m}
    {u v : ℝ} (hjr : j ≤ r) (hv : atHeight sign u v ∈ (G.room sign j).domain) :
    |((G.determination sign j).logarithm r (atHeight sign u v)).re - P.referenceLog r u| ≤
      G.error.value u := by
  have h := G.angular_real sign j r (atHeight sign u v) hjr hv
  rwa [Hilbert16.Separation.atHeight_re] at h

/-- For a retained later index `l` beyond the owning index `i`, the signed phase difference at
height `v ≥ 0` lies between `v (Λᵢ - Λₗ)(1 - e)` and `v (Λᵢ - Λₗ)(1 + e)`, where `e` is the
angular error at the real part. -/
private theorem belowGood_phase_gap (G : AngularGeometry P) {sign : Bool} {j i l : Fin m}
    {u v : ℝ} (hji : j ≤ i) (hil : i < l) (hv : atHeight sign u v ∈ (G.room sign j).domain)
    (hvpos : 0 ≤ v) :
    v * (P.rate i u - P.rate l u) * (1 - G.error.value u) ≤
        Hilbert16.Separation.signedPhase G sign j i u v -
          Hilbert16.Separation.signedPhase G sign j l u v ∧
      Hilbert16.Separation.signedPhase G sign j i u v -
          Hilbert16.Separation.signedPhase G sign j l u v ≤
        v * (P.rate i u - P.rate l u) * (1 + G.error.value u) := by
  have hgap := G.angular_gap sign j i l (atHeight sign u v) hji hil hv
  rw [Hilbert16.Separation.atHeight_re, Hilbert16.Separation.atHeight_im, Complex.sub_im] at hgap
  have hs : lateralSign sign * lateralSign sign = 1 := by
    cases sign <;> simp [lateralSign]
  have habs : |lateralSign sign| = 1 := by
    cases sign <;> simp [lateralSign]
  have hsv : |lateralSign sign * v| = v := by
    rw [abs_mul, habs, one_mul, abs_of_nonneg hvpos]
  rw [hsv] at hgap
  have hfac : Hilbert16.Separation.signedPhase G sign j i u v -
      Hilbert16.Separation.signedPhase G sign j l u v - v * (P.rate i u - P.rate l u) =
      lateralSign sign *
        ((((G.determination sign j).logarithm i (atHeight sign u v)).im -
          ((G.determination sign j).logarithm l (atHeight sign u v)).im) -
          lateralSign sign * v * (P.rate i u - P.rate l u)) := by
    unfold Hilbert16.Separation.signedPhase
    linear_combination (v * (P.rate i u - P.rate l u)) * hs
  have hX : |Hilbert16.Separation.signedPhase G sign j i u v -
      Hilbert16.Separation.signedPhase G sign j l u v - v * (P.rate i u - P.rate l u)| ≤
      G.error.value u * v * (P.rate i u - P.rate l u) := by
    rw [hfac, abs_mul, habs, one_mul]
    exact hgap
  have hab := abs_le.mp hX
  constructor
  · linarith [hab.1]
  · linarith [hab.2]

/-- `exp (2e) ≤ 2` for `0 ≤ e ≤ 1/10`. -/
private theorem belowGood_exp_two {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 10) :
    Real.exp (2 * e) ≤ 2 := by
  have hx : |2 * e| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  nlinarith

/-- `(11/9) exp (4e) ≤ 2` for `0 ≤ e ≤ 1/10`. -/
private theorem belowGood_exp_four {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 10) :
    11 / 9 * Real.exp (4 * e) ≤ 2 := by
  have hx : |4 * e| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  nlinarith

/-- The main estimate at the point `atHeight sign u v`, with the real part `u` and the signed
height `v` given separately. -/
private theorem belowGood_later_ratio_aux (G : AngularGeometry P) {sign : Bool} {j i l : Fin m}
    (hji : j < i) (hil : i < l) {u v : ℝ} (hz : atHeight sign u v ∈ (G.room sign j).domain)
    (h0 : 0 ≤ v) (hg : v ≤ (G.room sign j).good u) (he : G.error.value u ≤ 1 / 10) :
    ((G.determination sign j).scale l (atHeight sign u v)).re ≤
      (2 * Real.exp (-(P.referenceLog i u - P.referenceLog l u)) + 2 * G.error.value u) *
        ((G.determination sign j).scale i (atHeight sign u v)).re := by
  obtain ⟨hu, hzlo, hzhi⟩ :=
    (Hilbert16.Separation.atHeight_mem_band_iff (G.room sign j) u v).mp hz
  have hmin : 0 < (G.room sign j).good u := ((G.room sign j).collar_small u hu).1
  obtain ⟨hord1, hord2, _⟩ := (G.room sign j).ordered u hu
  have hcol := (G.room sign j).collar_positive u hu
  have hsw := (G.room sign j).side_positive u hu
  have he0 : 0 ≤ G.error.value u := G.error.nonnegative u
  have he1 : G.error.value u ≤ 1 := by linarith
  have hlt1 : G.error.value u < 1 := by linarith
  have hjl : j ≤ l := le_trans hji.le hil.le
  have hΔ : 0 ≤ P.rate i u - P.rate l u := by
    have := G.real_rate_order sign j i l u hu hil
    linarith
  -- the good point and its position in the fringe
  have hgmem : atHeight sign u ((G.room sign j).good u) ∈ (G.room sign j).domain :=
    Hilbert16.Separation.good_height_mem_band (G.room sign j) hu
  obtain ⟨-, hgl, hgu⟩ :=
    (Hilbert16.Separation.atHeight_mem_band_iff (G.room sign j) u _).mp hgmem
  have hgfr : atHeight sign u ((G.room sign j).good u) ∈ (G.room sign j).fringe := by
    refine ⟨hgmem, ?_, ?_⟩
    · rw [Hilbert16.Separation.atHeight_re, Hilbert16.Separation.signedHeight_atHeight]
      linarith
    · rw [Hilbert16.Separation.atHeight_re, Hilbert16.Separation.signedHeight_atHeight]
      linarith
  -- phases: nonnegativity, monotonicity in height, and the owning bound at the good point
  have hPl_v : 0 ≤ Hilbert16.Separation.signedPhase G sign j l u v :=
    Hilbert16.Separation.signedPhase_nonnegative G hz hjl h0 he1
  have hPl_g : 0 ≤ Hilbert16.Separation.signedPhase G sign j l u ((G.room sign j).good u) :=
    Hilbert16.Separation.signedPhase_nonnegative G hgmem hjl hmin.le he1
  have hPi_g_own : Hilbert16.Separation.signedPhase G sign j i u ((G.room sign j).good u) ≤
      Hilbert16.Separation.signedPhase G sign j j u ((G.room sign j).good u) :=
    Hilbert16.Separation.signedPhase_le_owning G hgmem hji.le hmin.le he1
  have hPj_g_lt : Hilbert16.Separation.signedPhase G sign j j u ((G.room sign j).good u) <
      Real.pi / 2 :=
    (G.good_phase sign j u hu).2
  have hPi_g_lt : Hilbert16.Separation.signedPhase G sign j i u ((G.room sign j).good u) <
      Real.pi / 2 :=
    lt_of_le_of_lt hPi_g_own hPj_g_lt
  have hPi_v_g : Hilbert16.Separation.signedPhase G sign j i u v ≤
      Hilbert16.Separation.signedPhase G sign j i u ((G.room sign j).good u) :=
    (Hilbert16.Separation.signedPhase_strictMonoOn G hu hji.le hlt1).monotoneOn
      (Set.mem_Ioo.mpr ⟨hzlo, hzhi⟩) (Set.mem_Ioo.mpr ⟨hgl, hgu⟩) hg
  -- angular gaps between the owning index and the later index
  have hgapv := belowGood_phase_gap G hji.le hil hz h0
  have hgapg := belowGood_phase_gap G hji.le hil hgmem hmin.le
  have hPl_v_le : Hilbert16.Separation.signedPhase G sign j l u v ≤
      Hilbert16.Separation.signedPhase G sign j i u v := by
    have h := mul_nonneg (mul_nonneg h0 hΔ) (by linarith : (0 : ℝ) ≤ 1 - G.error.value u)
    linarith [hgapv.1]
  have hPl_g_le : Hilbert16.Separation.signedPhase G sign j l u ((G.room sign j).good u) ≤
      Hilbert16.Separation.signedPhase G sign j i u ((G.room sign j).good u) := by
    have h := mul_nonneg (mul_nonneg hmin.le hΔ) (by linarith : (0 : ℝ) ≤ 1 - G.error.value u)
    linarith [hgapg.1]
  have hδ : Hilbert16.Separation.signedPhase G sign j i u v -
      Hilbert16.Separation.signedPhase G sign j l u v ≤
      11 / 9 * (Hilbert16.Separation.signedPhase G sign j i u ((G.room sign j).good u) -
        Hilbert16.Separation.signedPhase G sign j l u ((G.room sign j).good u)) := by
    have h1 : v * (P.rate i u - P.rate l u) * (1 + G.error.value u) ≤
        (G.room sign j).good u * (P.rate i u - P.rate l u) * (1 + G.error.value u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg hΔ) (by linarith)
    have h2 : 0 ≤ (G.room sign j).good u * (P.rate i u - P.rate l u) *
        (11 / 9 * (1 - G.error.value u) - (1 + G.error.value u)) :=
      mul_nonneg (mul_nonneg hmin.le hΔ) (by linarith)
    linarith [hgapv.2, hgapg.1, h1, h2]
  -- cosine ratio at the two pairs
  have hcr := belowGood_cos_ratio (t := 11 / 9) (by norm_num) hPl_v hPl_v_le hPi_v_g hPi_g_lt
    hPl_g hPl_g_le hδ
  have hcos_lv : 0 ≤ Real.cos (Hilbert16.Separation.signedPhase G sign j l u v) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have hcos_iv : 0 ≤ Real.cos (Hilbert16.Separation.signedPhase G sign j i u v) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have hcos_lg : 0 ≤ Real.cos (Hilbert16.Separation.signedPhase G sign j l u
      ((G.room sign j).good u)) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have hcos_ig : 0 < Real.cos (Hilbert16.Separation.signedPhase G sign j i u
      ((G.room sign j).good u)) :=
    Real.cos_pos_of_mem_Ioo (Set.mem_Ioo.mpr ⟨by linarith [Real.pi_pos], hPi_g_lt⟩)
  -- real parts of the determinations as exponentials times cosines
  have hZl : ((G.determination sign j).scale l (atHeight sign u v)).re =
      Real.exp ((G.determination sign j).logarithm l (atHeight sign u v)).re *
        Real.cos (Hilbert16.Separation.signedPhase G sign j l u v) := by
    rw [belowGood_scale_re, belowGood_cos_logarithm]
  have hZi : ((G.determination sign j).scale i (atHeight sign u v)).re =
      Real.exp ((G.determination sign j).logarithm i (atHeight sign u v)).re *
        Real.cos (Hilbert16.Separation.signedPhase G sign j i u v) := by
    rw [belowGood_scale_re, belowGood_cos_logarithm]
  have hZl_g : ((G.determination sign j).scale l
      (atHeight sign u ((G.room sign j).good u))).re =
      Real.exp ((G.determination sign j).logarithm l
        (atHeight sign u ((G.room sign j).good u))).re *
        Real.cos (Hilbert16.Separation.signedPhase G sign j l u ((G.room sign j).good u)) := by
    rw [belowGood_scale_re, belowGood_cos_logarithm]
  have hZi_g : ((G.determination sign j).scale i
      (atHeight sign u ((G.room sign j).good u))).re =
      Real.exp ((G.determination sign j).logarithm i
        (atHeight sign u ((G.room sign j).good u))).re *
        Real.cos (Hilbert16.Separation.signedPhase G sign j i u ((G.room sign j).good u)) := by
    rw [belowGood_scale_re, belowGood_cos_logarithm]
  -- angular closeness of the real parts
  obtain ⟨hcl_v1, hcl_v2⟩ := abs_le.mp (belowGood_re_close G hjl hz)
  obtain ⟨hci_v1, hci_v2⟩ := abs_le.mp (belowGood_re_close G hji.le hz)
  obtain ⟨hcl_g1, hcl_g2⟩ := abs_le.mp (belowGood_re_close G hjl hgmem)
  obtain ⟨hci_g1, hci_g2⟩ := abs_le.mp (belowGood_re_close G hji.le hgmem)
  -- the later ratio at the good point
  have hlr := G.later_ratio sign j i l (atHeight sign u ((G.room sign j).good u)) hji hil hgfr
  rw [Hilbert16.Separation.atHeight_re, hZl_g, hZi_g] at hlr
  have hexp_lg : Real.exp (P.referenceLog l u - G.error.value u) ≤
      Real.exp ((G.determination sign j).logarithm l
        (atHeight sign u ((G.room sign j).good u))).re :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_ig : Real.exp ((G.determination sign j).logarithm i
      (atHeight sign u ((G.room sign j).good u))).re ≤
      Real.exp (P.referenceLog i u + G.error.value u) :=
    Real.exp_le_exp.mpr (by linarith)
  have hF4 : Real.exp (P.referenceLog l u - G.error.value u) *
      Real.cos (Hilbert16.Separation.signedPhase G sign j l u ((G.room sign j).good u)) ≤
      G.error.value u * (Real.exp (P.referenceLog i u + G.error.value u) *
        Real.cos (Hilbert16.Separation.signedPhase G sign j i u ((G.room sign j).good u))) := by
    refine le_trans (mul_le_mul_of_nonneg_right hexp_lg hcos_lg) (le_trans hlr ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_ig hcos_ig.le) he0
  have hsplit : Real.exp (P.referenceLog i u + G.error.value u) =
      Real.exp (P.referenceLog l u - G.error.value u) *
        Real.exp (P.referenceLog i u - P.referenceLog l u + 2 * G.error.value u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hF5 : Real.cos (Hilbert16.Separation.signedPhase G sign j l u
      ((G.room sign j).good u)) ≤
      G.error.value u * Real.exp (P.referenceLog i u - P.referenceLog l u +
        2 * G.error.value u) *
        Real.cos (Hilbert16.Separation.signedPhase G sign j i u ((G.room sign j).good u)) := by
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (P.referenceLog l u - G.error.value u))
    rw [hsplit] at hF4
    linarith [hF4]
  -- the cosine of the owning phase at the height v, normalised by the good cosine
  have hMl : Real.cos (Hilbert16.Separation.signedPhase G sign j l u v) ≤
      Real.cos (Hilbert16.Separation.signedPhase G sign j i u v) *
        (1 + 11 / 9 * G.error.value u * Real.exp (P.referenceLog i u - P.referenceLog l u +
          2 * G.error.value u)) := by
    refine le_of_mul_le_mul_right ?_ hcos_ig
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hF5 (by norm_num : (0 : ℝ) ≤ 11 / 9)) hcos_iv
    linarith [hcr, h1]
  have hRl : ((G.determination sign j).scale l (atHeight sign u v)).re ≤
      Real.exp (P.referenceLog l u + G.error.value u) *
        (Real.cos (Hilbert16.Separation.signedPhase G sign j i u v) *
          (1 + 11 / 9 * G.error.value u * Real.exp (P.referenceLog i u - P.referenceLog l u +
            2 * G.error.value u))) := by
    rw [hZl]
    calc Real.exp ((G.determination sign j).logarithm l (atHeight sign u v)).re *
          Real.cos (Hilbert16.Separation.signedPhase G sign j l u v)
        ≤ Real.exp (P.referenceLog l u + G.error.value u) *
          Real.cos (Hilbert16.Separation.signedPhase G sign j l u v) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hcos_lv
      _ ≤ _ := mul_le_mul_of_nonneg_left hMl (Real.exp_pos _).le
  have hRi : Real.exp (P.referenceLog i u - G.error.value u) *
      Real.cos (Hilbert16.Separation.signedPhase G sign j i u v) ≤
      ((G.determination sign j).scale i (atHeight sign u v)).re := by
    rw [hZi]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hcos_iv
  -- the exponential bookkeeping
  have hQ : Real.exp (P.referenceLog l u + G.error.value u) *
      (1 + 11 / 9 * G.error.value u * Real.exp (P.referenceLog i u - P.referenceLog l u +
        2 * G.error.value u)) ≤
      (2 * Real.exp (-(P.referenceLog i u - P.referenceLog l u)) + 2 * G.error.value u) *
        Real.exp (P.referenceLog i u - G.error.value u) := by
    have hA : Real.exp (P.referenceLog l u + G.error.value u) =
        Real.exp (P.referenceLog i u - G.error.value u) *
          Real.exp (2 * G.error.value u - (P.referenceLog i u - P.referenceLog l u)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hB : Real.exp (2 * G.error.value u - (P.referenceLog i u - P.referenceLog l u)) *
        Real.exp (P.referenceLog i u - P.referenceLog l u + 2 * G.error.value u) =
        Real.exp (4 * G.error.value u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hX : Real.exp (2 * G.error.value u - (P.referenceLog i u - P.referenceLog l u)) ≤
        2 * Real.exp (-(P.referenceLog i u - P.referenceLog l u)) := by
      rw [show 2 * G.error.value u - (P.referenceLog i u - P.referenceLog l u) =
          2 * G.error.value u + -(P.referenceLog i u - P.referenceLog l u) by ring,
        Real.exp_add]
      exact mul_le_mul_of_nonneg_right (belowGood_exp_two he0 he) (Real.exp_pos _).le
    have hY : 11 / 9 * G.error.value u * Real.exp (4 * G.error.value u) ≤
        2 * G.error.value u := by
      have h := mul_le_mul_of_nonneg_left (belowGood_exp_four he0 he) he0
      linarith
    have hK : Real.exp (2 * G.error.value u - (P.referenceLog i u - P.referenceLog l u)) +
        11 / 9 * G.error.value u * Real.exp (4 * G.error.value u) ≤
        2 * Real.exp (-(P.referenceLog i u - P.referenceLog l u)) + 2 * G.error.value u := by
      linarith
    calc Real.exp (P.referenceLog l u + G.error.value u) *
          (1 + 11 / 9 * G.error.value u * Real.exp (P.referenceLog i u - P.referenceLog l u +
            2 * G.error.value u))
        = Real.exp (P.referenceLog i u - G.error.value u) *
          (Real.exp (2 * G.error.value u - (P.referenceLog i u - P.referenceLog l u)) +
            11 / 9 * G.error.value u * Real.exp (4 * G.error.value u)) := by
          rw [hA, ← hB]
          ring
      _ ≤ Real.exp (P.referenceLog i u - G.error.value u) *
          (2 * Real.exp (-(P.referenceLog i u - P.referenceLog l u)) + 2 * G.error.value u) :=
          mul_le_mul_of_nonneg_left hK (Real.exp_pos _).le
      _ = (2 * Real.exp (-(P.referenceLog i u - P.referenceLog l u)) + 2 * G.error.value u) *
          Real.exp (P.referenceLog i u - G.error.value u) := by
          ring
  -- assemble
  have hcoef : 0 ≤ 2 * Real.exp (-(P.referenceLog i u - P.referenceLog l u)) +
      2 * G.error.value u := by
    have := Real.exp_pos (-(P.referenceLog i u - P.referenceLog l u))
    linarith
  calc ((G.determination sign j).scale l (atHeight sign u v)).re
      ≤ Real.exp (P.referenceLog l u + G.error.value u) *
          (Real.cos (Hilbert16.Separation.signedPhase G sign j i u v) *
            (1 + 11 / 9 * G.error.value u * Real.exp (P.referenceLog i u -
              P.referenceLog l u + 2 * G.error.value u))) := hRl
    _ = (Real.exp (P.referenceLog l u + G.error.value u) *
          (1 + 11 / 9 * G.error.value u * Real.exp (P.referenceLog i u -
            P.referenceLog l u + 2 * G.error.value u))) *
          Real.cos (Hilbert16.Separation.signedPhase G sign j i u v) := by ring
    _ ≤ ((2 * Real.exp (-(P.referenceLog i u - P.referenceLog l u)) +
          2 * G.error.value u) * Real.exp (P.referenceLog i u - G.error.value u)) *
          Real.cos (Hilbert16.Separation.signedPhase G sign j i u v) :=
          mul_le_mul_of_nonneg_right hQ hcos_iv
    _ = (2 * Real.exp (-(P.referenceLog i u - P.referenceLog l u)) +
          2 * G.error.value u) *
          (Real.exp (P.referenceLog i u - G.error.value u) *
            Real.cos (Hilbert16.Separation.signedPhase G sign j i u v)) := by ring
    _ ≤ (2 * Real.exp (-(P.referenceLog i u - P.referenceLog l u)) +
          2 * G.error.value u) * ((G.determination sign j).scale i (atHeight sign u v)).re :=
          mul_le_mul_of_nonneg_left hRi hcoef

/-- Below the good contour of an earlier band, at nonnegative signed height, later real parts stay small against a retained one: the fringe ratio of the good contour propagates down up to a factor one plus the angular error, plus the exponential real gap. -/
theorem belowGood_later_ratio (G : AngularGeometry P) {sign : Bool} {j i l : Fin m}
    (hji : j < i) (hil : i < l) {z : ℂ} (hz : z ∈ (G.room sign j).domain)
    (h0 : 0 ≤ signedHeight sign z) (hg : signedHeight sign z ≤ (G.room sign j).good z.re)
    (he : G.error.value z.re ≤ 1 / 10) :
    ((G.determination sign j).scale l z).re ≤
      (2 * Real.exp (-(P.referenceLog i z.re - P.referenceLog l z.re)) +
        2 * G.error.value z.re) * ((G.determination sign j).scale i z).re := by
  have hz' : atHeight sign z.re (signedHeight sign z) ∈ (G.room sign j).domain := by
    rw [Hilbert16.Separation.atHeight_signedHeight]
    exact hz
  have key := belowGood_later_ratio_aux G hji hil hz' h0 hg he
  rwa [Hilbert16.Separation.atHeight_signedHeight] at key

end Hilbert16.OneRateLayers
