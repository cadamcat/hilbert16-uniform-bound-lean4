import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.Pending.BoundedFixedPoint
/-! # The complex inverse action -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint

private lemma inverseActionRoom_isOpen : IsOpen inverseActionRoom := by
  rw [inverseActionRoom]
  have hδ : Continuous (fun p : ℂ × ℂ × ℂ => ‖p.2.1‖) := by fun_prop
  have hqA : Continuous (fun p : ℂ × ℂ × ℂ => ‖p.1‖ / 2) := by fun_prop
  have hA : Continuous (fun p : ℂ × ℂ × ℂ => ‖p.2.2‖) := by fun_prop
  have hleft : Continuous (fun p : ℂ × ℂ × ℂ => -(‖p.2.2‖ * ‖p.1‖ / 2)) := by fun_prop
  have hright : Continuous (fun p : ℂ × ℂ × ℂ =>
      (p.2.2 * starRingEnd ℂ p.1).re) := by fun_prop
  exact (isOpen_lt hδ continuous_const).inter
    ((isOpen_lt hqA hA).inter (isOpen_lt hleft hright))

private lemma inverseActionRoom_center_data {q δ A : ℂ}
    (hp : (q, δ, A) ∈ inverseActionRoom) :
    q ≠ 0 ∧ A ≠ 0 ∧ 0 < ‖A / q‖ ∧ 1 / 2 < ‖A / q‖ ∧
      -(‖A / q‖ / 2) < (A / q).re := by
  rcases hp with ⟨hδ, hqA, hsector⟩
  have hA : A ≠ 0 := by
    intro h
    rw [h] at hqA
    simp at hqA
    have : 0 ≤ ‖q‖ / 2 := by positivity
    linarith
  have hq : q ≠ 0 := by
    intro h
    rw [h] at hsector
    simp at hsector
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hApos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have ht : 1 / 2 < ‖A‖ / ‖q‖ := by
    apply (lt_div_iff₀ hqpos).2
    nlinarith [hqA]
  have hcenter : -(‖A / q‖ / 2) < (A / q).re := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq, Complex.norm_div]
    have hcross : -(‖A‖ * ‖q‖ / 2) < A.re * q.re + A.im * q.im := by
      simpa [Complex.mul_re] using hsector
    rw [← add_div]
    have hleft : -(‖A‖ / ‖q‖ / 2) =
        (-(‖A‖ * ‖q‖ / 2)) / ‖q‖ ^ 2 := by
      field_simp [ne_of_gt hqpos]
    rw [hleft]
    apply (lt_div_iff₀ (sq_pos_of_pos hqpos)).2
    have hmul : (-(‖A‖ * ‖q‖ / 2) / ‖q‖ ^ 2) * ‖q‖ ^ 2 =
        -(‖A‖ * ‖q‖ / 2) := by
      field_simp [ne_of_gt hqpos]
    rw [hmul]
    exact hcross
  exact ⟨hq, hA, norm_pos_iff.mpr (div_ne_zero hA hq), by simpa [Complex.norm_div] using ht,
    hcenter⟩

private lemma inverseAction_center_disk_norm {c y : ℂ}
    (hd : ‖y - c‖ ≤ ‖c‖ / 4) :
    3 / 4 * ‖c‖ ≤ ‖y‖ ∧ ‖y‖ ≤ 5 / 4 * ‖c‖ := by
  have hu : ‖y‖ ≤ ‖c‖ + ‖y - c‖ := by
    calc
      ‖y‖ = ‖(y - c) + c‖ := by congr 1; ring
      _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
      _ = ‖c‖ + ‖y - c‖ := by ring
  have hl : ‖c‖ ≤ ‖y‖ + ‖y - c‖ := by
    have hrev : ‖c - y‖ = ‖y - c‖ := by
      calc
        ‖c - y‖ = ‖-(y - c)‖ := by congr 1; ring
        _ = ‖y - c‖ := norm_neg _
    calc
      ‖c‖ = ‖(c - y) + y‖ := by congr 1; ring
      _ ≤ ‖c - y‖ + ‖y‖ := norm_add_le _ _
      _ = ‖y - c‖ + ‖y‖ := by rw [hrev]
      _ = ‖y‖ + ‖y - c‖ := by ring
  constructor <;> linarith

private lemma inverseAction_slitPlane_of_center_disk {c y : ℂ}
    (hc : 0 < ‖c‖) (hsector : -(‖c‖ / 2) < c.re)
    (hd : ‖y - c‖ ≤ ‖c‖ / 4) : y ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : y.im = 0
  · left
    have himc : |c.im| ≤ ‖c‖ / 4 := by
      have h := Complex.abs_im_le_norm (c - y)
      rw [Complex.sub_im, him, sub_zero, norm_sub_rev] at h
      exact h.trans hd
    have hsquare : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
      have h := Complex.sq_norm_sub_sq_im c
      nlinarith
    have habs : ‖c‖ / 2 < |c.re| := by
      have hsqim : c.im ^ 2 ≤ (‖c‖ / 4) ^ 2 := by
        rw [← sq_abs c.im]
        nlinarith [himc, sq_nonneg (‖c‖ / 4 - |c.im|), abs_nonneg c.im]
      have hsqre : (‖c‖ / 2) ^ 2 < c.re ^ 2 := by
        nlinarith [hsquare, hsqim, sq_nonneg (‖c‖)]
      nlinarith [sq_abs c.re, abs_nonneg c.re]
    have hcre : ‖c‖ / 2 < c.re := by
      by_contra h
      have hle : c.re ≤ ‖c‖ / 2 := le_of_not_gt h
      by_cases hn : c.re < 0
      · rw [abs_of_neg hn] at habs
        linarith [hsector]
      · rw [abs_of_nonneg (le_of_not_gt hn)] at habs
        linarith
    have hreal : |y.re - c.re| ≤ ‖c‖ / 4 := by
      exact (Complex.abs_re_le_norm (y - c)).trans hd
    have hyre : 0 < y.re := by
      have := (abs_le.mp hreal).1
      nlinarith [hc]
    exact hyre
  · right
    exact him

private lemma inverseAction_hasDerivAt_log {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt Complex.log z⁻¹ z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  exact HasStrictDerivAt.hasDerivAt <|
    Complex.expOpenPartialHomeomorph.hasStrictDerivAt_symm hz hz0 <| by
      simpa [Complex.exp_log hz0] using! Complex.hasStrictDerivAt_exp (Complex.log z)

private lemma inverseAction_differentiableAt_log {z : ℂ}
    (hz : z ∈ Complex.slitPlane) : DifferentiableAt ℂ Complex.log z :=
  (inverseAction_hasDerivAt_log hz).differentiableAt

private lemma inverseAction_deriv_log {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv Complex.log z = z⁻¹ :=
  (inverseAction_hasDerivAt_log hz).deriv

private lemma inverseAction_analyticAt_log {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ Complex.log z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [Complex.isOpen_slitPlane.eventually_mem hz] with w hw
  exact inverseAction_differentiableAt_log hw

private lemma inverseAction_analyticAt_clog {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x)
    (hz : f x ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun y => Complex.log (f y)) x :=
  (inverseAction_analyticAt_log hz).comp hf

private lemma inverseAction_log_norm_bound {c y : ℂ}
    (hc : 0 < ‖c‖) (htc : 1 / 2 < ‖c‖) (hd : ‖y - c‖ ≤ ‖c‖ / 4) :
    ‖Complex.log y‖ ≤ 16 * ‖c‖ := by
  let t : ℝ := ‖c‖
  let s : ℝ := ‖y‖
  have ht : 0 < t := by dsimp [t]; exact hc
  have hs : 0 < s := by
    have h := (inverseAction_center_disk_norm hd).1
    dsimp [t, s]
    nlinarith [hc]
  have hbounds := inverseAction_center_disk_norm hd
  have hslo : 3 / 4 * t ≤ s := by simpa [t, s] using hbounds.1
  have hshi : s ≤ 5 / 4 * t := by simpa [t, s] using hbounds.2
  have hlogabs : |Real.log s| ≤ 10 / 3 * t := by
    by_cases ht1 : t < 1
    · have hslo' : 3 / 8 < s := by nlinarith
      have hsloinv : 1 / s ≤ 8 / 3 := by
        calc
          1 / s ≤ 1 / (3 / 8) := one_div_le_one_div_of_le (by norm_num) hslo'.le
          _ = 8 / 3 := by norm_num
      have hloginv : Real.log s⁻¹ ≤ s⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
      have hloglo : -(5 / 3 : ℝ) ≤ Real.log s := by
        rw [Real.log_inv] at hloginv
        have hsloinv' : s⁻¹ ≤ 8 / 3 := by simpa [one_div] using hsloinv
        nlinarith [hsloinv']
      have hshi' : s < 5 / 4 := by nlinarith
      have hloghi : Real.log s ≤ 5 / 3 := by
        have := Real.log_le_sub_one_of_pos hs
        nlinarith
      have habs : |Real.log s| ≤ 5 / 3 := (abs_le).2 ⟨hloglo, hloghi⟩
      dsimp [t]
      nlinarith [htc]
    · have ht1' : 1 ≤ t := le_of_not_gt ht1
      by_cases hs1 : s < 1
      · have hslo' : 3 / 4 ≤ s := by nlinarith
        have hsloinv : 1 / s ≤ 4 / 3 := by
          calc
            1 / s ≤ 1 / (3 / 4) := one_div_le_one_div_of_le (by norm_num) hslo'
            _ = 4 / 3 := by norm_num
        have hloginv : Real.log s⁻¹ ≤ s⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
        have hloglo : -(5 / 3 * t) ≤ Real.log s := by
          rw [Real.log_inv] at hloginv
          have hsloinv' : s⁻¹ ≤ 4 / 3 := by simpa [one_div] using hsloinv
          nlinarith [ht1', hsloinv']
        have hloghi : Real.log s ≤ 5 / 3 * t :=
          (Real.log_nonpos hs.le hs1.le).trans (by nlinarith [ht1'])
        have habs : |Real.log s| ≤ 5 / 3 * t := (abs_le).2 ⟨hloglo, hloghi⟩
        dsimp [t]
        nlinarith [habs]
      · have hs1' : 1 ≤ s := le_of_not_gt hs1
        have hloglo : -(5 / 3 * t) ≤ Real.log s := by
          have := Real.log_nonneg hs1'
          nlinarith [ht1']
        have hloghi : Real.log s ≤ 5 / 3 * t := by
          have h := Real.log_le_sub_one_of_pos hs
          nlinarith [hshi, h]
        have habs : |Real.log s| ≤ 5 / 3 * t := (abs_le).2 ⟨hloglo, hloghi⟩
        dsimp [t]
        nlinarith [habs]
  have hlog : ‖Complex.log y‖ ≤ |Real.log s| + Real.pi := by
    calc
      ‖Complex.log y‖ ≤ |(Complex.log y).re| + |(Complex.log y).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ = |Real.log s| + |y.arg| := by simp [Complex.log_re, Complex.log_im, s]
      _ ≤ |Real.log s| + Real.pi := by
        gcongr
        exact Complex.abs_arg_le_pi y
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have htotal : 10 / 3 * ‖c‖ + Real.pi ≤ 16 * ‖c‖ := by
    nlinarith [htc, hpi]
  calc
    ‖Complex.log y‖ ≤ |Real.log s| + Real.pi := hlog
    _ ≤ 10 / 3 * ‖c‖ + Real.pi := by
      simpa [t] using add_le_add_right hlogabs Real.pi
    _ ≤ 16 * ‖c‖ := htotal

private lemma inverseAction_log_lipschitz {c y₁ y₂ : ℂ}
    (hc : 0 < ‖c‖) (hsector : -(‖c‖ / 2) < c.re)
    (h₁ : ‖y₁ - c‖ ≤ ‖c‖ / 4) (h₂ : ‖y₂ - c‖ ≤ ‖c‖ / 4) :
    ‖Complex.log y₁ - Complex.log y₂‖ ≤ (4 / (3 * ‖c‖)) * ‖y₁ - y₂‖ := by
  let r : ℝ := ‖c‖ / 4
  let K : Set ℂ := Metric.closedBall c r
  have hr : 0 < r := by dsimp [r]; positivity
  have hconv : Convex ℝ K := convex_closedBall c r
  have hy₁ : y₁ ∈ K := by simpa [K, r, Metric.mem_closedBall, dist_eq_norm] using h₁
  have hy₂ : y₂ ∈ K := by simpa [K, r, Metric.mem_closedBall, dist_eq_norm] using h₂
  have hdiff : ∀ z ∈ K, DifferentiableAt ℂ Complex.log z := by
    intro z hz
    have hzc : ‖z - c‖ ≤ ‖c‖ / 4 := by
      simpa [K, r, Metric.mem_closedBall, dist_eq_norm] using hz
    exact inverseAction_differentiableAt_log
      (inverseAction_slitPlane_of_center_disk hc hsector hzc)
  have hderiv : ∀ z ∈ K, ‖deriv Complex.log z‖ ≤ 4 / (3 * ‖c‖) := by
    intro z hz
    have hzc : ‖z - c‖ ≤ ‖c‖ / 4 := by
      simpa [K, r, Metric.mem_closedBall, dist_eq_norm] using hz
    have hzlo : 3 / 4 * ‖c‖ ≤ ‖z‖ :=
      (inverseAction_center_disk_norm hzc).1
    have hzslit := inverseAction_slitPlane_of_center_disk hc hsector hzc
    rw [inverseAction_deriv_log hzslit, norm_inv]
    have hinv' : 1 / ‖z‖ ≤ 1 / (3 / 4 * ‖c‖) :=
      one_div_le_one_div_of_le (by positivity) hzlo
    have hinv : ‖z‖⁻¹ ≤ (3 / 4 * ‖c‖)⁻¹ := by simpa [one_div] using hinv'
    calc
      ‖z‖⁻¹ ≤ (3 / 4 * ‖c‖)⁻¹ := hinv
      _ = 4 / (3 * ‖c‖) := by ring
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := Complex.log) (s := K) (x := y₁) (y := y₂) hdiff hderiv hconv hy₁ hy₂
  simpa [dist_eq_norm, norm_sub_rev] using hlip

private def inverseActionScalar (p : ℂ × ℂ × ℂ) (z : ℂ) : ℂ :=
  -p.2.1 * (p.1 / p.2.2) * Complex.log (p.2.2 * (1 + z) / p.1)

private def inverseActionMap (v : ℂ × ℂ × ℂ → ℂ) : ℂ × ℂ × ℂ → ℂ :=
  fun p => inverseActionScalar p (v p)

private lemma inverseAction_scalar_data {p : ℂ × ℂ × ℂ} (hp : p ∈ inverseActionRoom)
    {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ ≤ 1 / 4) (hz₂ : ‖z₂‖ ≤ 1 / 4) :
    ‖inverseActionScalar p z₁ - inverseActionScalar p z₂‖ ≤
      (8 / 3) * ‖p.2.1‖ * ‖z₁ - z₂‖ := by
  obtain ⟨hq, hA, htpos, ht, hsector⟩ := inverseActionRoom_center_data hp
  let c : ℂ := p.2.2 / p.1
  let t : ℝ := ‖c‖
  let y₁ : ℂ := p.2.2 * (1 + z₁) / p.1
  let y₂ : ℂ := p.2.2 * (1 + z₂) / p.1
  have htc : t = ‖p.2.2 / p.1‖ := by simp [t, c]
  have htpos' : 0 < t := by simpa [t, c] using htpos
  have ht' : 1 / 2 < t := by simpa [t, c] using ht
  have hsector' : -(t / 2) < c.re := by simpa [t, c] using hsector
  have hy₁dist : ‖y₁ - c‖ ≤ t / 4 := by
    have heq : y₁ - c = c * z₁ := by
      dsimp [y₁, c]
      field_simp [hq]
      ring
    rw [heq, norm_mul, htc]
    nlinarith [norm_nonneg c]
  have hy₂dist : ‖y₂ - c‖ ≤ t / 4 := by
    have heq : y₂ - c = c * z₂ := by
      dsimp [y₂, c]
      field_simp [hq]
      ring
    rw [heq, norm_mul, htc]
    nlinarith [norm_nonneg c]
  have hloglip := inverseAction_log_lipschitz (c := c) (y₁ := y₁) (y₂ := y₂)
    htpos' hsector' (by simpa [t] using hy₁dist) (by simpa [t] using hy₂dist)
  have hy₁₂ : ‖y₁ - y₂‖ = t * ‖z₁ - z₂‖ := by
    have heq : y₁ - y₂ = c * (z₁ - z₂) := by
      dsimp [y₁, y₂, c]
      field_simp [hq]
      ring
    rw [heq, norm_mul, htc]
  have hqA : ‖p.1 / p.2.2‖ = 1 / t := by
    dsimp [t, c]
    rw [Complex.norm_div, Complex.norm_div]
    field_simp [norm_ne_zero_iff.mpr hq, norm_ne_zero_iff.mpr hA]
  have hnorm : ‖inverseActionScalar p z₁ - inverseActionScalar p z₂‖ =
      ‖p.2.1‖ * ‖p.1 / p.2.2‖ * ‖Complex.log y₁ - Complex.log y₂‖ := by
    have heq : inverseActionScalar p z₁ - inverseActionScalar p z₂ =
        (-p.2.1 * (p.1 / p.2.2)) * (Complex.log y₁ - Complex.log y₂) := by
      simp [inverseActionScalar, y₁, y₂]
      ring
    rw [heq, norm_mul, norm_mul, norm_neg]
  rw [hnorm, hqA]
  calc
    ‖p.2.1‖ * (1 / t) * ‖Complex.log y₁ - Complex.log y₂‖ ≤
        ‖p.2.1‖ * (1 / t) * ((4 / (3 * t)) * (t * ‖z₁ - z₂‖)) := by
          have hloglip' : ‖Complex.log y₁ - Complex.log y₂‖ ≤
              (4 / (3 * t)) * (t * ‖z₁ - z₂‖) := by
            rw [hy₁₂] at hloglip
            simpa [c, t] using hloglip
          exact mul_le_mul_of_nonneg_left hloglip' (by positivity)
    _ = (4 / (3 * t)) * ‖p.2.1‖ * ‖z₁ - z₂‖ := by
      field_simp [ne_of_gt htpos']
    _ ≤ (8 / 3) * ‖p.2.1‖ * ‖z₁ - z₂‖ := by
      have hinv : 1 / t ≤ 2 :=
        calc
          1 / t ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) (le_of_lt ht')
          _ = 2 := by norm_num
      have hcoef : 4 / (3 * t) ≤ 8 / 3 := by
        calc
          4 / (3 * t) = (4 / 3) * (1 / t) := by field_simp [ne_of_gt htpos']
          _ ≤ (4 / 3) * 2 := by exact mul_le_mul_of_nonneg_left hinv (by norm_num)
          _ = 8 / 3 := by ring
      calc
        (4 / (3 * t)) * ‖p.2.1‖ * ‖z₁ - z₂‖ =
            (4 / (3 * t)) * (‖p.2.1‖ * ‖z₁ - z₂‖) := by ring
        _ ≤ (8 / 3) * (‖p.2.1‖ * ‖z₁ - z₂‖) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (8 / 3) * ‖p.2.1‖ * ‖z₁ - z₂‖ := by ring

private lemma inverseAction_scalar_log_bound {p : ℂ × ℂ × ℂ} (hp : p ∈ inverseActionRoom)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    ‖inverseActionScalar p z‖ ≤ 16 * ‖p.2.1‖ := by
  obtain ⟨hq, hA, htpos, ht, hsector⟩ := inverseActionRoom_center_data hp
  let c : ℂ := p.2.2 / p.1
  let y : ℂ := p.2.2 * (1 + z) / p.1
  have hyc : ‖y - c‖ ≤ ‖c‖ / 4 := by
    have heq : y - c = c * z := by
      dsimp [y, c]
      field_simp [hq]
      ring
    rw [heq, norm_mul]
    nlinarith [norm_nonneg c]
  have hlog := inverseAction_log_norm_bound htpos (by simpa [c] using ht) hyc
  have hcoef : ‖p.1 / p.2.2‖ = 1 / ‖c‖ := by
    dsimp [c]
    rw [Complex.norm_div, Complex.norm_div]
    field_simp [norm_ne_zero_iff.mpr hq, norm_ne_zero_iff.mpr hA]
  calc
    ‖inverseActionScalar p z‖ = ‖p.2.1‖ * ‖p.1 / p.2.2‖ * ‖Complex.log y‖ := by
      simp [inverseActionScalar, y, norm_neg, mul_assoc]
    _ ≤ ‖p.2.1‖ * (1 / ‖c‖) * (16 * ‖c‖) := by
      rw [hcoef]
      apply mul_le_mul_of_nonneg_left hlog
      positivity
    _ = 16 * ‖p.2.1‖ := by
      have : ‖c‖ ≠ 0 := ne_of_gt htpos
      field_simp [this]

private lemma inverseActionMap_analytic {v : ℂ × ℂ × ℂ → ℂ}
    (hv : AnalyticOnNhd ℂ v inverseActionRoom)
    (hb : ∀ p ∈ inverseActionRoom, ‖v p‖ ≤ 1 / 4)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ inverseActionRoom) :
    AnalyticAt ℂ (inverseActionMap v) p := by
  obtain ⟨hq, hA, htpos, ht, hsector⟩ := inverseActionRoom_center_data hp
  have hqA : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ => x.1) p := analyticAt_fst
  have hδ : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ => x.2.1) p :=
    analyticAt_fst.comp analyticAt_snd
  have hAat : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ => x.2.2) p :=
    analyticAt_snd.comp analyticAt_snd
  have hvp : AnalyticAt ℂ v p := hv p hp
  have harg : AnalyticAt ℂ
      (fun x : ℂ × ℂ × ℂ => x.2.2 * (1 + v x) / x.1) p := by
    have hone : AnalyticAt ℂ (fun _ : ℂ × ℂ × ℂ => (1 : ℂ)) p := analyticAt_const
    have hadd : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ => 1 + v x) p := hone.add hvp
    have hmul : AnalyticAt ℂ
        (fun x : ℂ × ℂ × ℂ => x.2.2 * (1 + v x)) p := hAat.mul hadd
    have h := hmul.div hqA hq
    convert h using 1
  have hslit : p.2.2 * (1 + v p) / p.1 ∈ Complex.slitPlane := by
    exact inverseAction_slitPlane_of_center_disk htpos hsector (by
      have heq : p.2.2 * (1 + v p) / p.1 - p.2.2 / p.1 =
          (p.2.2 / p.1) * v p := by
        field_simp [hq]
        <;> ring
      rw [heq, norm_mul]
      calc
        ‖p.2.2 / p.1‖ * ‖v p‖ ≤ ‖p.2.2 / p.1‖ * (1 / 4) :=
          mul_le_mul_of_nonneg_left (hb p hp) (norm_nonneg _)
        _ = ‖p.2.2 / p.1‖ / 4 := by ring)
  have hlog : AnalyticAt ℂ
      (fun x : ℂ × ℂ × ℂ => Complex.log (x.2.2 * (1 + v x) / x.1)) p :=
    inverseAction_analyticAt_clog harg hslit
  have hcoef : AnalyticAt ℂ
      (fun x : ℂ × ℂ × ℂ => x.2.1 * (x.1 / x.2.2)) p := by
    have hdiv : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ => x.1 / x.2.2) p :=
      hqA.div hAat hA
    exact hδ.mul hdiv
  have hnegcoef : AnalyticAt ℂ
      (fun x : ℂ × ℂ × ℂ => -x.2.1 * (x.1 / x.2.2)) p := hδ.neg.mul
        (by
          have hdiv : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ => x.1 / x.2.2) p :=
            hqA.div hAat hA
          exact hdiv)
  have hfinal := hnegcoef.mul hlog
  change AnalyticAt ℂ (fun x => inverseActionScalar x (v x)) p
  convert hfinal using 1
  funext x
  rfl

/- Proof sketch. Write `W = A (1 + ω)`. The map
`(Tω) p = -δ (q / A) log (A (1 + ω p) / q)` sends analytic `ω` on `inverseActionRoom`
(open: strict inequalities of continuous functions) with `‖ω‖ ≤ 1/4` to analytic
functions with `‖Tω‖ ≤ 16 ‖δ‖ ≤ 1/4`: with `t = ‖A‖/‖q‖ > 1/2`, `‖A(1+ω)/q‖ ∈ [3t/4, 5t/4]`,
and `‖log (A(1+ω)/q)‖ ≤ 16t`. The point `A(1+ω)/q` lies in the disk of
radius `‖A/q‖/4` about `A/q`; since `re (A/q) > -‖A/q‖/2` this disk lies in
`Complex.slitPlane` (it avoids `0`; its points `y` satisfy `re y > -‖y‖ · 0.9`), so
`log` is analytic there, and on this convex disk `‖log y₁ - log y₂‖ ≤ ‖y₁ - y₂‖ / (3t/4)`
(`Convex.norm_image_sub_le_of_norm_deriv_le`), giving the contraction
`‖Tω₁ - Tω₂‖ ≤ (8/3) ‖δ‖ ‖ω₁ - ω₂‖ ≤ ‖ω₁ - ω₂‖ / 2`. Apply
`exists_bounded_analytic_fixedPoint` with `r = 1/4` and put `W p = A (1 + ω p)`;
then `W + δ q log (W/q) = A` and `‖W - A‖ = ‖A‖ ‖ω‖ ≤ 16 ‖δ‖ ‖A‖`. Uniqueness: a solution
`W'` with `‖W' - A‖ ≤ ‖A‖/4` gives `ω' = W'/A - 1` with `‖ω'‖ ≤ 1/4` fixed by the
pointwise map; the contraction gives `‖ω' - ω p‖ ≤ ‖ω' - ω p‖ / 2`. -/
/-- The complex inverse action: an analytic solution of `W + δ q log (W / q) = A`
on the room, within `16 ‖δ‖ ‖A‖` of `A`, unique within `‖A‖ / 4` of `A`.
Source: `06-additive.tex:129–170`. -/
theorem exists_inverse_action : ∃ W : ℂ × ℂ × ℂ → ℂ, AnalyticOnNhd ℂ W inverseActionRoom ∧
    ∀ p ∈ inverseActionRoom, W p + p.2.1 * p.1 * Complex.log (W p / p.1) = p.2.2 ∧
      ‖W p - p.2.2‖ ≤ 16 * ‖p.2.1‖ * ‖p.2.2‖ ∧
      ∀ W' : ℂ, ‖W' - p.2.2‖ ≤ ‖p.2.2‖ / 4 →
        W' + p.2.1 * p.1 * Complex.log (W' / p.1) = p.2.2 → W' = W p := by
  let T : (ℂ × ℂ × ℂ → ℂ) → ℂ × ℂ × ℂ → ℂ := inverseActionMap
  have hmaps : ∀ v : ℂ × ℂ × ℂ → ℂ, AnalyticOnNhd ℂ v inverseActionRoom →
      (∀ p ∈ inverseActionRoom, ‖v p‖ ≤ 1 / 4) →
      AnalyticOnNhd ℂ (T v) inverseActionRoom ∧
        ∀ p ∈ inverseActionRoom, ‖T v p‖ ≤ 1 / 4 := by
    intro v hv hb
    constructor
    · intro p hp
      change AnalyticAt ℂ (inverseActionMap v) p
      exact inverseActionMap_analytic hv hb hp
    · intro p hp
      change ‖inverseActionScalar p (v p)‖ ≤ 1 / 4
      have hbound := inverseAction_scalar_log_bound hp (hb p hp)
      have hsmall : 16 * ‖p.2.1‖ < 1 / 4 := by nlinarith [hp.1]
      exact hbound.trans hsmall.le
  have hcontr : ∀ v₁ v₂ : ℂ × ℂ × ℂ → ℂ,
      AnalyticOnNhd ℂ v₁ inverseActionRoom →
      (∀ p ∈ inverseActionRoom, ‖v₁ p‖ ≤ 1 / 4) →
      AnalyticOnNhd ℂ v₂ inverseActionRoom →
      (∀ p ∈ inverseActionRoom, ‖v₂ p‖ ≤ 1 / 4) → ∀ ε : ℝ,
      (∀ p ∈ inverseActionRoom, ‖v₁ p - v₂ p‖ ≤ ε) →
      ∀ p ∈ inverseActionRoom, ‖T v₁ p - T v₂ p‖ ≤ ε / 2 := by
    intro v₁ v₂ _ hb₁ _ hb₂ ε hdist p hp
    change ‖inverseActionScalar p (v₁ p) - inverseActionScalar p (v₂ p)‖ ≤ ε / 2
    have hlip := inverseAction_scalar_data hp (hb₁ p hp) (hb₂ p hp)
    have hcoef : (8 / 3) * ‖p.2.1‖ ≤ 1 / 2 := by nlinarith [hp.1]
    calc
      ‖inverseActionScalar p (v₁ p) - inverseActionScalar p (v₂ p)‖ ≤
          (8 / 3) * ‖p.2.1‖ * ‖v₁ p - v₂ p‖ := hlip
      _ ≤ (1 / 2) * ‖v₁ p - v₂ p‖ :=
        mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      _ ≤ (1 / 2) * ε :=
        mul_le_mul_of_nonneg_left (hdist p hp) (by norm_num)
      _ = ε / 2 := by ring
  obtain ⟨ω, hωanalytic, hωbound, hωfixed⟩ :=
    exists_bounded_analytic_fixedPoint inverseActionRoom_isOpen (by norm_num) T hmaps hcontr
  let W : ℂ × ℂ × ℂ → ℂ := fun p => p.2.2 * (1 + ω p)
  have hWanalytic : AnalyticOnNhd ℂ W inverseActionRoom := by
    intro p hp
    change AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ => x.2.2 * (1 + ω x)) p
    have hA : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ => x.2.2) p :=
      analyticAt_snd.comp analyticAt_snd
    have hone : AnalyticAt ℂ (fun _ : ℂ × ℂ × ℂ => (1 : ℂ)) p := analyticAt_const
    exact hA.mul (hone.add (hωanalytic p hp))
  refine ⟨W, hWanalytic, ?_⟩
  intro p hp
  obtain ⟨hq, hA, htpos, ht, hsector⟩ := inverseActionRoom_center_data hp
  have hωfix : inverseActionScalar p (ω p) = ω p := by
    simpa [T, inverseActionMap] using hωfixed p hp
  have hω16 : ‖ω p‖ ≤ 16 * ‖p.2.1‖ := by
    calc
      ‖ω p‖ = ‖inverseActionScalar p (ω p)‖ := by rw [hωfix]
      _ ≤ 16 * ‖p.2.1‖ := inverseAction_scalar_log_bound hp (hωbound p hp)
  have hAω : p.2.2 * ω p =
      -p.2.1 * p.1 * Complex.log (W p / p.1) := by
    calc
      p.2.2 * ω p = p.2.2 * inverseActionScalar p (ω p) := by rw [hωfix]
      _ = -p.2.1 * p.1 * Complex.log (W p / p.1) := by
        dsimp [inverseActionScalar, W]
        field_simp [hA]
  have heq : W p + p.2.1 * p.1 * Complex.log (W p / p.1) = p.2.2 := by
    calc
      W p + p.2.1 * p.1 * Complex.log (W p / p.1) =
          p.2.2 * (1 + ω p) + p.2.1 * p.1 * Complex.log (W p / p.1) := by rfl
      _ = p.2.2 := by linear_combination hAω
  have hnear : ‖W p - p.2.2‖ ≤ 16 * ‖p.2.1‖ * ‖p.2.2‖ := by
    change ‖p.2.2 * (1 + ω p) - p.2.2‖ ≤ _
    have halg : p.2.2 * (1 + ω p) - p.2.2 = p.2.2 * ω p := by ring
    rw [halg, norm_mul]
    calc
      ‖p.2.2‖ * ‖ω p‖ ≤ ‖p.2.2‖ * (16 * ‖p.2.1‖) :=
        mul_le_mul_of_nonneg_left hω16 (norm_nonneg _)
      _ = 16 * ‖p.2.1‖ * ‖p.2.2‖ := by ring
  refine ⟨heq, hnear, ?_⟩
  intro W' hW'near hW'eq
  let z' : ℂ := W' / p.2.2 - 1
  have hrep : p.2.2 * (1 + z') = W' := by
    dsimp [z']
    field_simp [hA]
    ring
  have hz' : ‖z'‖ ≤ 1 / 4 := by
    have hquot : z' = (W' - p.2.2) / p.2.2 := by
      dsimp [z']
      field_simp [hA]
    rw [hquot, Complex.norm_div]
    calc
      ‖W' - p.2.2‖ / ‖p.2.2‖ ≤ (‖p.2.2‖ / 4) / ‖p.2.2‖ :=
        div_le_div_of_nonneg_right hW'near (norm_nonneg _)
      _ = 1 / 4 := by field_simp [ne_of_gt (norm_pos_iff.mpr hA)]
  let L : ℂ := Complex.log (p.2.2 * (1 + z') / p.1)
  have hlinear : p.2.2 * z' + p.2.1 * p.1 * L = 0 := by
    have h := hW'eq
    rw [← hrep] at h
    dsimp [L]
    linear_combination h
  have hAz : p.2.2 * z' = -p.2.1 * p.1 * L := by linear_combination hlinear
  have hquot : -p.2.1 * (p.1 / p.2.2) * L = z' := by
    calc
      -p.2.1 * (p.1 / p.2.2) * L = (-p.2.1 * p.1 * L) / p.2.2 := by
        field_simp [hA]
      _ = (p.2.2 * z') / p.2.2 := by rw [hAz]
      _ = z' := by field_simp [hA]
  have hz'fix : inverseActionScalar p z' = z' := by
    simpa [inverseActionScalar, L] using hquot
  have hdist : ‖z' - ω p‖ ≤ (8 / 3) * ‖p.2.1‖ * ‖z' - ω p‖ := by
    calc
      ‖z' - ω p‖ =
          ‖inverseActionScalar p z' - inverseActionScalar p (ω p)‖ := by rw [hz'fix, hωfix]
      _ ≤ (8 / 3) * ‖p.2.1‖ * ‖z' - ω p‖ :=
        inverseAction_scalar_data hp hz' (hωbound p hp)
  have hcontract : (8 / 3) * ‖p.2.1‖ ≤ 1 / 2 := by nlinarith [hp.1]
  have hdist' : ‖z' - ω p‖ ≤ (1 / 2) * ‖z' - ω p‖ :=
    hdist.trans (mul_le_mul_of_nonneg_right hcontract (norm_nonneg _))
  have hzero : ‖z' - ω p‖ = 0 := by
    nlinarith [hdist', norm_nonneg (z' - ω p)]
  have hz'eq : z' = ω p := sub_eq_zero.mp (norm_eq_zero.mp hzero)
  calc
    W' = p.2.2 * (1 + z') := hrep.symm
    _ = p.2.2 * (1 + ω p) := by rw [hz'eq]
    _ = W p := rfl

end Hilbert16.AdditiveA
