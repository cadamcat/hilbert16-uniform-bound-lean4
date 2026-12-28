import Hilbert16.AdditiveA.LateralParts
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
/-! # The standard extended polygon is the union of two vertex stars -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private def lateralAffine (a b : ℝ) (w : ℂ) : ℝ := a * w.re + b * w.im

private def lateralDiamond (r : ℝ) : Set ℂ :=
  {w | lateralAffine 1 (1 / 3) w < r ∧
    lateralAffine 1 (-1 / 3) w < r ∧
    lateralAffine (-1) (1 / 3) w < r ∧
    lateralAffine (-1) (-1 / 3) w < r}

private def lateralSegment (c w : ℂ) (t : ℝ) : ℂ := c + (t : ℂ) * (w - c)

private theorem lateralAffine_isLinear (a b : ℝ) :
    IsLinearMap ℝ (lateralAffine a b) := by
  refine IsLinearMap.mk ?_ ?_
  · intro x y
    simp [lateralAffine, Complex.add_re, Complex.add_im]
    ring
  · intro t x
    simp [lateralAffine]
    ring

private theorem convex_lateralAffine_gt (a b c : ℝ) :
    Convex ℝ {w : ℂ | c < lateralAffine a b w} :=
  convex_halfSpace_gt (lateralAffine_isLinear a b) c

private theorem convex_lateralDiamond (r : ℝ) : Convex ℝ (lateralDiamond r) := by
  change Convex ℝ
    ({w : ℂ | lateralAffine 1 (1 / 3) w < r} ∩
      ({w | lateralAffine 1 (-1 / 3) w < r} ∩
        ({w | lateralAffine (-1) (1 / 3) w < r} ∩
          {w | lateralAffine (-1) (-1 / 3) w < r}))
      )
  exact (convex_halfSpace_lt (lateralAffine_isLinear 1 (1 / 3)) r).inter
    ((convex_halfSpace_lt (lateralAffine_isLinear 1 (-1 / 3)) r).inter
      ((convex_halfSpace_lt (lateralAffine_isLinear (-1) (1 / 3)) r).inter
        (convex_halfSpace_lt (lateralAffine_isLinear (-1) (-1 / 3)) r)))

private theorem lateralAffine_continuous (a b : ℝ) : Continuous (lateralAffine a b) := by
  unfold lateralAffine
  fun_prop

private theorem isOpen_lateralDiamond (r : ℝ) : IsOpen (lateralDiamond r) := by
  change IsOpen
    ({w : ℂ | lateralAffine 1 (1 / 3) w < r} ∩
      ({w | lateralAffine 1 (-1 / 3) w < r} ∩
        ({w | lateralAffine (-1) (1 / 3) w < r} ∩
          {w | lateralAffine (-1) (-1 / 3) w < r}))
      )
  exact (isOpen_lt (lateralAffine_continuous 1 (1 / 3)) continuous_const).inter
    ((isOpen_lt (lateralAffine_continuous 1 (-1 / 3)) continuous_const).inter
      ((isOpen_lt (lateralAffine_continuous (-1) (1 / 3)) continuous_const).inter
        (isOpen_lt (lateralAffine_continuous (-1) (-1 / 3)) continuous_const)))

private theorem mem_lateralDiamond_iff (r : ℝ) (w : ℂ) :
    w ∈ lateralDiamond r ↔
      -r < w.re ∧ w.re < r ∧ |w.im| < 3 * (r - |w.re|) := by
  constructor
  · intro hw
    rcases hw with ⟨h₁, h₂, h₃, h₄⟩
    have hsum : |w.re| + |w.im| / 3 < r := by
      by_cases hx : 0 ≤ w.re <;> by_cases hy : 0 ≤ w.im
      · rw [abs_of_nonneg hx, abs_of_nonneg hy]
        unfold lateralAffine at h₁
        nlinarith [h₁]
      · rw [abs_of_nonneg hx, abs_of_nonpos (le_of_not_ge hy)]
        unfold lateralAffine at h₂
        nlinarith [h₂]
      · rw [abs_of_nonpos (le_of_not_ge hx), abs_of_nonneg hy]
        unfold lateralAffine at h₃
        nlinarith [h₃]
      · rw [abs_of_nonpos (le_of_not_ge hx), abs_of_nonpos (le_of_not_ge hy)]
        unfold lateralAffine at h₄
        nlinarith [h₄]
    have hrabs : |w.re| < r := by nlinarith [abs_nonneg w.im]
    have hxlo : -r < w.re := (abs_lt.mp hrabs).1
    have hxhi : w.re < r := (abs_lt.mp hrabs).2
    have hydiv : |w.im| / 3 < r - |w.re| := by linarith
    have hy : |w.im| < 3 * (r - |w.re|) := by
      have hp : 0 < (3 : ℝ) := by norm_num
      simpa [mul_comm] using (div_lt_iff₀ hp).mp hydiv
    exact ⟨hxlo, hxhi, hy⟩
  · rintro ⟨hxlo, hxhi, hy⟩
    have hrabs : |w.re| < r := abs_lt.mpr ⟨hxlo, hxhi⟩
    have hydiv : |w.im| / 3 < r - |w.re| := by
      apply (div_lt_iff₀ (by norm_num : 0 < (3 : ℝ))).2
      simpa [mul_comm] using hy
    have hsum : |w.re| + |w.im| / 3 < r := by linarith
    have h₁ : lateralAffine 1 (1 / 3) w < r := by
      unfold lateralAffine
      nlinarith [le_abs_self w.re, neg_le_abs w.re, le_abs_self w.im, neg_le_abs w.im]
    have h₂ : lateralAffine 1 (-1 / 3) w < r := by
      unfold lateralAffine
      nlinarith [le_abs_self w.re, neg_le_abs w.re, le_abs_self w.im, neg_le_abs w.im]
    have h₃ : lateralAffine (-1) (1 / 3) w < r := by
      unfold lateralAffine
      nlinarith [le_abs_self w.re, neg_le_abs w.re, le_abs_self w.im, neg_le_abs w.im]
    have h₄ : lateralAffine (-1) (-1 / 3) w < r := by
      unfold lateralAffine
      nlinarith [le_abs_self w.re, neg_le_abs w.re, le_abs_self w.im, neg_le_abs w.im]
    exact ⟨h₁, h₂, h₃, h₄⟩

private theorem lateralAffine_segment (a b : ℝ) (c w : ℂ) (t : ℝ) :
    lateralAffine a b (lateralSegment c w t) =
      (1 - t) * lateralAffine a b c + t * lateralAffine a b w := by
  unfold lateralAffine lateralSegment
  simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im,
    Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem lateralSegment_eq_combo (c w : ℂ) (t : ℝ) :
    lateralSegment c w t = (1 - t) • c + t • w := by
  apply Complex.ext
  · simp [lateralSegment, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp [lateralSegment, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring

private theorem strict_combo_of_le {x y r t : ℝ} (hx : x ≤ r) (hy : y < r)
    (ht : 0 < t) (ht1 : t ≤ 1) : (1 - t) * x + t * y < r := by
  have hcx : (1 - t) * x ≤ (1 - t) * r :=
    mul_le_mul_of_nonneg_left hx (by linarith)
  have hcy : t * y < t * r := mul_lt_mul_of_pos_left hy ht
  calc
    (1 - t) * x + t * y ≤ (1 - t) * r + t * y := by linarith
    _ < (1 - t) * r + t * r := by linarith
    _ = r := by ring

private theorem lateralObstacle_iff (q s : ℝ) (w : ℂ) :
    q / 128 - |w.re| / 16 < s * w.im ↔
      q / 128 < -w.re / 16 + s * w.im ∨
        q / 128 < w.re / 16 + s * w.im := by
  by_cases hx : 0 ≤ w.re
  · rw [abs_of_nonneg hx]
    constructor
    · intro h
      right
      nlinarith [h]
    · rintro (h | h)
      · nlinarith [h]
      · nlinarith [h]
  · have hx' : w.re < 0 := lt_of_not_ge hx
    rw [abs_of_neg hx']
    constructor
    · intro h
      left
      nlinarith [h]
    · rintro (h | h)
      · nlinarith [h]
      · nlinarith [h]

/- Proof sketch. Rewrite the standard constants (`hG`: factor 9, slope 3, obstacle 1/128,
tilt 1/16, vertex radius 1/16); `1 < q < R / 4`. Let `s = if upper then 1 else -1`,
`D = {w | -9R < re < 9R ∧ |im| < 3 (9R - |re|)}`, `H₋ = {w | s * im > q/128 + re/16}`,
`H₊ = {w | s * im > q/128 - re/16}` (so the obstacle condition is `w ∈ H₋ ∪ H₊`, as
`-|re|/16 = min (re/16) (-re/16)`). Take `W₀ = (D ∩ H₋) ∪ ball (-9R) (1/16)` and
`W₁ = (D ∩ H₊) ∪ ball (9R) (1/16)`; both open, union = domain. Star property about
`-9R` for `w ∈ D ∩ H₋`: the point `-9R + τ (w + 9R)` (τ > 0) has
`|re| = 9R - τ (9R + re w)`-type bounds, lies in `D` (convexity of the diamond with
`-9R` on its boundary: `|im| = τ |im w| < 3 τ (9R - |re w|) ≤ 3 (9R - |re|)`) and in `H₋`
(convex, contains `-9R` since `9R/16 > q/128`); τ = 0 gives the ball center; for
`w` in the ball the segment stays in the ball. Symmetric for `W₁`. The intersection is
`D ∩ H₋ ∩ H₊` (the ball about `-9R` misses `H₊` as `s * im < 1/16 < q/128 + (9R - 1/16)/16`,
the two balls are disjoint), convex as an intersection of convex sets, and contains
`s * q * I`. -/
/-- The standard extended polygon is the union of two open sets, star-shaped
about the left and the right vertex respectively, with convex nonempty
intersection. Source: `06-additive.tex:193–213`. -/
theorem lateral_domain_decomposition (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) :
    ∃ W₀ W₁ : Set ℂ, IsOpen W₀ ∧ IsOpen W₁ ∧ G.domain upper q R = W₀ ∪ W₁ ∧
      ((-(G.factor * R) : ℝ) : ℂ) ∈ W₀ ∧
      (∀ w ∈ W₀, ∀ τ ∈ Icc (0 : ℝ) 1, ((-(G.factor * R) : ℝ) : ℂ) +
        (τ : ℂ) * (w - ((-(G.factor * R) : ℝ) : ℂ)) ∈ W₀) ∧
      ((G.factor * R : ℝ) : ℂ) ∈ W₁ ∧
      (∀ w ∈ W₁, ∀ τ ∈ Icc (0 : ℝ) 1, ((G.factor * R : ℝ) : ℂ) +
        (τ : ℂ) * (w - ((G.factor * R : ℝ) : ℂ)) ∈ W₁) ∧
      Convex ℝ (W₀ ∩ W₁) ∧ (W₀ ∩ W₁).Nonempty := by
  rcases hG with ⟨hfac, hslope, htilt, hobstacle, hradius, _⟩
  have hq1 : 1 < q := G.threshold_large.trans hq
  have hqpos : 0 < q := lt_trans zero_lt_one hq1
  have hRpos : 0 < R := by nlinarith
  have hRlarge : 1 < R := by nlinarith
  let s : ℝ := if upper then 1 else -1
  let D : Set ℂ := lateralDiamond (9 * R)
  let H₀ : Set ℂ := {w | q / 128 < lateralAffine (-1 / 16) s w}
  let H₁ : Set ℂ := {w | q / 128 < lateralAffine (1 / 16) s w}
  let L : ℂ := ((-(9 * R) : ℝ) : ℂ)
  let P : ℂ := ((9 * R : ℝ) : ℂ)
  let B₀ : Set ℂ := Metric.ball L (1 / 16)
  let B₁ : Set ℂ := Metric.ball P (1 / 16)
  let W₀ : Set ℂ := (D ∩ H₀) ∪ B₀
  let W₁ : Set ℂ := (D ∩ H₁) ∪ B₁
  have hsign (w : ℂ) : (if upper then w.im else -w.im) = s * w.im := by
    cases upper <;> simp [s]
  have hobs (w : ℂ) :
      q / 128 - |w.re| / 16 < s * w.im ↔ w ∈ H₀ ∨ w ∈ H₁ := by
    simpa [H₀, H₁, lateralAffine, div_eq_mul_inv, mul_comm, mul_left_comm,
      mul_assoc] using lateralObstacle_iff q s w
  have hpoly :
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper =
        (D ∩ H₀) ∪ (D ∩ H₁) := by
    ext w
    change (-G.factor * R < w.re ∧ w.re < G.factor * R ∧
      |w.im| < G.slope * (G.factor * R - |w.re|) ∧
      G.obstacle * q - G.tilt * |w.re| < (if upper then w.im else -w.im)) ↔
      (w ∈ D ∧ w ∈ H₀) ∨ (w ∈ D ∧ w ∈ H₁)
    rw [hfac, hslope, hobstacle, htilt, hsign w]
    constructor
    · rintro ⟨hxlo, hxhi, him, hobs'⟩
      have hD : w ∈ D := (mem_lateralDiamond_iff (9 * R) w).2
        ⟨by nlinarith [hxlo], hxhi, him⟩
      have hobs'' : q / 128 - |w.re| / 16 < s * w.im := by
        nlinarith [hobs']
      rcases (hobs w).1 hobs'' with h₀ | h₁
      · exact Or.inl ⟨hD, h₀⟩
      · exact Or.inr ⟨hD, h₁⟩
    · rintro (⟨hD, h₀⟩ | ⟨hD, h₁⟩)
      · have hobs'' : q / 128 - |w.re| / 16 < s * w.im := (hobs w).2 (Or.inl h₀)
        have hdiamond := (mem_lateralDiamond_iff (9 * R) w).1 hD
        refine ⟨by nlinarith [hdiamond.1], hdiamond.2.1, hdiamond.2.2, ?_⟩
        nlinarith [hobs'']
      · have hobs'' : q / 128 - |w.re| / 16 < s * w.im := (hobs w).2 (Or.inr h₁)
        have hdiamond := (mem_lateralDiamond_iff (9 * R) w).1 hD
        refine ⟨by nlinarith [hdiamond.1], hdiamond.2.1, hdiamond.2.2, ?_⟩
        nlinarith [hobs'']
  have hcover : G.domain upper q R = W₀ ∪ W₁ := by
    ext w
    change w ∈ additiveExtendedPolygon G.factor G.slope G.obstacle G.tilt
      G.vertexRadius q R upper ↔ w ∈ W₀ ∪ W₁
    simp only [additiveExtendedPolygon, Set.mem_union]
    rw [hpoly]
    simp only [W₀, W₁, D, H₀, H₁, B₀, B₁, L, P,
      hfac, hradius, Complex.ofReal_neg, Set.mem_union, Set.mem_inter_iff]
    tauto
  have hDopen : IsOpen D := by
    change IsOpen (lateralDiamond (9 * R))
    exact isOpen_lateralDiamond (9 * R)
  have hDconv : Convex ℝ D := by
    change Convex ℝ (lateralDiamond (9 * R))
    exact convex_lateralDiamond (9 * R)
  have hH₀open : IsOpen H₀ := by
    change IsOpen {w : ℂ | q / 128 < lateralAffine (-1 / 16) s w}
    exact isOpen_lt continuous_const (lateralAffine_continuous _ _)
  have hH₁open : IsOpen H₁ := by
    change IsOpen {w : ℂ | q / 128 < lateralAffine (1 / 16) s w}
    exact isOpen_lt continuous_const (lateralAffine_continuous _ _)
  have hH₀conv : Convex ℝ H₀ := by
    change Convex ℝ {w : ℂ | q / 128 < lateralAffine (-1 / 16) s w}
    exact convex_lateralAffine_gt _ _ _
  have hH₁conv : Convex ℝ H₁ := by
    change Convex ℝ {w : ℂ | q / 128 < lateralAffine (1 / 16) s w}
    exact convex_lateralAffine_gt _ _ _
  have hB₀open : IsOpen B₀ := by
    change IsOpen (Metric.ball L (1 / 16))
    exact Metric.isOpen_ball
  have hB₁open : IsOpen B₁ := by
    change IsOpen (Metric.ball P (1 / 16))
    exact Metric.isOpen_ball
  have hW₀open : IsOpen W₀ := by
    change IsOpen ((D ∩ H₀) ∪ B₀)
    exact (hDopen.inter hH₀open).union hB₀open
  have hW₁open : IsOpen W₁ := by
    change IsOpen ((D ∩ H₁) ∪ B₁)
    exact (hDopen.inter hH₁open).union hB₁open
  have hLforms :
      lateralAffine 1 (1 / 3) L ≤ 9 * R ∧
      lateralAffine 1 (-1 / 3) L ≤ 9 * R ∧
      lateralAffine (-1) (1 / 3) L ≤ 9 * R ∧
      lateralAffine (-1) (-1 / 3) L ≤ 9 * R := by
    simp [lateralAffine, L]
    all_goals nlinarith [hRpos]
  have hPforms :
      lateralAffine 1 (1 / 3) P ≤ 9 * R ∧
      lateralAffine 1 (-1 / 3) P ≤ 9 * R ∧
      lateralAffine (-1) (1 / 3) P ≤ 9 * R ∧
      lateralAffine (-1) (-1 / 3) P ≤ 9 * R := by
    simp [lateralAffine, P]
    all_goals nlinarith [hRpos]
  have hL_H₀ : L ∈ H₀ := by
    change q / 128 < lateralAffine (-1 / 16) s L
    simp [lateralAffine, L]
    nlinarith [hR]
  have hP_H₁ : P ∈ H₁ := by
    change q / 128 < lateralAffine (1 / 16) s P
    simp [lateralAffine, P]
    nlinarith [hR]
  have hLmem : L ∈ W₀ := by
    right
    change L ∈ Metric.ball L (1 / 16)
    simp [Metric.mem_ball]
  have hPmem : P ∈ W₁ := by
    right
    change P ∈ Metric.ball P (1 / 16)
    simp [Metric.mem_ball]
  have hstar₀ : ∀ w ∈ W₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      lateralSegment L w τ ∈ W₀ := by
    intro w hw τ hτ
    rcases hw with ⟨hwD, hwH₀⟩ | hwB₀
    · by_cases hτzero : τ = 0
      · subst τ
        right
        change lateralSegment L w 0 ∈ Metric.ball L (1 / 16)
        simp [lateralSegment, Metric.mem_ball]
      · have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτzero)
        left
        constructor
        · change lateralSegment L w τ ∈ lateralDiamond (9 * R)
          rcases hwD with ⟨hw₁, hw₂, hw₃, hw₄⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [lateralAffine_segment]
            exact strict_combo_of_le hLforms.1 hw₁ hτpos hτ.2
          · rw [lateralAffine_segment]
            exact strict_combo_of_le hLforms.2.1 hw₂ hτpos hτ.2
          · rw [lateralAffine_segment]
            exact strict_combo_of_le hLforms.2.2.1 hw₃ hτpos hτ.2
          · rw [lateralAffine_segment]
            exact strict_combo_of_le hLforms.2.2.2 hw₄ hτpos hτ.2
        · rw [lateralSegment_eq_combo L w τ]
          exact hH₀conv hL_H₀ hwH₀ (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
    · right
      have hwB₀norm : ‖w - L‖ < 1 / 16 := by
        change dist w L < 1 / 16 at hwB₀
        simpa [dist_eq_norm] using hwB₀
      have hsegmentNorm : ‖lateralSegment L w τ - L‖ < 1 / 16 := by
        calc
          ‖lateralSegment L w τ - L‖ = ‖(τ : ℂ)‖ * ‖w - L‖ := by
            simp [lateralSegment]
          _ = τ * ‖w - L‖ := by simp [Complex.norm_real, abs_of_nonneg hτ.1]
          _ ≤ 1 * ‖w - L‖ := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)
          _ < 1 / 16 := by simpa using hwB₀norm
      change dist (lateralSegment L w τ) L < 1 / 16
      simpa [dist_eq_norm] using hsegmentNorm
  have hstar₁ : ∀ w ∈ W₁, ∀ τ ∈ Icc (0 : ℝ) 1,
      lateralSegment P w τ ∈ W₁ := by
    intro w hw τ hτ
    rcases hw with ⟨hwD, hwH₁⟩ | hwB₁
    · by_cases hτzero : τ = 0
      · subst τ
        right
        change lateralSegment P w 0 ∈ Metric.ball P (1 / 16)
        simp [lateralSegment, Metric.mem_ball]
      · have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτzero)
        left
        constructor
        · change lateralSegment P w τ ∈ lateralDiamond (9 * R)
          rcases hwD with ⟨hw₁, hw₂, hw₃, hw₄⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [lateralAffine_segment]
            exact strict_combo_of_le hPforms.1 hw₁ hτpos hτ.2
          · rw [lateralAffine_segment]
            exact strict_combo_of_le hPforms.2.1 hw₂ hτpos hτ.2
          · rw [lateralAffine_segment]
            exact strict_combo_of_le hPforms.2.2.1 hw₃ hτpos hτ.2
          · rw [lateralAffine_segment]
            exact strict_combo_of_le hPforms.2.2.2 hw₄ hτpos hτ.2
        · rw [lateralSegment_eq_combo P w τ]
          exact hH₁conv hP_H₁ hwH₁ (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
    · right
      have hwB₁norm : ‖w - P‖ < 1 / 16 := by
        change dist w P < 1 / 16 at hwB₁
        simpa [dist_eq_norm] using hwB₁
      have hsegmentNorm : ‖lateralSegment P w τ - P‖ < 1 / 16 := by
        calc
          ‖lateralSegment P w τ - P‖ = ‖(τ : ℂ)‖ * ‖w - P‖ := by
            simp [lateralSegment]
          _ = τ * ‖w - P‖ := by simp [Complex.norm_real, abs_of_nonneg hτ.1]
          _ ≤ 1 * ‖w - P‖ := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)
          _ < 1 / 16 := by simpa using hwB₁norm
      change dist (lateralSegment P w τ) P < 1 / 16
      simpa [dist_eq_norm] using hsegmentNorm
  have hB₀bounds : ∀ w ∈ B₀, w.re < -(9 * R) + 1 / 16 ∧ |w.im| < 1 / 16 := by
    intro w hw
    have hwNorm : ‖w - L‖ < 1 / 16 := by
      change dist w L < 1 / 16 at hw
      simpa [dist_eq_norm] using hw
    have hre : |w.re + 9 * R| < 1 / 16 := by
      have hle : |(w - L).re| ≤ ‖w - L‖ := Complex.abs_re_le_norm (w - L)
      have hle' : |w.re + 9 * R| ≤ ‖w - L‖ := by simpa [L] using hle
      exact lt_of_le_of_lt hle' hwNorm
    have him : |w.im| < 1 / 16 := by
      have hle : |(w - L).im| ≤ ‖w - L‖ := Complex.abs_im_le_norm (w - L)
      have hle' : |w.im| ≤ ‖w - L‖ := by simpa [L] using hle
      exact lt_of_le_of_lt hle' hwNorm
    exact ⟨by linarith [(abs_lt.mp hre).2], him⟩
  have hB₁bounds : ∀ w ∈ B₁, 9 * R - 1 / 16 < w.re ∧ |w.im| < 1 / 16 := by
    intro w hw
    have hwNorm : ‖w - P‖ < 1 / 16 := by
      change dist w P < 1 / 16 at hw
      simpa [dist_eq_norm] using hw
    have hre : |w.re - 9 * R| < 1 / 16 := by
      have hle : |(w - P).re| ≤ ‖w - P‖ := Complex.abs_re_le_norm (w - P)
      have hle' : |w.re - 9 * R| ≤ ‖w - P‖ := by simpa [P] using hle
      exact lt_of_le_of_lt hle' hwNorm
    have him : |w.im| < 1 / 16 := by
      have hle : |(w - P).im| ≤ ‖w - P‖ := Complex.abs_im_le_norm (w - P)
      have hle' : |w.im| ≤ ‖w - P‖ := by simpa [P] using hle
      exact lt_of_le_of_lt hle' hwNorm
    exact ⟨by linarith [(abs_lt.mp hre).1], him⟩
  have hs_im_le_abs (w : ℂ) : s * w.im ≤ |w.im| := by
    cases upper <;> simp [s] <;> linarith [le_abs_self w.im, neg_le_abs w.im]
  have hB₁notH₀ : ∀ w ∈ B₁, w ∉ H₀ := by
    intro w hwB₁ hwH₀
    rcases hB₁bounds w hwB₁ with ⟨hre, him⟩
    change q / 128 < lateralAffine (-1 / 16) s w at hwH₀
    unfold lateralAffine at hwH₀
    have hsim : s * w.im < 1 / 16 := lt_of_le_of_lt (hs_im_le_abs w) him
    nlinarith [hwH₀, hRlarge, hqpos, hre, hsim]
  have hB₀notH₁ : ∀ w ∈ B₀, w ∉ H₁ := by
    intro w hwB₀ hwH₁
    rcases hB₀bounds w hwB₀ with ⟨hre, him⟩
    change q / 128 < lateralAffine (1 / 16) s w at hwH₁
    unfold lateralAffine at hwH₁
    have hsim : s * w.im < 1 / 16 := lt_of_le_of_lt (hs_im_le_abs w) him
    nlinarith [hwH₁, hRlarge, hqpos, hre, hsim]
  have hB₀B₁disjoint : ∀ w, w ∈ B₀ → w ∈ B₁ → False := by
    intro w hwB₀ hwB₁
    rcases hB₀bounds w hwB₀ with ⟨hre₀, _⟩
    rcases hB₁bounds w hwB₁ with ⟨hre₁, _⟩
    nlinarith [hRlarge]
  have hintersection : W₀ ∩ W₁ = D ∩ H₀ ∩ H₁ := by
    ext w
    simp only [W₀, W₁, Set.mem_inter_iff, Set.mem_union]
    constructor
    · rintro ⟨hw₀, hw₁⟩
      rcases hw₀ with ⟨hwD, hwH₀⟩ | hwB₀
      · rcases hw₁ with ⟨_, hwH₁⟩ | hwB₁
        · exact ⟨⟨hwD, hwH₀⟩, hwH₁⟩
        · exact (hB₁notH₀ w hwB₁ hwH₀).elim
      · rcases hw₁ with ⟨_, hwH₁⟩ | hwB₁
        · exact (hB₀notH₁ w hwB₀ hwH₁).elim
        · exact (hB₀B₁disjoint w hwB₀ hwB₁).elim
    · rintro ⟨⟨hwD, hwH₀⟩, hwH₁⟩
      exact ⟨Or.inl ⟨hwD, hwH₀⟩, Or.inl ⟨hwD, hwH₁⟩⟩
  have hintersectionConv : Convex ℝ (W₀ ∩ W₁) := by
    rw [hintersection]
    exact (hDconv.inter hH₀conv).inter hH₁conv
  let z : ℂ := ((if upper then q else -q : ℝ) : ℂ) * Complex.I
  have hzre : z.re = 0 := by
    cases upper <;> simp [z]
  have hzabs : |z.im| = q := by
    cases upper <;> simp [z, hqpos.le]
  have hzsign : s * z.im = q := by
    cases upper <;> simp [s, z]
  have hq128 : q / 128 < q := by nlinarith [hqpos]
  have hzD : z ∈ D := by
    apply (mem_lateralDiamond_iff (9 * R) z).2
    rw [hzre, hzabs]
    simp only [abs_zero]
    constructor
    · nlinarith [hRpos]
    constructor
    · nlinarith [hRpos]
    · nlinarith [hR, hqpos]
  have hzH₀ : z ∈ H₀ := by
    change q / 128 < lateralAffine (-1 / 16) s z
    simp only [lateralAffine, hzre, hzsign, mul_zero, zero_add]
    exact hq128
  have hzH₁ : z ∈ H₁ := by
    change q / 128 < lateralAffine (1 / 16) s z
    simp only [lateralAffine, hzre, hzsign, mul_zero, zero_add]
    exact hq128
  have hintersectionNonempty : (W₀ ∩ W₁).Nonempty := by
    refine ⟨z, ?_⟩
    rw [hintersection]
    exact ⟨⟨hzD, hzH₀⟩, hzH₁⟩
  have hleft : ((-(G.factor * R) : ℝ) : ℂ) ∈ W₀ := by
    rw [hfac]
    exact hLmem
  have hleftStar : ∀ w ∈ W₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      ((-(G.factor * R) : ℝ) : ℂ) + (τ : ℂ) *
        (w - ((-(G.factor * R) : ℝ) : ℂ)) ∈ W₀ := by
    intro w hw τ hτ
    rw [hfac]
    change lateralSegment L w τ ∈ W₀
    exact hstar₀ w hw τ hτ
  have hright : ((G.factor * R : ℝ) : ℂ) ∈ W₁ := by
    rw [hfac]
    exact hPmem
  have hrightStar : ∀ w ∈ W₁, ∀ τ ∈ Icc (0 : ℝ) 1,
      ((G.factor * R : ℝ) : ℂ) + (τ : ℂ) *
        (w - ((G.factor * R : ℝ) : ℂ)) ∈ W₁ := by
    intro w hw τ hτ
    rw [hfac]
    change lateralSegment P w τ ∈ W₁
    exact hstar₁ w hw τ hτ
  exact ⟨W₀, W₁, hW₀open, hW₁open, hcover, hleft, hleftStar,
    hright, hrightStar, hintersectionConv, hintersectionNonempty⟩

end Hilbert16.AdditiveA
