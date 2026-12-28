import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
/-! # Openness, star shape and monotonicity of a lateral polygon -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Open: finite intersection of strict inequalities between continuous
functions of `w` (`isOpen_lt`, `continuous_re`, `continuous_im`, `continuous_abs`). Apex
`c = ι q` (`ι = lateralApex upper`, signed imaginary part `q`): `|im c| = q < slope factor R`
and `obstacle q < q` (`obstacle < tilt / 4 < 1 / 32`). Star: for `w` in the polygon and
`θ ∈ [0, 1]`, `c + θ (w - c)` has `re = θ re w`, signed imaginary part `q + θ (σim w - q)`;
the strip and the diamond `|im| + slope |re| < slope factor R` are convex and contain `c`
and `w`; the obstacle: `obstacle q - tilt θ |re w| < q + θ (σim w - q)` follows from
`σim w > obstacle q - tilt |re w|` multiplied by `θ` plus `(1 - θ) obstacle q < (1 - θ) q`.
Origin: at `re = 0` the obstacle condition forces signed imaginary part `> obstacle q > 0`.
Monotone: `factor R ≤ factor R'` in the strip and the diamond, the obstacle is unchanged. -/

private lemma weighted_strict {θ a b c d : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hac : a < c) (hbd : b < d) :
    (1 - θ) * a + θ * b < (1 - θ) * c + θ * d := by
  by_cases hθeq : θ = 1
  · subst θ
    simpa using hbd
  · have hθlt : θ < 1 := lt_of_le_of_ne hθ1 hθeq
    have hgapA : 0 < c - a := sub_pos.mpr hac
    have hgapB : 0 < d - b := sub_pos.mpr hbd
    have hgap : 0 < (1 - θ) * (c - a) + θ * (d - b) := by
      have hfirst : 0 < (1 - θ) * (c - a) :=
        mul_pos (sub_pos.mpr hθlt) hgapA
      have hsecond : 0 ≤ θ * (d - b) := mul_nonneg hθ0 (le_of_lt hgapB)
      linarith
    nlinarith [hgap]
/-- A lateral polygon is open, star-shaped about its apex `± i q`, avoids the
origin, and increases with the outer anchor. -/
theorem polygon_facts (G : AdditiveLateralGeometry) (upper : Bool) {q R : ℝ} (hq : 0 < q)
    (hR : 4 * q < R) :
    IsOpen (additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) ∧
    lateralApex upper * q ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∧
    (∀ w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper, ∀ θ ∈ Icc (0 : ℝ) 1,
      lateralApex upper * q + (θ : ℂ) * (w - lateralApex upper * q) ∈
        additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) ∧
    (0 : ℂ) ∉ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∧
    ∀ R' : ℝ, R ≤ R' → additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ⊆
      additivePolygon G.factor G.slope G.obstacle G.tilt q R' upper := by
  let B : ℝ := G.factor * R
  let c : ℂ := lateralApex upper * (q : ℂ)
  have hRpos : 0 < R := by nlinarith
  have hfpos : 0 < G.factor := by linarith [G.factor_large]
  have hspos : 0 < G.slope := by linarith [G.slope_large]
  have hBpos : 0 < B := by dsimp [B]; exact mul_pos hfpos hRpos
  have hscale : 32 * q < B := by
    dsimp [B]
    calc
      32 * q < G.factor * (4 * q) := by
        have h := mul_lt_mul_of_pos_right G.factor_large hq
        nlinarith [h]
      _ < G.factor * R := mul_lt_mul_of_pos_left hR hfpos
  have hqDiamond : q < G.slope * B := by
    have hBsmall : q < B := by linarith
    have hBslope : B < G.slope * B := by
      simpa using
        (mul_lt_mul_of_pos_right (by linarith [G.slope_large] : 1 < G.slope) hBpos)
    exact lt_trans hBsmall hBslope
  have hobstacle : G.obstacle < 1 := by
    linarith [G.obstacle_small, G.tilt_small]
  have hqObstacle : G.obstacle * q < q := by
    exact (mul_lt_mul_of_pos_right hobstacle hq).trans_eq (by ring)
  have hc_re : c.re = 0 := by
    dsimp [c, lateralApex]
    cases upper <;> simp [Complex.mul_re, Complex.mul_im]
  have hc_im : c.im = (if upper then q else -q) := by
    dsimp [c, lateralApex]
    cases upper <;> simp [Complex.mul_re, Complex.mul_im]
  have hc_abs : |c.im| = q := by
    cases upper <;> simp [hc_im, abs_of_pos hq]
  have hc_signed : (if upper then c.im else -c.im) = q := by
    cases upper <;> simp [hc_im]

  have hOpenLeft : IsOpen {w : ℂ | -G.factor * R < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hOpenRight : IsOpen {w : ℂ | w.re < G.factor * R} :=
    isOpen_lt Complex.continuous_re continuous_const
  have hOpenDiamond : IsOpen {w : ℂ | |w.im| < G.slope * (B - |w.re|)} := by
    apply isOpen_lt
    · exact Continuous.abs Complex.continuous_im
    · exact continuous_const.mul
        (continuous_const.sub (Continuous.abs Complex.continuous_re))
  have hSignedContinuous : Continuous (fun w : ℂ => if upper then w.im else -w.im) := by
    by_cases hu : upper
    · simpa [hu] using Complex.continuous_im
    · simp only [hu]
      change Continuous (fun w : ℂ => -w.im)
      exact Complex.continuous_im.neg
  have hOpenObstacle : IsOpen
      {w : ℂ | G.obstacle * q - G.tilt * |w.re| < if upper then w.im else -w.im} := by
    apply isOpen_lt
    · exact continuous_const.sub
        (continuous_const.mul (Continuous.abs Complex.continuous_re))
    · exact hSignedContinuous
  have hopen : IsOpen (additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) := by
    change IsOpen
      ({w : ℂ | -G.factor * R < w.re} ∩
        ({w : ℂ | w.re < G.factor * R} ∩
          ({w : ℂ | |w.im| < G.slope * (B - |w.re|)} ∩
            {w : ℂ | G.obstacle * q - G.tilt * |w.re| <
              if upper then w.im else -w.im})))
    exact hOpenLeft.inter (hOpenRight.inter (hOpenDiamond.inter hOpenObstacle))

  constructor
  · exact hopen
  constructor
  · change -G.factor * R < c.re ∧ c.re < B ∧ |c.im| < G.slope * (B - |c.re|) ∧
      G.obstacle * q - G.tilt * |c.re| < if upper then c.im else -c.im
    constructor
    · rw [hc_re]
      linarith [hBpos]
    constructor
    · rw [hc_re]
      exact hBpos
    constructor
    · rw [hc_re, hc_abs]
      simpa [B] using hqDiamond
    · rw [hc_re]
      simpa [hc_signed] using hqObstacle
  constructor
  · intro w hw θ hθ
    have hpoly : -B < w.re ∧ w.re < B ∧ |w.im| < G.slope * (B - |w.re|) ∧
        G.obstacle * q - G.tilt * |w.re| < if upper then w.im else -w.im := by
      simpa [additivePolygon, B] using hw
    have hθ0 : 0 ≤ θ := hθ.1
    have hθ1 : θ ≤ 1 := hθ.2
    have hθone : 0 ≤ 1 - θ := by linarith
    let z : ℂ := c + (θ : ℂ) * (w - c)
    have hz_re : z.re = θ * w.re := by
      simp [z, Complex.add_re, Complex.mul_re, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_im, hc_re]
    have hz_im : z.im = (1 - θ) * c.im + θ * w.im := by
      simp [z, Complex.add_im, Complex.mul_im, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hz_signed : (if upper then z.im else -z.im) =
        (1 - θ) * q + θ * (if upper then w.im else -w.im) := by
      cases upper <;> simp [hz_im, hc_im] <;> ring
    have hz_abs_re : |z.re| = θ * |w.re| := by
      rw [hz_re, abs_mul, abs_of_nonneg hθ0]
    have hz_left : -B < z.re := by
      rw [hz_re]
      have h := weighted_strict hθ0 hθ1 (a := -B) (b := -B) (c := 0)
        (d := w.re) (by linarith [hBpos]) hpoly.1
      nlinarith [h]
    have hz_right : z.re < B := by
      rw [hz_re]
      have h := weighted_strict hθ0 hθ1 (a := 0) (b := w.re) (c := B)
        (d := B) (by linarith [hBpos]) hpoly.2.1
      nlinarith [h]
    have hwDiamond : |w.im| + G.slope * |w.re| < G.slope * B := by
      nlinarith [hpoly.2.2.1]
    have hmixDiamond := weighted_strict hθ0 hθ1 hqDiamond hwDiamond
    have hzAbsIm : |z.im| ≤ (1 - θ) * q + θ * |w.im| := by
      calc
        |z.im| = |(1 - θ) * c.im + θ * w.im| := by rw [hz_im]
        _ ≤ |(1 - θ) * c.im| + |θ * w.im| := abs_add_le _ _
        _ = (1 - θ) * q + θ * |w.im| := by
          simp [abs_mul, hc_abs, abs_of_nonneg hθone, abs_of_nonneg hθ0]
    have hzDiamondSum : |z.im| + G.slope * |z.re| < G.slope * B := by
      calc
        |z.im| + G.slope * |z.re| ≤
            (1 - θ) * q + θ * |w.im| + G.slope * (θ * |w.re|) := by
              rw [hz_abs_re]
              nlinarith [hzAbsIm]
        _ = (1 - θ) * q + θ * (|w.im| + G.slope * |w.re|) := by ring
        _ < G.slope * B := by nlinarith [hmixDiamond]
    have hzDiamond : |z.im| < G.slope * (B - |z.re|) := by
      nlinarith [hzDiamondSum]
    have hmixObstacle := weighted_strict hθ0 hθ1 hqObstacle hpoly.2.2.2
    have hzObstacle : G.obstacle * q - G.tilt * |z.re| <
        if upper then z.im else -z.im := by
      rw [hz_abs_re, hz_signed]
      nlinarith [hmixObstacle]
    change -G.factor * R < z.re ∧ z.re < B ∧ |z.im| < G.slope * (B - |z.re|) ∧
      G.obstacle * q - G.tilt * |z.re| < if upper then z.im else -z.im
    refine ⟨?_, hz_right, hzDiamond, hzObstacle⟩
    simpa [B] using hz_left
  constructor
  · intro hzero
    have hzero' : -B < (0 : ℂ).re ∧ (0 : ℂ).re < B ∧
        |(0 : ℂ).im| < G.slope * (B - |(0 : ℂ).re|) ∧
        G.obstacle * q - G.tilt * |(0 : ℂ).re| <
          if upper then (0 : ℂ).im else -(0 : ℂ).im := by
      simpa [additivePolygon, B] using hzero
    have hpos : 0 < G.obstacle * q := mul_pos G.obstacle_positive hq
    have hobs := hzero'.2.2.2
    simp at hobs
    nlinarith
  · intro R' hRR' w hw
    have hpoly : -B < w.re ∧ w.re < B ∧ |w.im| < G.slope * (B - |w.re|) ∧
        G.obstacle * q - G.tilt * |w.re| < if upper then w.im else -w.im := by
      simpa [additivePolygon, B] using hw
    have hBmono : B ≤ G.factor * R' := by
      dsimp [B]
      exact mul_le_mul_of_nonneg_left hRR' (le_of_lt hfpos)
    have hdiamondMono : G.slope * (B - |w.re|) ≤
        G.slope * (G.factor * R' - |w.re|) := by
      apply mul_le_mul_of_nonneg_left
      · linarith [hBmono]
      · exact le_of_lt hspos
    change -G.factor * R' < w.re ∧ w.re < G.factor * R' ∧
      |w.im| < G.slope * (G.factor * R' - |w.re|) ∧
      G.obstacle * q - G.tilt * |w.re| < if upper then w.im else -w.im
    refine ⟨?_, ?_, ?_, hpoly.2.2.2⟩
    · calc
        -G.factor * R' = -(G.factor * R') := by ring
        _ ≤ -B := neg_le_neg hBmono
        _ < w.re := hpoly.1
    · exact lt_of_lt_of_le hpoly.2.1 hBmono
    · calc
        |w.im| < G.slope * (B - |w.re|) := hpoly.2.2.1
        _ ≤ G.slope * (G.factor * R' - |w.re|) := hdiamondMono

end Hilbert16.AdditiveA
