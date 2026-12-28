import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
/-! # Gentle paths from either vertex to the low part of the polygon -/

noncomputable section

set_option maxHeartbeats 800000

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private def lowOrientedImag (upper : Bool) (z : ℂ) : ℝ :=
  if upper then z.im else -z.im

private lemma low_segment_re (a b : ℂ) (τ : ℝ) :
    (a + (τ : ℂ) * (b - a)).re = (1 - τ) * a.re + τ * b.re := by
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

private lemma low_segment_im (a b : ℂ) (τ : ℝ) :
    (a + (τ : ℂ) * (b - a)).im = (1 - τ) * a.im + τ * b.im := by
  simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul]
  ring

private lemma residualLow_segment_mem (G : AdditiveLateralGeometry) (upper : Bool)
    (q R : ℝ) (a b : ℂ) (τ : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hsame : (a.re ≤ 0 ∧ b.re ≤ 0) ∨ (0 ≤ a.re ∧ 0 ≤ b.re))
    (haLow : 2 * |a.im| ≤ G.factor * R - |a.re|)
    (hbLow : 2 * |b.im| < G.factor * R - |b.re|)
    (haRange : |a.re| ≤ G.factor * R)
    (hbRange : |b.re| < G.factor * R)
    (haObs : G.obstacle * q - G.tilt * |a.re| < lowOrientedImag upper a)
    (hbObs : G.obstacle * q - G.tilt * |b.re| < lowOrientedImag upper b) :
    a + (τ : ℂ) * (b - a) ∈ residualLowRegion G upper q R := by
  let z := a + (τ : ℂ) * (b - a)
  let α := 1 - τ
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have hτ : 0 ≤ τ := le_of_lt hτ0
  have hsum : α + τ = 1 := by dsimp [α]; ring
  have hre : z.re = α * a.re + τ * b.re := by
    calc z.re = (a + (τ : ℂ) * (b - a)).re := rfl
      _ = (1 - τ) * a.re + τ * b.re := low_segment_re a b τ
      _ = α * a.re + τ * b.re := by dsimp [α]
  have him : z.im = α * a.im + τ * b.im := by
    calc z.im = (a + (τ : ℂ) * (b - a)).im := rfl
      _ = (1 - τ) * a.im + τ * b.im := low_segment_im a b τ
      _ = α * a.im + τ * b.im := by dsimp [α]
  have horient : lowOrientedImag upper z =
      α * lowOrientedImag upper a + τ * lowOrientedImag upper b := by
    cases upper <;> simp [lowOrientedImag, z, α, low_segment_im] <;> ring
  have hsame_z : (z.re ≤ 0 ∧ a.re ≤ 0 ∧ b.re ≤ 0) ∨
      (0 ≤ z.re ∧ 0 ≤ a.re ∧ 0 ≤ b.re) := by
    rcases hsame with hneg | hpos
    · left
      refine ⟨?_, hneg.1, hneg.2⟩
      rw [hre]
      nlinarith
    · right
      refine ⟨?_, hpos.1, hpos.2⟩
      rw [hre]
      nlinarith
  have habsRe : |z.re| = α * |a.re| + τ * |b.re| := by
    rcases hsame_z with ⟨hz, ha, hb⟩ | ⟨hz, ha, hb⟩
    · rw [abs_of_nonpos hz, abs_of_nonpos ha, abs_of_nonpos hb, hre]
      ring
    · rw [abs_of_nonneg hz, abs_of_nonneg ha, abs_of_nonneg hb, hre]
  have habsOrient (u : ℂ) : |lowOrientedImag upper u| = |u.im| := by
    cases upper <;> simp [lowOrientedImag, abs_neg]
  have htri : |lowOrientedImag upper z| ≤
      α * |lowOrientedImag upper a| + τ * |lowOrientedImag upper b| := by
    rw [horient]
    calc |α * lowOrientedImag upper a + τ * lowOrientedImag upper b|
        ≤ |α * lowOrientedImag upper a| + |τ * lowOrientedImag upper b| := abs_add_le _ _
      _ = α * |lowOrientedImag upper a| + τ * |lowOrientedImag upper b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hτ]
  have hweightedLow :
      α * (2 * |a.im|) + τ * (2 * |b.im|) <
        α * (G.factor * R - |a.re|) + τ * (G.factor * R - |b.re|) := by
    have ha' := mul_le_mul_of_nonneg_left haLow hα
    have hb' := mul_lt_mul_of_pos_left hbLow hτ0
    nlinarith
  have hlow : 2 * |z.im| < G.factor * R - |z.re| := by
    rw [← habsOrient z, habsRe]
    have hright : α * (G.factor * R - |a.re|) +
        τ * (G.factor * R - |b.re|) = G.factor * R -
          (α * |a.re| + τ * |b.re|) := by
      calc α * (G.factor * R - |a.re|) + τ * (G.factor * R - |b.re|)
        = (α + τ) * (G.factor * R) - (α * |a.re| + τ * |b.re|) := by ring
      _ = G.factor * R - (α * |a.re| + τ * |b.re|) := by rw [hsum, one_mul]
    have htri' : 2 * |lowOrientedImag upper z| ≤
        α * (2 * |a.im|) + τ * (2 * |b.im|) := by
      have := mul_le_mul_of_nonneg_left htri (show 0 ≤ (2 : ℝ) by norm_num)
      nlinarith [habsOrient a, habsOrient b]
    rw [← hright]
    nlinarith [htri', hweightedLow]
  have hrange : |z.re| < G.factor * R := by
    have ha' := mul_le_mul_of_nonneg_left haRange hα
    have hb' := mul_lt_mul_of_pos_left hbRange hτ0
    rw [habsRe]
    nlinarith [hsum]
  have hobsWeighted :
      α * (G.obstacle * q - G.tilt * |a.re|) +
        τ * (G.obstacle * q - G.tilt * |b.re|) <
      α * lowOrientedImag upper a + τ * lowOrientedImag upper b := by
    have ha' := mul_le_mul_of_nonneg_left (le_of_lt haObs) hα
    have hb' := mul_lt_mul_of_pos_left hbObs hτ0
    nlinarith
  have hobs : G.obstacle * q - G.tilt * |z.re| < lowOrientedImag upper z := by
    calc G.obstacle * q - G.tilt * |z.re|
        = G.obstacle * q - G.tilt * (α * |a.re| + τ * |b.re|) := by rw [habsRe]
      _ = α * (G.obstacle * q - G.tilt * |a.re|) +
          τ * (G.obstacle * q - G.tilt * |b.re|) := by
            calc _ = (α + τ) * (G.obstacle * q) -
                (α * (G.tilt * |a.re|) + τ * (G.tilt * |b.re|)) := by ring
              _ = _ := by rw [hsum, one_mul]; ring
      _ < α * lowOrientedImag upper a + τ * lowOrientedImag upper b := hobsWeighted
      _ = lowOrientedImag upper z := horient.symm
  have hslope : |z.im| < G.slope * (G.factor * R - |z.re|) := by
    have hdepth : 0 < G.factor * R - |z.re| := by
      nlinarith [hlow, abs_nonneg z.im]
    have hs := mul_lt_mul_of_pos_right G.slope_large hdepth
    have himsmall : |z.im| < 2 * (G.factor * R - |z.re|) := by linarith [hlow]
    linarith
  have hzrange : -G.factor * R < z.re ∧ z.re < G.factor * R := by
    have hr := abs_lt.mp hrange
    constructor <;> nlinarith [hr.1, hr.2]
  change z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∧
      2 * |z.im| < G.factor * R - |z.re|
  constructor
  · rw [additivePolygon]
    exact ⟨hzrange.1, hzrange.2, hslope, hobs⟩
  · exact hlow

private lemma residualLow_delta_norm (z : ℂ)
    (hslope : 2 * |z.im| ≤ |z.re|) : 8 * ‖z‖ ≤ 9 * |z.re| := by
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have him : |z.im| ≤ |z.re| / 2 := by linarith
  have himsq : z.im ^ 2 ≤ |z.re| ^ 2 / 4 := by
    have hsq := (sq_le_sq₀ (abs_nonneg z.im) (by positivity : 0 ≤ |z.re| / 2)).2 him
    calc z.im ^ 2 = |z.im| ^ 2 := (sq_abs z.im).symm
      _ ≤ (|z.re| / 2) ^ 2 := hsq
      _ = |z.re| ^ 2 / 4 := by ring
  have hsq : (8 * ‖z‖) ^ 2 ≤ (9 * |z.re|) ^ 2 := by
    have hreSq : |z.re| ^ 2 = z.re ^ 2 := sq_abs z.re
    nlinarith [hnorm, himsq, hreSq]
  have hleft : 0 ≤ 8 * ‖z‖ := by positivity
  have hright : 0 ≤ 9 * |z.re| := by positivity
  exact (sq_le_sq₀ hleft hright).1 hsq

/- Proof sketch. Write `F := G.factor * R`, `o := G.obstacle`, `t := G.tilt`, `w = x + i y`;
treat `upper = true` and `ε = -1` (left vertex); `ε = 1` is the reflection `w ↦ -w̄`, and
`upper = false` the conjugation `w ↦ w̄` (both preserve the low region and swap the
inequalities accordingly). Facts: `o q / t < q / 4 < F` (from `o < t / 4`, `4 q < R`,
`8 < G.factor`), and `slope > 2`, so `2 |Im| < F - |Re|` already implies the rhombus condition.
Segments are checked by: the real-part interval, the low-region inequality (convex `|Im|`
against the affine `F - |Re|` on one side of `Re = 0`: check the endpoints), and the obstacle
inequality `o q - t |Re| < Im` (affine on each side of `Re = 0`: check the endpoints).
(A) `x ≤ 0`: the single segment `v → w`, `p = ![v, w, w, w]`. Its points have
`Re ∈ (-F, x]`, `Im = τ y`; low region from `2 |y| < F + x`; obstacle: at `Re = -F` the line is
`o q - t F < 0`, at `w` it is below `y`; for `y < 0` use `τ y ≥ y` and that the line decreases
towards the vertex. Slope `|y| / (F + x) < 1/2`.
(B) `x > 0`: `p = ![v, (0, h), w, w]` with `h := y` if `y > o q`, else `h := o q + x / 4`. Then
`o q < h < F / 2` (`o q < q / 32`, `x < F`) and `|h - y| ≤ x / 2` (if `y ≤ o q`:
`h - y ≤ x / 4 + (o q - y) < x / 4 + t x`). First segment: slope `h / F < 1/2`, above the
rising line (negative at `-F`, `< h` at `0`), low region from `2 h < F`. Second segment:
slope `≤ 1/2`, above the falling line (`h > o q` at `0`, `y > o q - t x` at `x`), low region
at its ends (`2 h < F`, `2 |y| < F - x`).
In all cases `8 ‖Δp‖ ≤ 9 |Re Δp|` follows from slope `≤ 1/2` (`√5 / 2 < 9 / 8`), and the real
part moves away from the vertex. -/
/-- Every point of the low part of the polygon is reached from either vertex by at most three
segments of slope at most `1/2`, moving away from that vertex, whose points after the vertex
lie in the low part. Source: `06-additive.tex:193–213,696–726`. -/
theorem residual_low_paths (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R) (ε : ℝ) (hε : ε = -1 ∨ ε = 1) (w : ℂ)
    (hw : w ∈ residualLowRegion G upper q R) :
    ∃ p : Fin 4 → ℂ, p 0 = ((ε * (G.factor * R) : ℝ) : ℂ) ∧ p 3 = w ∧
      ∀ k : Fin 3,
        (∀ τ ∈ Ioc (0 : ℝ) 1, p k.castSucc + (τ : ℂ) * (p k.succ - p k.castSucc) ∈
          residualLowRegion G upper q R) ∧
        ε * (p k.succ - p k.castSucc).re ≤ 0 ∧
        8 * ‖p k.succ - p k.castSucc‖ ≤ 9 * |(p k.succ - p k.castSucc).re| := by
  let F := G.factor * R
  let O := G.obstacle * q
  have hqpos : 0 < q := by linarith [G.threshold_large, hq]
  have hRpos : 0 < R := by linarith [hR, hqpos]
  have hFpos : 0 < F := by
    dsimp [F]
    exact mul_pos (by linarith [G.factor_large]) hRpos
  have hFgt : 8 * R < F := by
    dsimp [F]
    exact mul_lt_mul_of_pos_right G.factor_large hRpos
  have hobsSmall : G.obstacle < 1 / 32 := by
    nlinarith [G.obstacle_small, G.tilt_small]
  have hOsmall : O < R / 128 := by
    have h1 : G.obstacle * q < (1 / 32 : ℝ) * q :=
      mul_lt_mul_of_pos_right hobsSmall hqpos
    have hqR : q < R / 4 := by linarith
    have h2 : (1 / 32 : ℝ) * q < (1 / 32 : ℝ) * (R / 4) :=
      mul_lt_mul_of_pos_left hqR (by norm_num)
    dsimp [O]
    nlinarith
  have hOF4 : O < F / 4 := by
    have hR_F : R / 128 < F / 4 := by nlinarith [hFgt, hRpos]
    exact hOsmall.trans hR_F
  have hO_tilt_R : G.obstacle * q < G.tilt * R / 16 := by
    have h1 : G.obstacle * q < (G.tilt / 4) * q :=
      mul_lt_mul_of_pos_right G.obstacle_small hqpos
    have hqR : q < R / 4 := by linarith
    have h2 : (G.tilt / 4) * q < (G.tilt / 4) * (R / 4) :=
      mul_lt_mul_of_pos_left hqR (div_pos G.tilt_positive (by norm_num))
    calc G.obstacle * q < (G.tilt / 4) * q := h1
      _ < (G.tilt / 4) * (R / 4) := h2
      _ = G.tilt * R / 16 := by ring
  have hOtiltF : O < G.tilt * F := by
    have h1 := mul_lt_mul_of_pos_left hFgt G.tilt_positive
    dsimp [O, F]
    nlinarith [hO_tilt_R, mul_pos G.tilt_positive hRpos]
  have hOvertex : O - G.tilt * F < 0 := by linarith [hOtiltF]
  have hpolyW := hw.1
  have hlowW := hw.2
  change -G.factor * R < w.re ∧ w.re < G.factor * R ∧
      |w.im| < G.slope * (G.factor * R - |w.re|) ∧
      G.obstacle * q - G.tilt * |w.re| <
        (if upper then w.im else -w.im) at hpolyW
  rcases hpolyW with ⟨hwReLo, hwReHi, hwSlope, hwObs⟩
  have hwLow : 2 * |w.im| < F - |w.re| := by simpa [F] using hlowW
  have hwRange : |w.re| < F := by
    rw [abs_lt]
    constructor <;> dsimp [F] <;> nlinarith [hwReLo, hwReHi]
  let yw := lowOrientedImag upper w
  have hwObs' : O - G.tilt * |w.re| < yw := by
    simpa [O, yw, lowOrientedImag] using hwObs
  have hywAbs : |yw| = |w.im| := by
    cases upper <;> simp [yw, lowOrientedImag]
  have hywLe : yw ≤ |w.im| := by
    cases upper
    · simpa [yw, lowOrientedImag] using neg_le_abs w.im
    · simpa [yw, lowOrientedImag] using le_abs_self w.im
  have hεsq : ε * ε = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  have hεabs : |ε| = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  let v : ℂ := ((ε * F : ℝ) : ℂ)
  have hvRe : v.re = ε * F := by simp [v]
  have hvIm : v.im = 0 := by simp [v]
  have hvAbs : |v.re| = F := by
    rw [hvRe, abs_mul, hεabs, abs_of_pos hFpos, one_mul]
  have hvLow : 2 * |v.im| ≤ F - |v.re| := by rw [hvIm, hvAbs]; norm_num
  have hvRange : |v.re| ≤ F := by rw [hvAbs]
  have hvObs : O - G.tilt * |v.re| < lowOrientedImag upper v := by
    rw [hvAbs]
    have hvY : lowOrientedImag upper v = 0 := by
      cases upper <;> simp [lowOrientedImag, v]
    rw [hvY]
    exact hOvertex
  have hepsx_abs : |ε * w.re| = |w.re| := by
    rw [abs_mul, hεabs, one_mul]
  by_cases hdir : 0 ≤ ε * w.re
  · have hepsx : ε * w.re = |w.re| := by
      calc ε * w.re = |ε * w.re| := (abs_of_nonneg hdir).symm
        _ = |w.re| := hepsx_abs
    have hside_vw : (v.re ≤ 0 ∧ w.re ≤ 0) ∨ (0 ≤ v.re ∧ 0 ≤ w.re) := by
      rcases hε with he | he
      · left
        constructor
        · rw [hvRe, he]
          nlinarith [hFpos]
        · rw [he] at hdir
          have : w.re ≤ 0 := by nlinarith [hdir]
          exact this
      · right
        constructor
        · rw [hvRe, he]
          nlinarith [hFpos]
        · rw [he] at hdir
          have : 0 ≤ w.re := by nlinarith [hdir]
          exact this
    have hvertexProd : ε * (w.re - ε * F) = |w.re| - F := by
      calc ε * (w.re - ε * F) = ε * w.re - (ε * ε) * F := by ring
        _ = |w.re| - F := by rw [hepsx, hεsq, one_mul]
    have hvwRe : |(w - v).re| = F - |w.re| := by
      have hcoord : (w - v).re = w.re - ε * F := by simp [Complex.sub_re, hvRe]
      rw [hcoord]
      have hmulAbs : |ε * (w.re - ε * F)| = |w.re - ε * F| := by
        rw [abs_mul, hεabs, one_mul]
      calc |w.re - ε * F| = |ε * (w.re - ε * F)| := hmulAbs.symm
        _ = |(|w.re| - F)| := by rw [hvertexProd]
        _ = -(|w.re| - F) :=
          abs_of_nonpos (sub_nonpos.mpr (le_of_lt hwRange))
        _ = F - |w.re| := by ring
    have hvwMove : ε * (w - v).re ≤ 0 := by
      rw [Complex.sub_re, hvRe]
      rw [show ε * (w.re - ε * F) = |w.re| - F from hvertexProd]
      linarith [hwRange]
    have hvwSlope : 2 * |(w - v).im| ≤ |(w - v).re| := by
      rw [Complex.sub_im, hvIm, sub_zero, hvwRe]
      linarith [hwLow]
    have hvwNorm : 8 * ‖w - v‖ ≤ 9 * |(w - v).re| :=
      residualLow_delta_norm (w - v) hvwSlope
    use ![v, w, w, w]
    refine ⟨by simp [v, F], by simp, ?_⟩
    intro k
    fin_cases k
    · dsimp
      refine ⟨?_, hvwMove, hvwNorm⟩
      intro τ hτ
      exact residualLow_segment_mem G upper q R v w τ hτ.1 hτ.2 hside_vw
        hvLow hwLow hvRange hwRange hvObs hwObs'
    · dsimp
      refine ⟨?_, ?_, ?_⟩
      · intro τ hτ
        have hseg : w + (τ : ℂ) * (w - w) = w := by ring
        rw [hseg]
        exact hw
      · simp
      · simp
    · dsimp
      refine ⟨?_, ?_, ?_⟩
      · intro τ hτ
        have hseg : w + (τ : ℂ) * (w - w) = w := by ring
        rw [hseg]
        exact hw
      · simp
      · simp
  · have hcross : ε * w.re < 0 := lt_of_not_ge hdir
    have hwNe : w.re ≠ 0 := by
      intro hz
      rw [hz] at hcross
      simp at hcross
    have hwAbsPos : 0 < |w.re| := abs_pos.mpr hwNe
    let hbridge := if O < yw then yw else O + |w.re| / 4
    have hbridgeObs : O < hbridge := by
      by_cases hY : O < yw
      · simpa [hbridge, hY] using hY
      · have hyO : yw ≤ O := le_of_not_gt hY
        simpa [hbridge, hY] using (lt_add_of_pos_right O (div_pos hwAbsPos (by norm_num : (0:ℝ)<4)))
    have hbridge_lt : hbridge < F / 2 := by
      by_cases hY : O < yw
      · have hYsmall : 2 * yw < F := by
          have : 2 * yw ≤ 2 * |w.im| := mul_le_mul_of_nonneg_left hywLe (by norm_num)
          linarith [hwLow]
        simpa [hbridge, hY] using (show yw < F / 2 by linarith)
      · have hdlt : |w.re| < F := hwRange
        simp only [hbridge, if_neg hY]
        nlinarith [hOF4, hdlt]
    have hbridgePos : 0 < hbridge := lt_trans (mul_pos G.obstacle_positive hqpos) hbridgeObs
    have hbridgeLow : 2 * |hbridge| < F := by
      rw [abs_of_pos hbridgePos]
      linarith [hbridge_lt]
    have hbridgeDiff : 2 * |yw - hbridge| ≤ |w.re| := by
      by_cases hY : O < yw
      · simp [hbridge, hY]
      · have hyO : yw ≤ O := le_of_not_gt hY
        have hgap : O - yw < G.tilt * |w.re| := by linarith [hwObs']
        have hgap' : O + |w.re| / 4 - yw < (3 / 8 : ℝ) * |w.re| := by
          nlinarith [hgap, G.tilt_small]
        have hnonneg : yw - (O + |w.re| / 4) ≤ 0 := by
          have : 0 ≤ |w.re| / 4 := by positivity
          linarith
        rw [show |yw - hbridge| = hbridge - yw by
          rw [abs_of_nonpos]
          · simp only [hbridge, if_neg hY]
            ring
          · simpa [hbridge, hY] using hnonneg]
        simp only [hbridge, if_neg hY]
        nlinarith [hgap']
    let c : ℂ := ⟨0, if upper then hbridge else -hbridge⟩
    have hcRe : c.re = 0 := by simp [c]
    have hcY : lowOrientedImag upper c = hbridge := by
      cases upper <;> simp [c, lowOrientedImag]
    have hcAbsIm : |c.im| = hbridge := by
      cases upper <;> simp [c, abs_of_pos hbridgePos]
    have hcLow : 2 * |c.im| < F - |c.re| := by
      rw [hcAbsIm, hcRe, abs_zero, sub_zero]
      simpa [abs_of_pos hbridgePos] using hbridgeLow
    have hcRange : |c.re| ≤ F := by rw [hcRe, abs_zero]; positivity
    have hcRangeLt : |c.re| < F := by rw [hcRe, abs_zero]; exact hFpos
    have hcObs : O - G.tilt * |c.re| < lowOrientedImag upper c := by
      rw [hcRe, abs_zero, mul_zero, sub_zero, hcY]
      exact hbridgeObs
    have hside_vc : (v.re ≤ 0 ∧ c.re ≤ 0) ∨ (0 ≤ v.re ∧ 0 ≤ c.re) := by
      rcases hε with he | he
      · left
        constructor
        · rw [hvRe, he]
          nlinarith [hFpos]
        · rw [hcRe]
      · right
        constructor
        · rw [hvRe, he]
          nlinarith [hFpos]
        · rw [hcRe]
    have hside_cw : (c.re ≤ 0 ∧ w.re ≤ 0) ∨ (0 ≤ c.re ∧ 0 ≤ w.re) := by
      rcases hε with he | he
      · right
        constructor
        · rw [hcRe]
        · have : -w.re < 0 := by nlinarith [hcross]
          linarith
      · left
        constructor
        · rw [hcRe]
        · have : w.re < 0 := by nlinarith [hcross]
          linarith
    have hvcRe : |(c - v).re| = F := by
      rw [Complex.sub_re, hcRe, hvRe, zero_sub, abs_neg, abs_mul, hεabs,
        abs_of_pos hFpos, one_mul]
    have hvcIm : |(c - v).im| = hbridge := by
      rw [Complex.sub_im, hvIm, sub_zero, hcAbsIm]
    have hvcMove : ε * (c - v).re ≤ 0 := by
      rw [Complex.sub_re, hcRe, hvRe]
      have hcalc : ε * (0 - ε * F) = -F := by
        calc ε * (0 - ε * F) = -(ε * ε) * F := by ring
          _ = -F := by rw [hεsq]; ring
      rw [hcalc]
      linarith [hFpos]
    have hvcSlope : 2 * |(c - v).im| ≤ |(c - v).re| := by
      rw [hvcIm, hvcRe]
      linarith [hbridgeLow]
    have hvcNorm : 8 * ‖c - v‖ ≤ 9 * |(c - v).re| :=
      residualLow_delta_norm (c - v) hvcSlope
    have hcwIm : |(w - c).im| = |yw - hbridge| := by
      have hcoord : (w - c).im = if upper then yw - hbridge else -(yw - hbridge) := by
        cases upper <;> simp [c, yw, lowOrientedImag, Complex.sub_im] <;> ring
      rw [hcoord]
      cases upper
      · simpa using abs_sub_comm hbridge yw
      · rfl
    have hcwRe : |(w - c).re| = |w.re| := by
      rw [Complex.sub_re, hcRe, sub_zero]
    have hcwSlope : 2 * |(w - c).im| ≤ |(w - c).re| := by
      rw [hcwIm, hcwRe]
      exact hbridgeDiff
    have hcwMove : ε * (w - c).re ≤ 0 := by
      rw [Complex.sub_re, hcRe, sub_zero]
      exact le_of_lt hcross
    have hcwNorm : 8 * ‖w - c‖ ≤ 9 * |(w - c).re| :=
      residualLow_delta_norm (w - c) hcwSlope
    use ![v, c, w, w]
    refine ⟨by simp [v, F], by simp, ?_⟩
    intro k
    fin_cases k
    · dsimp
      refine ⟨?_, hvcMove, hvcNorm⟩
      intro τ hτ
      exact residualLow_segment_mem G upper q R v c τ hτ.1 hτ.2 hside_vc
        hvLow hcLow hvRange hcRangeLt hvObs hcObs
    · dsimp
      refine ⟨?_, hcwMove, hcwNorm⟩
      intro τ hτ
      exact residualLow_segment_mem G upper q R c w τ hτ.1 hτ.2 hside_cw
        (le_of_lt hcLow) hwLow hcRange hwRange hcObs hwObs'
    · dsimp
      refine ⟨?_, ?_, ?_⟩
      · intro τ hτ
        have hseg : w + (τ : ℂ) * (w - w) = w := by ring
        rw [hseg]
        exact hw
      · simp
      · simp

end Hilbert16.AdditiveB
