import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Size and motion of the late small arguments of the geometric presentation
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- `‖e^w - 1‖ ≤ 2 ‖w‖ e^{‖w‖}` for every complex number `w`. -/
private theorem norm_exp_sub_one_le_mul_exp_local (w : ℂ) :
    ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ * Real.exp ‖w‖ := by
  rcases le_total ‖w‖ 1 with hw | hw
  · have h1 : ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := Complex.norm_exp_sub_one_le hw
    have h2 : 1 ≤ Real.exp ‖w‖ := Real.one_le_exp (norm_nonneg w)
    have h3 : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith [mul_nonneg h3 (sub_nonneg.mpr h2)]
  · have hre : w.re ≤ ‖w‖ := (le_abs_self _).trans (Complex.abs_re_le_norm w)
    have h1 : ‖Complex.exp w - 1‖ ≤ ‖Complex.exp w‖ + 1 := by
      have h := norm_sub_le (Complex.exp w) 1
      rwa [norm_one] at h
    have h2 : ‖Complex.exp w‖ = Real.exp w.re := Complex.norm_exp w
    have h3 : Real.exp w.re ≤ Real.exp ‖w‖ := Real.exp_le_exp.mpr hre
    have h4 : 1 ≤ Real.exp ‖w‖ := Real.one_le_exp (norm_nonneg w)
    have h5 : 0 ≤ (‖w‖ - 1) * Real.exp ‖w‖ := mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- `‖e^U - e^V‖ ≤ ‖e^V‖ · 2 r e^r` whenever `‖U - V‖ ≤ r`. -/
private theorem norm_exp_sub_exp_le_of_norm_sub_le_local {U V : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖U - V‖ ≤ r) :
    ‖Complex.exp U - Complex.exp V‖ ≤ ‖Complex.exp V‖ * (2 * r * Real.exp r) := by
  have hU : Complex.exp U = Complex.exp V * Complex.exp (U - V) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hfac : Complex.exp U - Complex.exp V = Complex.exp V * (Complex.exp (U - V) - 1) := by
    rw [hU]
    ring
  rw [hfac, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h2 : 2 * ‖U - V‖ * Real.exp ‖U - V‖ ≤ 2 * r * Real.exp r :=
    mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) (Real.exp_le_exp.mpr h)
      (Real.exp_pos _).le (by linarith)
  exact (norm_exp_sub_one_le_mul_exp_local (U - V)).trans h2

/-- A shift monomial from node `j` on has modulus at most `exp (|μ|₁ s)` when the real parts of
the scales from node `j` on are at most `s` in modulus. -/
private theorem norm_shiftFrom_le_local (E : FlagChartExtension D) (j : ℕ) (μ : Space m)
    (x : ComplexSpace (n + k)) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ l : Fin m, j ≤ l.val → |(flagScales E x l).re| ≤ s) :
    ‖flagShiftFrom E j μ x‖ ≤ Real.exp ((∑ l, |μ l|) * s) := by
  have hnormArg :
      (-(∑ l : Fin m, if j ≤ l.val then (μ l : ℂ) * flagScales E x l else 0)).re =
        ∑ l : Fin m, if j ≤ l.val then -μ l * (flagScales E x l).re else 0 := by
    rw [Complex.neg_re, Complex.re_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hj : j ≤ l.val
    · simp only [hj, ↓reduceIte, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      ring
    · simp [hj]
  have hnorm : ‖flagShiftFrom E j μ x‖ =
      Real.exp (∑ l : Fin m, if j ≤ l.val then -μ l * (flagScales E x l).re else 0) := by
    unfold flagShiftFrom
    rw [Complex.norm_exp, hnormArg]
  have hsum : (∑ l : Fin m, if j ≤ l.val then -μ l * (flagScales E x l).re else 0) ≤
      ∑ l : Fin m, |μ l| * s := by
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hj : j ≤ l.val
    · simp only [hj, ↓reduceIte]
      calc
        -μ l * (flagScales E x l).re ≤ |μ l * (flagScales E x l).re| := by
          nlinarith [neg_le_abs (μ l * (flagScales E x l).re)]
        _ = |μ l| * |(flagScales E x l).re| := abs_mul _ _
        _ ≤ |μ l| * s := mul_le_mul_of_nonneg_left (hs l hj) (abs_nonneg _)
    · simp only [hj, ↓reduceIte]
      positivity
  rw [hnorm]
  apply Real.exp_le_exp.mpr
  calc
    (∑ l : Fin m, if j ≤ l.val then -μ l * (flagScales E x l).re else 0) ≤
        ∑ l : Fin m, |μ l| * s := hsum
    _ = (∑ l : Fin m, |μ l|) * s := by rw [Finset.sum_mul]

/-- The shift monomial from node `0` equals the one from node `j` when the exponent vanishes
before node `j`. -/
private theorem flagShiftFrom_zero_eq_local (E : FlagChartExtension D) (j : ℕ) (μ : Space m)
    (h : ∀ l : Fin m, l.val < j → μ l = 0) (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 μ x = flagShiftFrom E j μ x := by
  classical
  unfold flagShiftFrom
  have hsum : (∑ l : Fin m, if 0 ≤ l.val then (μ l : ℂ) * flagScales E x l else 0) =
      ∑ l : Fin m, if j ≤ l.val then (μ l : ℂ) * flagScales E x l else 0 := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l.val < j
    · rw [h l hl]
      simp [not_le.mpr hl]
    · have hge : j ≤ l.val := not_lt.mp hl
      simp [hge]
  rw [hsum]

/-- Motion of the evaluation point of a flag presentation at band `j`: late slots are shift
monomials times factors, early slots vanish. -/
private theorem flagPresentation_motion_local {E : FlagChartExtension D}
    (P : FlagPresentation E) (j : ℕ) {T K₁ s ε : ℝ} (hT : 0 ≤ T) (hK₁ : 0 ≤ K₁)
    (hTt : ∀ t, ∑ l : Fin m, |P.exponent t l| ≤ T)
    (x₀ x : ComplexSpace (n + k)) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hre0 : ∀ l : Fin m, j ≤ l.val → |(flagScales E x₀ l).re| ≤ s)
    (hmove : ∀ l : Fin m, j ≤ l.val → ‖flagScales E x l - flagScales E x₀ l‖ ≤ ε)
    (hfx : ∀ t, ‖P.factor t (complexOrdinaryPart x)‖ ≤ K₁)
    (hfx₀ : ∀ t, ‖P.factor t (complexOrdinaryPart x₀)‖ ≤ K₁)
    (hfmove : ∀ t, ‖P.factor t (complexOrdinaryPart x) -
      P.factor t (complexOrdinaryPart x₀)‖ ≤ ε) :
    (∀ t, ‖(P.pointAt j x₀).1 t‖ ≤ K₁ * Real.exp (T * s)) ∧
    (∀ t, ‖(P.pointAt j x).1 t - (P.pointAt j x₀).1 t‖ ≤
      Real.exp (T * s) * ε * (2 * T * Real.exp T * K₁ + 1)) ∧
    (∀ t, ‖P.shifted j t x‖ ≤ K₁ * Real.exp T * Real.exp (T * s)) := by
  have hpt_early : ∀ (y : ComplexSpace (n + k)) (t : Fin P.count), P.Early j t →
      (P.pointAt j y).1 t = 0 := by
    intro y t ht
    classical
    simp [FlagPresentation.pointAt, ht]
  have hpt_late : ∀ (y : ComplexSpace (n + k)) (t : Fin P.count), ¬ P.Early j t →
      (P.pointAt j y).1 t = P.argument t y := by
    intro y t ht
    classical
    simp [FlagPresentation.pointAt, ht]
  have hlate_eq : ∀ (t : Fin P.count), ¬ P.Early j t → ∀ y : ComplexSpace (n + k),
      P.argument t y = P.shifted j t y := by
    intro t ht y
    have ht' : ¬ flagFirstIndex (P.exponent t) < j := ht
    have hle : j ≤ flagFirstIndex (P.exponent t) := not_lt.mp ht'
    unfold FlagPresentation.argument FlagPresentation.shifted
    rw [flagShiftFrom_zero_eq_local E j (P.exponent t) ?_ y]
    intro l hl
    exact flagFirstIndex_zero_of_lt_local l.isLt (lt_of_lt_of_le hl hle)
  have hRealX : ∀ l : Fin m, j ≤ l.val → |(flagScales E x l).re| ≤ s + 1 := by
    intro l hl
    have hd : |(flagScales E x l - flagScales E x₀ l).re| ≤ ε :=
      (Complex.abs_re_le_norm _).trans (hmove l hl)
    have heq : (flagScales E x l).re =
        (flagScales E x₀ l).re + (flagScales E x l - flagScales E x₀ l).re := by
      rw [Complex.sub_re]
      ring
    rw [heq]
    have h := (abs_add_le _ _).trans (add_le_add (hre0 l hl) hd)
    linarith
  have hexpT : ∀ t, Real.exp ((∑ l : Fin m, |P.exponent t l|) * s) ≤ Real.exp (T * s) :=
    fun t => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hTt t) hs)
  have hF0 : ∀ t, ‖flagShiftFrom E j (P.exponent t) x₀‖ ≤ Real.exp (T * s) := fun t =>
    (norm_shiftFrom_le_local E j (P.exponent t) x₀ hs hre0).trans (hexpT t)
  have hF1 : ∀ t, ‖flagShiftFrom E j (P.exponent t) x‖ ≤ Real.exp T * Real.exp (T * s) := by
    intro t
    refine (norm_shiftFrom_le_local E j (P.exponent t) x (by linarith : (0:ℝ) ≤ s + 1)
      hRealX).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : (∑ l : Fin m, |P.exponent t l|) * (s + 1) ≤ T * s + T := by
      calc (∑ l : Fin m, |P.exponent t l|) * (s + 1)
          = (∑ l : Fin m, |P.exponent t l|) * s + ∑ l : Fin m, |P.exponent t l| := by ring
        _ ≤ T * s + T := add_le_add (mul_le_mul_of_nonneg_right (hTt t) hs) (hTt t)
    linarith
  have hdiff : ∀ μ : Space m, ‖flagShiftFrom E j μ x - flagShiftFrom E j μ x₀‖ ≤
      ‖flagShiftFrom E j μ x₀‖ * (2 * ((∑ l, |μ l|) * ε) * Real.exp ((∑ l, |μ l|) * ε)) := by
    intro μ
    have hsub : (∑ l : Fin m, (if j ≤ l.val then (μ l : ℂ) * flagScales E x l else 0)) -
        (∑ l : Fin m, (if j ≤ l.val then (μ l : ℂ) * flagScales E x₀ l else 0)) =
        ∑ l : Fin m, (if j ≤ l.val then (μ l : ℂ) * (flagScales E x l - flagScales E x₀ l)
          else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _
      split_ifs <;> ring
    have hg : ‖∑ l : Fin m, (if j ≤ l.val then (μ l : ℂ) * (flagScales E x l -
        flagScales E x₀ l) else 0)‖ ≤ (∑ l, |μ l|) * ε := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      split_ifs with hl
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hmove l hl) (abs_nonneg _)
      · rw [norm_zero]
        exact mul_nonneg (abs_nonneg _) hε
    have hUV : ‖-(∑ l : Fin m, (if j ≤ l.val then (μ l : ℂ) * flagScales E x l else 0)) -
        -(∑ l : Fin m, (if j ≤ l.val then (μ l : ℂ) * flagScales E x₀ l else 0))‖ ≤
        (∑ l, |μ l|) * ε := by
      have hneg : -(∑ l : Fin m, (if j ≤ l.val then (μ l : ℂ) * flagScales E x l else 0)) -
          -(∑ l : Fin m, (if j ≤ l.val then (μ l : ℂ) * flagScales E x₀ l else 0)) =
          -∑ l : Fin m, (if j ≤ l.val then (μ l : ℂ) * (flagScales E x l -
            flagScales E x₀ l) else 0) := by
        linear_combination -hsub
      rw [hneg, norm_neg]
      exact hg
    have hr : 0 ≤ (∑ l, |μ l|) * ε :=
      mul_nonneg (Finset.sum_nonneg fun l _ => abs_nonneg _) hε
    unfold flagShiftFrom
    exact norm_exp_sub_exp_le_of_norm_sub_le_local hr hUV
  have hM : ∀ t, 2 * ((∑ l : Fin m, |P.exponent t l|) * ε) *
      Real.exp ((∑ l : Fin m, |P.exponent t l|) * ε) ≤ 2 * (T * ε) * Real.exp T := by
    intro t
    have hSε : (∑ l : Fin m, |P.exponent t l|) * ε ≤ T * ε :=
      mul_le_mul_of_nonneg_right (hTt t) hε
    have hexp1 : Real.exp ((∑ l : Fin m, |P.exponent t l|) * ε) ≤ Real.exp T :=
      Real.exp_le_exp.mpr (hSε.trans (mul_le_of_le_one_right hT hε1))
    have hTε : 0 ≤ T * ε := mul_nonneg hT hε
    exact mul_le_mul (mul_le_mul_of_nonneg_left hSε (by norm_num)) hexp1 (Real.exp_pos _).le
      (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro t
    by_cases ht : P.Early j t
    · rw [hpt_early x₀ t ht, norm_zero]
      exact mul_nonneg hK₁ (Real.exp_pos _).le
    · rw [hpt_late x₀ t ht, hlate_eq t ht x₀]
      unfold FlagPresentation.shifted
      rw [norm_mul]
      calc ‖flagShiftFrom E j (P.exponent t) x₀‖ * ‖P.factor t (complexOrdinaryPart x₀)‖
          ≤ Real.exp (T * s) * K₁ :=
            mul_le_mul (hF0 t) (hfx₀ t) (norm_nonneg _) (Real.exp_pos _).le
        _ = K₁ * Real.exp (T * s) := mul_comm _ _
  · intro t
    have hnn : 0 ≤ 2 * T * Real.exp T * K₁ + 1 := by
      have h0 : 0 ≤ 2 * T * Real.exp T * K₁ :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hT) (Real.exp_pos T).le) hK₁
      linarith
    by_cases ht : P.Early j t
    · rw [hpt_early x t ht, hpt_early x₀ t ht, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hε) hnn
    · rw [hpt_late x t ht, hpt_late x₀ t ht, hlate_eq t ht x, hlate_eq t ht x₀]
      unfold FlagPresentation.shifted
      have hsplit : flagShiftFrom E j (P.exponent t) x * P.factor t (complexOrdinaryPart x) -
          flagShiftFrom E j (P.exponent t) x₀ * P.factor t (complexOrdinaryPart x₀) =
          (flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀) *
              P.factor t (complexOrdinaryPart x) +
            flagShiftFrom E j (P.exponent t) x₀ *
              (P.factor t (complexOrdinaryPart x) - P.factor t (complexOrdinaryPart x₀)) := by
        ring
      rw [hsplit]
      have hM0 : 0 ≤ 2 * (T * ε) * Real.exp T :=
        mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hT hε)) (Real.exp_pos T).le
      have h1 : ‖flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀‖ ≤
          Real.exp (T * s) * (2 * (T * ε) * Real.exp T) :=
        (hdiff (P.exponent t)).trans
          ((mul_le_mul_of_nonneg_left (hM t) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_right (hF0 t) hM0))
      have hA : ‖flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀‖ *
          ‖P.factor t (complexOrdinaryPart x)‖ ≤
          Real.exp (T * s) * (2 * (T * ε) * Real.exp T) * K₁ :=
        mul_le_mul h1 (hfx t) (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le hM0)
      have hB : ‖flagShiftFrom E j (P.exponent t) x₀‖ *
          ‖P.factor t (complexOrdinaryPart x) - P.factor t (complexOrdinaryPart x₀)‖ ≤
          Real.exp (T * s) * ε :=
        mul_le_mul (hF0 t) (hfmove t) (norm_nonneg _) (Real.exp_pos _).le
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      exact (add_le_add hA hB).trans (le_of_eq (by ring))
  · intro t
    unfold FlagPresentation.shifted
    rw [norm_mul]
    exact (mul_le_mul (hF1 t) (hfx t) (norm_nonneg _) (by positivity)).trans
      (le_of_eq (by ring))

/- Proof sketch. Write `P := additiveGeomPresentation hmodel X G`, `E := additiveChartExtension G`,
`ν t := P.exponent t`. A slot `t` that is not early at band `j` (`¬ P.Early j t`:
`j ≤ flagFirstIndex (ν t)`) has `ν t l = 0` for `l < j`, so its argument is
`flagShiftFrom E j (ν t) x * P.factor t (ord x)` (`flagShiftFrom_zero_eq_of_firstIndex_local`,
`PrefixShifts.lean`); early slots are `0` in `P.pointAt j` (`FlagPresentation.pointAt`). By
`Complex.norm_exp` and `Complex.re_sum`, `‖flagShiftFrom E j ν x‖ ≤ exp (∑ l, |ν l| (s + 1))`
since `|Re Z_l x| ≤ s + ε ≤ s + 1` for `j ≤ l`. The factors `additiveGeomFactor hmodel X G t` are
analytic on `additiveGeomOrdDomain X G = ball (complexify b) (2ρ)`
(`analyticOnNhd_additiveGeomFactor`), hence bounded by some `K₁` on the compact
`closedBall (complexify b) (3ρ/2)` (`IsCompact.exists_bound_of_continuousOn`). For the motion use
`‖e^u - e^v‖ ≤ ‖e^v‖ (exp ‖u - v‖ - 1) ≤ ‖e^v‖ · 2 ‖u - v‖` for `‖u - v‖ ≤ 1`, with
`‖u - v‖ ≤ (∑ l, |ν l|) ε`, and split the product. Constants:
`c₁ := ∑ t, ∑ l, |ν t l| + 1`, `κ₁ := (K₁ + 1) (2 c₁ + 1) exp c₁ + 1` (sup norm over slots).
The same bound covers `P.shifted j t x` for every slot. Source: `07-regular.tex:478–509,528–557`. -/
/-- At band `j` the evaluation point of the geometric presentation has small arguments of size
at most `κ₁ exp (c₁ s)` and moves by at most `κ₁ exp (c₁ s) ε` when the scales from node `j` on
move by `ε` and the factors by `ε`, `s` bounding the real parts of those scales; the extracted
power bases are bounded in the same way. Source: `07-regular.tex:478–509,528–557`. -/
theorem additiveGeom_argument_motion (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (j : ℕ) :
    ∃ c₁ κ₁ : ℝ, 0 ≤ c₁ ∧ 1 ≤ κ₁ ∧ ∀ (s ε : ℝ) (x₀ x : ComplexSpace (n + k)),
      0 ≤ s → 0 ≤ ε → ε ≤ 1 →
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      (∀ l : Fin m, j ≤ l.val → |(flagScales (additiveChartExtension G) x₀ l).re| ≤ s) →
      (∀ l : Fin m, j ≤ l.val → ‖flagScales (additiveChartExtension G) x l -
        flagScales (additiveChartExtension G) x₀ l‖ ≤ ε) →
      (∀ t, ‖additiveGeomFactor hmodel X G t (complexOrdinaryPart x) -
        additiveGeomFactor hmodel X G t (complexOrdinaryPart x₀)‖ ≤ ε) →
      ‖((additiveGeomPresentation hmodel X G).pointAt j x₀).1‖ ≤ κ₁ * Real.exp (c₁ * s) ∧
      ‖((additiveGeomPresentation hmodel X G).pointAt j x).1 -
          ((additiveGeomPresentation hmodel X G).pointAt j x₀).1‖ ≤
        κ₁ * Real.exp (c₁ * s) * ε ∧
      ∀ t, ‖(additiveGeomPresentation hmodel X G).shifted j t x‖ ≤ κ₁ * Real.exp (c₁ * s) := by
  have hρ : 0 < additiveOrdRadius X G := additiveOrdRadius_pos X G
  have hcpt : IsCompact (Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)) :=
    isCompact_closedBall _ _
  have hsub : Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆
      additiveGeomOrdDomain X G := by
    intro w hw
    rw [Metric.mem_closedBall] at hw
    unfold additiveGeomOrdDomain
    rw [Metric.mem_ball]
    linarith
  -- uniform bound of the factors on the closed ball of radius `3ρ/2`, by compactness
  have hbd : ∀ t : Fin (5 + 6 * m), ∃ C : ℝ, ∀ w ∈ Metric.closedBall (complexify b)
      (3 / 2 * additiveOrdRadius X G), ‖additiveGeomFactor hmodel X G t w‖ ≤ C := fun t =>
    hcpt.exists_bound_of_continuousOn
      ((analyticOnNhd_additiveGeomFactor hmodel X G t).continuousOn.mono hsub)
  choose C hC using hbd
  obtain ⟨K₁, hK₁, hfacK⟩ : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ t : Fin (5 + 6 * m),
      ∀ w ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G),
        ‖additiveGeomFactor hmodel X G t w‖ ≤ K₁ :=
    ⟨∑ t, |C t|, Finset.sum_nonneg fun t _ => abs_nonneg _, fun t w hw =>
      (hC t w hw).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun u => |C u|) (fun u _ => abs_nonneg _)
          (Finset.mem_univ t)))⟩
  -- total size of the exponents of the geometric presentation
  obtain ⟨T, hT, hTt⟩ : ∃ T : ℝ, 0 ≤ T ∧ ∀ t : Fin (5 + 6 * m),
      ∑ l : Fin m, |additiveGeomExponent hmodel X G t l| ≤ T :=
    ⟨∑ t : Fin (5 + 6 * m), ∑ l : Fin m, |additiveGeomExponent hmodel X G t l|,
      Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun l _ => abs_nonneg _,
      fun t => Finset.single_le_sum
        (f := fun u : Fin (5 + 6 * m) => ∑ l : Fin m, |additiveGeomExponent hmodel X G u l|)
        (fun u _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ t)⟩
  have hexpT1 : 1 ≤ Real.exp T := Real.one_le_exp hT
  have hX : 0 ≤ 2 * T * Real.exp T * K₁ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hT) (Real.exp_pos T).le) hK₁
  have hY : 0 ≤ K₁ * Real.exp T := mul_nonneg hK₁ (Real.exp_pos T).le
  have hKle : K₁ ≤ K₁ * Real.exp T := le_mul_of_one_le_right hK₁ hexpT1
  refine ⟨T, 2 * T * Real.exp T * K₁ + K₁ * Real.exp T + 1, hT, by linarith, ?_⟩
  intro s ε x₀ x hs hε hε1 hx₀ hx hre0 hmove hfmove
  have hκ0 : 0 ≤ Real.exp (T * s) := (Real.exp_pos _).le
  obtain ⟨h0, hmot, hsh⟩ := flagPresentation_motion_local (additiveGeomPresentation hmodel X G) j
    hT hK₁ hTt x₀ x hs hε hε1 hre0 hmove (fun t => hfacK t _ (Metric.ball_subset_closedBall hx))
    (fun t => hfacK t _ (Metric.ball_subset_closedBall hx₀)) hfmove
  refine ⟨?_, ?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) hκ0)).mpr fun t => ?_
    refine (h0 t).trans (mul_le_mul_of_nonneg_right ?_ hκ0)
    linarith
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (by linarith) hκ0) hε)).mpr
      fun t => ?_
    refine (hmot t).trans ?_
    have hk : 2 * T * Real.exp T * K₁ + 1 ≤ 2 * T * Real.exp T * K₁ + K₁ * Real.exp T + 1 := by
      linarith
    calc Real.exp (T * s) * ε * (2 * T * Real.exp T * K₁ + 1)
        ≤ Real.exp (T * s) * ε * (2 * T * Real.exp T * K₁ + K₁ * Real.exp T + 1) :=
          mul_le_mul_of_nonneg_left hk (mul_nonneg hκ0 hε)
      _ = (2 * T * Real.exp T * K₁ + K₁ * Real.exp T + 1) * Real.exp (T * s) * ε := by ring
  · intro t
    refine (hsh t).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hκ0

end Hilbert16.AdditiveA
