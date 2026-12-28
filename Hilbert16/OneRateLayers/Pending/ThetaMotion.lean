import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ShiftBound
/-!
# Motion of the clock correction at the evaluation point
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S} {E : FlagChartExtension D}

/- Proof sketch. (The clock term of `Θ` in `layerTheta` is `o · y₂`, 07-regular.tex:436–445.) `Θ (pointAt j x) = ∑ l, ρ_l y_{3+l}(x) + o(x) y₂(x)` (`layerTheta`, `FlagPresentation.pointAt`), `o := Y.clock.value ∘ complexOrdinaryPart`, early slots contributing `0` at both points. For a late slot `t` (any index, including `h₀ = y₂` when it is late) with `ν := layerExponent A t`: `argument = shifted` (`FlagPresentation.argument_eq_shifted`), `shifted j t x = flagShiftFrom E j ν x * f_t x`, `flagShiftFrom E j ν x = flagShiftFrom E j ν x₀ * exp w` with `w := -∑_{l ≥ j} ν_l (Z_l x - Z_l x₀)` (`Complex.exp_add`), `‖w‖ ≤ |ν|₁ ε`; `‖flagShiftFrom E j ν x₀‖ ≤ exp (|ν|₁ s)` (`norm_flagShiftFrom_le`); `‖exp w - 1‖ ≤ 2 ‖w‖` for `‖w‖ ≤ 1` (`Complex.norm_exp_sub_one_le`). So `‖Δ y_t‖ ≤ exp (|ν|₁ s) (2 |ν|₁ ε K₁ + ε)` and `‖y_t x‖ ≤ exp (|ν|₁ (s + 1)) K₁`. The `h₀` term: `‖o(x) y₂(x) - o(x₀) y₂(x₀)‖ ≤ ‖Δo‖ ‖y₂ x‖ + ‖o x₀‖ ‖Δ y₂‖`. Take `c₁ := ∑ t, ∑ l, |layerExponent A t l| + 1` and `T := (∑ l, |layerRatioCoeff A l|) (2 c₁ |K₁| + 1) + (|K₀| + 1)(2 c₁ |K₁| + 1) + (|K₁| + 1)`, `κ₁ := 8 T + c₁ + 1`. The clock part `o y₂` moves by at most `e^{c₁ s} ε ((|K₀| + 1)(2 c₁ |K₁| + 1) + |K₁| + 1)`, so `‖ΔΘ‖ ≤ e^{c₁ s} ε T ≤ T / κ₁ ≤ 1/8` by `ε κ₁ e^{c₁ s} ≤ 1`. -/

private theorem flagFirstIndex_eq_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex ν = Nat.find h := by
  classical
  simp only [flagFirstIndex]
  exact dif_pos h

private theorem flagFirstIndex_zero_of_lt {m : ℕ} {ν : Space m} {l : ℕ} (hl : l < m)
    (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [flagFirstIndex_eq_of_exists hex] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

/-- A shift monomial does not see the band `j` when its exponent vanishes before `j`. -/
private theorem flagShiftFrom_of_le_first (E : FlagChartExtension D)
    (ν : Space m) (j : ℕ) (x : ComplexSpace (n + k)) (hj : j ≤ flagFirstIndex ν) :
    flagShiftFrom E 0 ν x = flagShiftFrom E j ν x := by
  have hzero : ∀ l : Fin m, l.val < j → ν l = 0 := fun l hl => by
    exact flagFirstIndex_zero_of_lt l.isLt (lt_of_lt_of_le hl hj)
  have hsum : (∑ l : Fin m, if 0 ≤ l.val then ((ν l : ℂ) * flagScales E x l) else (0 : ℂ))
      = (∑ l : Fin m, if j ≤ l.val then ((ν l : ℂ) * flagScales E x l) else (0 : ℂ)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hle : j ≤ l.val
    · rw [if_pos (Nat.zero_le l.val), if_pos hle]
    · rw [if_pos (Nat.zero_le l.val), hzero l (Nat.lt_of_not_ge hle), Complex.ofReal_zero,
        zero_mul, if_neg hle]
  simp only [flagShiftFrom]
  rw [hsum]

/-- The shift monomial at `x` is the shift monomial at `x₀` times the exponential of
the scaled displacement of the scales from node `j` on. -/
private theorem flagShiftFrom_mul_exp (E : FlagChartExtension D)
    (ν : Space m) (j : ℕ) (x₀ x : ComplexSpace (n + k)) :
    flagShiftFrom E j ν x = flagShiftFrom E j ν x₀ * Complex.exp
      (-(∑ l : Fin m, if j ≤ l.val then ((ν l : ℂ) * (flagScales E x l - flagScales E x₀ l)) else (0 : ℂ))) := by
  have hsum : ((∑ l : Fin m, if j ≤ l.val then ((ν l : ℂ) * flagScales E x l) else (0 : ℂ)) : ℂ)
      = (∑ l : Fin m, if j ≤ l.val then ((ν l : ℂ) * flagScales E x₀ l) else (0 : ℂ)) +
        (∑ l : Fin m, if j ≤ l.val then ((ν l : ℂ) * (flagScales E x l - flagScales E x₀ l)) else (0 : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hle : j ≤ l.val
    · simp only [if_pos hle]
      rw [mul_sub]
      ring
    · simp only [if_neg hle]
      ring
  simp only [flagShiftFrom]
  rw [hsum, neg_add, ← Complex.exp_add]

/-- The modulus of a shift monomial is at most `exp (|ν|₁ s)` when the real parts
of the scales from node `j` on are bounded by `s`. -/
private theorem norm_flagShiftFrom_le' (E : FlagChartExtension D)
    (j : ℕ) (ν : Space m) (x : ComplexSpace (n + k)) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ l : Fin m, j ≤ l.val → |(flagScales E x l).re| ≤ s) :
    ‖flagShiftFrom E j ν x‖ ≤ Real.exp ((∑ l : Fin m, |ν l|) * s) := by
  have hterm : ∀ l : Fin m,
      ‖Complex.exp (-(if j ≤ l.val then ((ν l : ℂ) * flagScales E x l) else (0 : ℂ)))‖
        ≤ Real.exp (|ν l| * s) := by
    intro l
    rw [Complex.norm_exp, Complex.neg_re]
    refine Real.exp_le_exp.mpr ?_
    by_cases hle : j ≤ l.val
    · have hre : ((if j ≤ l.val then ((ν l : ℂ) * flagScales E x l) else (0 : ℂ)) : ℂ).re
          = ν l * (flagScales E x l).re := by
        rw [if_pos hle, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre]
      have hab : |ν l * (flagScales E x l).re| ≤ |ν l| * s := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hs l hle) (abs_nonneg (ν l))
      linarith [(abs_le.mp hab).1]
    · rw [if_neg hle, Complex.zero_re]
      linarith [mul_nonneg (abs_nonneg (ν l)) hs0]
  calc ‖flagShiftFrom E j ν x‖
      = ‖Complex.exp (-(∑ l : Fin m, if j ≤ l.val then ((ν l : ℂ) * flagScales E x l) else (0 : ℂ)))‖ := rfl
    _ = ∏ l : Fin m, ‖Complex.exp (-(if j ≤ l.val then ((ν l : ℂ) * flagScales E x l) else (0 : ℂ)))‖ := by
        rw [← Finset.sum_neg_distrib, Complex.exp_sum, norm_prod]
    _ ≤ ∏ l : Fin m, Real.exp (|ν l| * s) :=
        Finset.prod_le_prod₀ (fun l _ => norm_nonneg _) (fun l _ => hterm l)
    _ = Real.exp (∑ l : Fin m, |ν l| * s) := (Real.exp_sum _ _).symm
    _ = Real.exp ((∑ l : Fin m, |ν l|) * s) := by rw [Finset.sum_mul]

/-- At an extracted argument the evaluation point is zero. -/
private theorem pointAt_fst_of_early (P : FlagPresentation E) (j : ℕ) (t : Fin P.count)
    (x : ComplexSpace (n + k)) (h : P.Early j t) : (P.pointAt j x).1 t = 0 := by
  classical
  rw [show (P.pointAt j x).1 t = (if P.Early j t then 0 else P.argument t x) from rfl,
    if_pos h]

/-- At a later argument the evaluation point is its actual value. -/
private theorem pointAt_fst_of_late (P : FlagPresentation E) (j : ℕ) (t : Fin P.count)
    (x : ComplexSpace (n + k)) (h : ¬ P.Early j t) :
    (P.pointAt j x).1 t = P.argument t x := by
  classical
  rw [show (P.pointAt j x).1 t = (if P.Early j t then 0 else P.argument t x) from rfl,
    if_neg h]

/-- A later argument is its shifted base at the band. -/
private theorem argument_eq_shifted_of_late (P : FlagPresentation E) (j : ℕ) (t : Fin P.count)
    (x : ComplexSpace (n + k)) (h : ¬ P.Early j t) :
    P.argument t x = P.shifted j t x := by
  have hj : j ≤ flagFirstIndex (P.exponent t) := not_lt.mp h
  have harg : P.argument t x =
      flagShiftFrom E 0 (P.exponent t) x * P.factor t (complexOrdinaryPart x) := rfl
  have hsh : P.shifted j t x =
      flagShiftFrom E j (P.exponent t) x * P.factor t (complexOrdinaryPart x) := rfl
  rw [harg, hsh, flagShiftFrom_of_le_first E (P.exponent t) j x hj]

/-- The difference of the clock correction at two evaluation points is the sum of
the ratio terms plus the difference of the `h₀` terms. -/
private theorem layerTheta_sub {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (y y' : (Fin (m + 3) → ℂ) × ComplexSpace n) :
    layerTheta Y y - layerTheta Y y' =
      (∑ l : Fin m, (layerRatioCoeff A l : ℂ) * (y.1 (layerRatioIndex l) - y'.1 (layerRatioIndex l)))
        + (Y.clock.value y.2 * y.1 2 -
            Y.clock.value y'.2 * y'.1 2) := by
  simp only [layerTheta]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- The scaled factor `S x * f` moves from `S x₀ * f₀` by at most
`exp (c₁ s) ε (2 c₁ K₁ + 1)` when the scales from node `j` on move by `ε` with real
parts at `x₀` bounded by `s`, the factor is bounded by `K₁` at `x`, moves by `ε`, and
`ε κ₁ exp (c₁ s) ≤ 1` with `c₁ ≤ κ₁` bounding `|ν|₁`. -/
private theorem shiftFactor_motion (E : FlagChartExtension D) (j : ℕ) {K₁ c₁ κ₁ : ℝ}
    (hκ₁ : 0 < κ₁) (hc₁κ : c₁ ≤ κ₁) (hc₁ : 0 ≤ c₁)
    (s ε : ℝ) (x₀ x : ComplexSpace (n + k)) (hs0 : 0 ≤ s) (hε0 : 0 ≤ ε)
    (hs : ∀ l : Fin m, j ≤ l.val → |(flagScales E x₀ l).re| ≤ s)
    (hsc : ∀ l : Fin m, j ≤ l.val → ‖flagScales E x l - flagScales E x₀ l‖ ≤ ε)
    (hεκ : ε * κ₁ * Real.exp (c₁ * s) ≤ 1)
    (ν : Space m) (hν : (∑ l : Fin m, |ν l|) ≤ c₁) (f f₀ : ℂ)
    (hf : ‖f‖ ≤ K₁) (hfΔ : ‖f - f₀‖ ≤ ε) (hK₁ : 0 ≤ K₁) :
    ‖flagShiftFrom E j ν x * f - flagShiftFrom E j ν x₀ * f₀‖ ≤
      Real.exp (c₁ * s) * ε * (2 * c₁ * K₁ + 1) := by
  have hone : 1 ≤ Real.exp (c₁ * s) := Real.one_le_exp_iff.mpr (mul_nonneg hc₁ hs0)
  have heκ1 : ε * κ₁ ≤ 1 := by
    have h5 : ε * κ₁ * 1 ≤ ε * κ₁ * Real.exp (c₁ * s) :=
      mul_le_mul_of_nonneg_left hone (mul_nonneg hε0 hκ₁.le)
    simpa using h5.trans hεκ
  have hcε1 : c₁ * ε ≤ 1 := by
    have h2 : c₁ * ε ≤ κ₁ * ε := mul_le_mul_of_nonneg_right hc₁κ hε0
    have h3 : κ₁ * ε ≤ 1 := by rw [mul_comm]; exact heκ1
    linarith [h2, h3]
  have hucε : (∑ l : Fin m, |ν l|) * ε ≤ c₁ * ε := mul_le_mul_of_nonneg_right hν hε0
  have hwce : (∑ l : Fin m, |ν l|) * ε ≤ 1 := le_trans hucε hcε1
  obtain ⟨w, hwdef⟩ : ∃ w : ℂ, w =
      -(∑ l : Fin m, if j ≤ l.val then ((ν l : ℂ) * (flagScales E x l - flagScales E x₀ l)) else (0 : ℂ)) :=
    ⟨_, rfl⟩
  have hwnorm : ‖w‖ ≤ (∑ l : Fin m, |ν l|) * ε := by
    rw [hwdef, norm_neg, Finset.sum_mul]
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hle : j ≤ l.val
    · rw [if_pos hle, norm_mul]
      have hno : ‖((ν l : ℂ) : ℂ)‖ = |ν l| := RCLike.norm_ofReal (ν l)
      rw [hno]
      exact mul_le_mul_of_nonneg_left (hsc l hle) (abs_nonneg _)
    · rw [if_neg hle, norm_zero]
      exact mul_nonneg (abs_nonneg _) hε0
  have hwe1 : ‖w‖ ≤ 1 := le_trans hwnorm hwce
  have hS0 : ‖flagShiftFrom E j ν x₀‖ ≤ Real.exp ((∑ l : Fin m, |ν l|) * s) :=
    norm_flagShiftFrom_le' E j ν x₀ hs0 hs
  have hexp1 : ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := Complex.norm_exp_sub_one_le hwe1
  have hprod : flagShiftFrom E j ν x = flagShiftFrom E j ν x₀ * Complex.exp w := by
    rw [hwdef]; exact flagShiftFrom_mul_exp E ν j x₀ x
  have hsplit : flagShiftFrom E j ν x * f - flagShiftFrom E j ν x₀ * f₀
      = flagShiftFrom E j ν x₀ * (Complex.exp w - 1) * f + flagShiftFrom E j ν x₀ * (f - f₀) := by
    rw [hprod, mul_sub]; ring
  have hE0 : Real.exp ((∑ l : Fin m, |ν l|) * s) ≤ Real.exp (c₁ * s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hν hs0)
  have hcε0 : 0 ≤ 2 * (c₁ * ε) := by nlinarith [mul_nonneg hc₁ hε0]
  have hp1 : ‖flagShiftFrom E j ν x₀‖ * ‖Complex.exp w - 1‖ * ‖f‖
      ≤ Real.exp (c₁ * s) * (2 * (c₁ * ε)) * K₁ := by
    have ha : ‖flagShiftFrom E j ν x₀‖ * ‖Complex.exp w - 1‖
        ≤ Real.exp (c₁ * s) * (2 * (c₁ * ε)) := by
      have h1 : ‖flagShiftFrom E j ν x₀‖ * ‖Complex.exp w - 1‖
          ≤ Real.exp ((∑ l : Fin m, |ν l|) * s) * ‖Complex.exp w - 1‖ :=
        mul_le_mul_of_nonneg_right hS0 (norm_nonneg _)
      have h2 : Real.exp ((∑ l : Fin m, |ν l|) * s) * ‖Complex.exp w - 1‖
          ≤ Real.exp (c₁ * s) * ‖Complex.exp w - 1‖ :=
        mul_le_mul_of_nonneg_right hE0 (norm_nonneg _)
      have h3 : Real.exp (c₁ * s) * ‖Complex.exp w - 1‖
          ≤ Real.exp (c₁ * s) * (2 * (c₁ * ε)) :=
        mul_le_mul_of_nonneg_left (le_trans hexp1 (by linarith [hexp1, hwnorm, hucε]))
          (Real.exp_nonneg _)
      exact le_trans (le_trans h1 h2) h3
    exact le_trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hf
        (mul_nonneg (Real.exp_nonneg _) hcε0))
  have hp2 : ‖flagShiftFrom E j ν x₀‖ * ‖f - f₀‖ ≤ Real.exp (c₁ * s) * ε := by
    have h1 : ‖flagShiftFrom E j ν x₀‖ * ‖f - f₀‖
        ≤ Real.exp ((∑ l : Fin m, |ν l|) * s) * ‖f - f₀‖ :=
      mul_le_mul_of_nonneg_right hS0 (norm_nonneg _)
    have h2 : Real.exp ((∑ l : Fin m, |ν l|) * s) * ‖f - f₀‖
        ≤ Real.exp (c₁ * s) * ‖f - f₀‖ :=
      mul_le_mul_of_nonneg_right hE0 (norm_nonneg _)
    have h3 : Real.exp (c₁ * s) * ‖f - f₀‖ ≤ Real.exp (c₁ * s) * ε :=
      mul_le_mul_of_nonneg_left hfΔ (Real.exp_nonneg _)
    exact le_trans (le_trans h1 h2) h3
  calc ‖flagShiftFrom E j ν x * f - flagShiftFrom E j ν x₀ * f₀‖
      = ‖flagShiftFrom E j ν x₀ * (Complex.exp w - 1) * f + flagShiftFrom E j ν x₀ * (f - f₀)‖ :=
        by rw [hsplit]
    _ ≤ ‖flagShiftFrom E j ν x₀ * (Complex.exp w - 1) * f‖ + ‖flagShiftFrom E j ν x₀ * (f - f₀)‖ :=
        norm_add_le _ _
    _ = ‖flagShiftFrom E j ν x₀‖ * ‖Complex.exp w - 1‖ * ‖f‖ + ‖flagShiftFrom E j ν x₀‖ * ‖f - f₀‖ :=
        by simp only [norm_mul]
    _ ≤ Real.exp (c₁ * s) * (2 * (c₁ * ε)) * K₁ + Real.exp (c₁ * s) * ε := add_le_add hp1 hp2
    _ = Real.exp (c₁ * s) * ε * (2 * c₁ * K₁ + 1) := by ring

/-- The difference of two products `o a - o₀ a₀` is bounded by the moduli of the
factors times the differences of the factors. -/
private theorem norm_mul_sub_mul_le' (o o₀ a a₀ : ℂ) :
    ‖o * a - o₀ * a₀‖ ≤ ‖o‖ * ‖a - a₀‖ + ‖o - o₀‖ * ‖a₀‖ := by
  have h : o * a - o₀ * a₀ = o * (a - a₀) + (o - o₀) * a₀ := by ring
  rw [h]
  calc ‖o * (a - a₀) + (o - o₀) * a₀‖ ≤ ‖o * (a - a₀)‖ + ‖(o - o₀) * a₀‖ := norm_add_le _ _
    _ = ‖o‖ * ‖a - a₀‖ + ‖o - o₀‖ * ‖a₀‖ := by rw [norm_mul, norm_mul]

/-- The clock correction `Θ` at the evaluation point of band `j` moves by at most `1/8` when the scales from node `j` on, the ordinary factors and the clock remainder move by `ε` with `ε κ₁ exp (c₁ s) ≤ 1`, `s` bounding the real parts of those scales. Source: `07-regular.tex:436–447,528–557`. -/
theorem layerTheta_pointAt_motion (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (j : ℕ)
    (K₁ K₀ : ℝ) :
    ∃ c₁ κ₁ : ℝ, 0 ≤ c₁ ∧ 0 < κ₁ ∧ ∀ (s ε : ℝ) (x₀ x : ComplexSpace (n + k)), 0 ≤ s → 0 ≤ ε →
      (∀ l : Fin m, j ≤ l.val → |(flagScales E x₀ l).re| ≤ s) →
      (∀ l : Fin m, j ≤ l.val → ‖flagScales E x l - flagScales E x₀ l‖ ≤ ε) →
      (∀ t, ‖layerFactor Y t (complexOrdinaryPart x)‖ ≤ K₁) →
      (∀ t, ‖layerFactor Y t (complexOrdinaryPart x) - layerFactor Y t (complexOrdinaryPart x₀)‖ ≤ ε) →
      ‖Y.clock.value (complexOrdinaryPart x₀)‖ ≤ K₀ →
      ‖Y.clock.value (complexOrdinaryPart x) - Y.clock.value (complexOrdinaryPart x₀)‖ ≤ ε →
      ε * κ₁ * Real.exp (c₁ * s) ≤ 1 →
      ‖layerTheta Y ((layerPresentation X C word Y 0 0).pointAt j x) -
        layerTheta Y ((layerPresentation X C word Y 0 0).pointAt j x₀)‖ ≤ 1 / 8 := by
  classical
  set P := layerPresentation X C word Y 0 0 with hP
  -- constants: `c₁` bounds the total exponent of every slot, `T` the total motion, `κ₁ = 8T + c₁ + 1`
  set c₁ : ℝ := (∑ t : Fin (m + 3), ∑ l, |layerExponent A t l|) + 1 with hc₁def
  set T : ℝ := (∑ l : Fin m, |layerRatioCoeff A l|) * (2 * c₁ * |K₁| + 1)
      + ((|K₀| + 1) * (2 * c₁ * |K₁| + 1) + (|K₁| + 1)) with hTdef
  set κ₁ : ℝ := 8 * T + c₁ + 1 with hκ₁def
  have hc₁ : 0 ≤ c₁ := by
    rw [hc₁def]
    have h0 : 0 ≤ ∑ t : Fin (m + 3), ∑ l, |layerExponent A t l| :=
      Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun l _ => abs_nonneg _
    linarith
  have hc₁K : 0 ≤ c₁ * |K₁| := mul_nonneg hc₁ (abs_nonneg K₁)
  have hslotb : 0 ≤ 2 * c₁ * |K₁| + 1 := by linarith [hc₁K]
  have hnum : 0 ≤ (|K₀| + 1) * (2 * c₁ * |K₁| + 1) + (|K₁| + 1) :=
    add_nonneg (mul_nonneg (by linarith [abs_nonneg K₀]) hslotb) (by linarith [abs_nonneg K₁])
  have hT : 0 ≤ T := by
    rw [hTdef]
    have h1 : 0 ≤ (∑ l : Fin m, |layerRatioCoeff A l|) * (2 * c₁ * |K₁| + 1) :=
      mul_nonneg (Finset.sum_nonneg fun l _ => abs_nonneg _) hslotb
    linarith [h1, hnum]
  have hκ₁ : 0 < κ₁ := by rw [hκ₁def]; linarith
  refine ⟨c₁, κ₁, hc₁, hκ₁, ?_⟩
  intro s ε x₀ x hs0 hε0 hs hsc hf hfΔ ho₀ hoΔ hεκ
  have hone : 1 ≤ Real.exp (c₁ * s) := Real.one_le_exp_iff.mpr (mul_nonneg hc₁ hs0)
  have hκ1 : 1 ≤ κ₁ := by rw [hκ₁def]; linarith
  have hc₁κ : c₁ ≤ κ₁ := by rw [hκ₁def]; linarith
  have heκ1 : ε * κ₁ ≤ 1 := by
    have h5 : ε * κ₁ * 1 ≤ ε * κ₁ * Real.exp (c₁ * s) :=
      mul_le_mul_of_nonneg_left hone (mul_nonneg hε0 hκ₁.le)
    linarith [h5, hεκ]
  have hε1 : ε ≤ 1 := by
    have h6 : ε * 1 ≤ ε * κ₁ := mul_le_mul_of_nonneg_left hκ1 hε0
    linarith [h6, heκ1]
  have hEε : 0 ≤ Real.exp (c₁ * s) * ε := mul_nonneg (Real.exp_pos _).le hε0
  have hEεκ : Real.exp (c₁ * s) * ε ≤ 1 / κ₁ := by
    rw [le_div_iff₀ hκ₁]
    linarith [hεκ]
  have hsumexp : ∀ t : Fin (m + 3), (∑ l, |layerExponent A t l|) ≤ c₁ := by
    intro t
    have h1 : (∑ l, |layerExponent A t l|) ≤ ∑ t' : Fin (m + 3), ∑ l, |layerExponent A t' l| :=
      Finset.single_le_sum (f := fun t' : Fin (m + 3) => ∑ l, |layerExponent A t' l|)
        (fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ t)
    rw [hc₁def]
    linarith [h1]
  -- each slot of the evaluation point is either zero at both points or the shifted monomial
  have hslot : ∀ t : Fin (m + 3),
      ((P.pointAt j x).1 t = 0 ∧ (P.pointAt j x₀).1 t = 0) ∨
      ((P.pointAt j x).1 t = flagShiftFrom E j (layerExponent A t) x * layerFactor Y t (complexOrdinaryPart x) ∧
        (P.pointAt j x₀).1 t = flagShiftFrom E j (layerExponent A t) x₀ * layerFactor Y t (complexOrdinaryPart x₀)) := by
    intro t
    by_cases hE : flagFirstIndex (layerExponent A t) < j
    · have hE' : P.Early j t := hE
      exact Or.inl ⟨pointAt_fst_of_early (P := P) (j := j) (t := t) (x := x) hE',
        pointAt_fst_of_early (P := P) (j := j) (t := t) (x := x₀) hE'⟩
    · have hE' : ¬ P.Early j t := hE
      have hval : ∀ y : ComplexSpace (n + k),
          (P.pointAt j y).1 t = flagShiftFrom E j (layerExponent A t) y * layerFactor Y t (complexOrdinaryPart y) := by
        intro y
        rw [pointAt_fst_of_late (P := P) (j := j) (t := t) (x := y) hE',
          argument_eq_shifted_of_late (P := P) (j := j) (t := t) (x := y) hE']
        rfl
      exact Or.inr ⟨hval x, hval x₀⟩
  -- per-slot motion
  have hper : ∀ t : Fin (m + 3),
      ‖(P.pointAt j x).1 t - (P.pointAt j x₀).1 t‖ ≤ Real.exp (c₁ * s) * ε * (2 * c₁ * |K₁| + 1) := by
    intro t
    rcases hslot t with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      simp only [sub_zero, norm_zero]
      exact mul_nonneg hEε hslotb
    · rw [h1, h2]
      exact shiftFactor_motion (K₁ := |K₁|) E j hκ₁ hc₁κ hc₁ s ε x₀ x hs0 hε0 hs hsc hεκ
        (layerExponent A t) (hsumexp t) _ _ (le_trans (hf t) (le_abs_self K₁)) (hfΔ t)
        (abs_nonneg K₁)
  -- size of each slot at the base point
  have hper0 : ∀ t : Fin (m + 3),
      ‖(P.pointAt j x₀).1 t‖ ≤ Real.exp (c₁ * s) * (|K₁| + 1) := by
    intro t
    rcases hslot t with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]
      simp only [norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [abs_nonneg K₁])
    · rw [h2, norm_mul]
      have hS : ‖flagShiftFrom E j (layerExponent A t) x₀‖ ≤ Real.exp (c₁ * s) :=
        le_trans (norm_flagShiftFrom_le' E j (layerExponent A t) x₀ hs0 hs)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hsumexp t) hs0))
      have hf0 : ‖layerFactor Y t (complexOrdinaryPart x₀)‖ ≤ |K₁| + 1 := by
        have htri : ‖layerFactor Y t (complexOrdinaryPart x₀)‖ ≤
            ‖layerFactor Y t (complexOrdinaryPart x)‖ +
              ‖layerFactor Y t (complexOrdinaryPart x₀) - layerFactor Y t (complexOrdinaryPart x)‖ := by
          calc ‖layerFactor Y t (complexOrdinaryPart x₀)‖
              = ‖layerFactor Y t (complexOrdinaryPart x) + (layerFactor Y t (complexOrdinaryPart x₀) -
                  layerFactor Y t (complexOrdinaryPart x))‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        rw [norm_sub_rev] at htri
        linarith [hf t, hfΔ t, le_abs_self K₁]
      calc ‖flagShiftFrom E j (layerExponent A t) x₀‖ * ‖layerFactor Y t (complexOrdinaryPart x₀)‖
          ≤ Real.exp (c₁ * s) * ‖layerFactor Y t (complexOrdinaryPart x₀)‖ :=
            mul_le_mul_of_nonneg_right hS (norm_nonneg _)
        _ ≤ Real.exp (c₁ * s) * (|K₁| + 1) :=
            mul_le_mul_of_nonneg_left hf0 (Real.exp_nonneg _)
  -- bound of the ratio part
  have hratio : ‖∑ l : Fin m, (layerRatioCoeff A l : ℂ) *
      ((P.pointAt j x).1 (layerRatioIndex l) - (P.pointAt j x₀).1 (layerRatioIndex l))‖
      ≤ (∑ l : Fin m, |layerRatioCoeff A l|) * (Real.exp (c₁ * s) * ε * (2 * c₁ * |K₁| + 1)) := by
    rw [Finset.sum_mul]
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum fun l _ => ?_
    rw [norm_mul]
    have hno : ‖((layerRatioCoeff A l : ℂ) : ℂ)‖ = |layerRatioCoeff A l| :=
      RCLike.norm_ofReal (layerRatioCoeff A l)
    rw [hno]
    exact mul_le_mul_of_nonneg_left (hper (layerRatioIndex l)) (abs_nonneg _)
  -- bound of the clock part `o · y₂`
  have hclock : ‖Y.clock.value (complexOrdinaryPart x) * (P.pointAt j x).1 (2 : Fin (m + 3)) -
      Y.clock.value (complexOrdinaryPart x₀) * (P.pointAt j x₀).1 (2 : Fin (m + 3))‖
      ≤ (|K₀| + 1) * (Real.exp (c₁ * s) * ε * (2 * c₁ * |K₁| + 1))
          + Real.exp (c₁ * s) * ε * (|K₁| + 1) := by
    set ox := Y.clock.value (complexOrdinaryPart x) with hox
    set ox₀ := Y.clock.value (complexOrdinaryPart x₀) with hox₀
    have hoxn : ‖ox‖ ≤ |K₀| + 1 := by
      have hid : ox = ox₀ + (ox - ox₀) := by ring
      calc ‖ox‖ = ‖ox₀ + (ox - ox₀)‖ := congrArg norm hid
        _ ≤ ‖ox₀‖ + ‖ox - ox₀‖ := norm_add_le _ _
        _ ≤ |K₀| + 1 := by linarith [ho₀, hoΔ, hε1, le_abs_self K₀]
    have hmul := norm_mul_sub_mul_le' ox ox₀ ((P.pointAt j x).1 (2 : Fin (m + 3)))
      ((P.pointAt j x₀).1 (2 : Fin (m + 3)))
    have hp1 : ‖ox‖ * ‖(P.pointAt j x).1 (2 : Fin (m + 3)) - (P.pointAt j x₀).1 (2 : Fin (m + 3))‖
        ≤ (|K₀| + 1) * (Real.exp (c₁ * s) * ε * (2 * c₁ * |K₁| + 1)) :=
      le_trans (mul_le_mul_of_nonneg_right hoxn (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hper (2 : Fin (m + 3))) (by linarith [abs_nonneg K₀]))
    have hp2 : ‖ox - ox₀‖ * ‖(P.pointAt j x₀).1 (2 : Fin (m + 3))‖
        ≤ Real.exp (c₁ * s) * ε * (|K₁| + 1) := by
      calc ‖ox - ox₀‖ * ‖(P.pointAt j x₀).1 (2 : Fin (m + 3))‖
          ≤ ε * (Real.exp (c₁ * s) * (|K₁| + 1)) :=
            mul_le_mul hoΔ (hper0 (2 : Fin (m + 3))) (norm_nonneg _) hε0
        _ = Real.exp (c₁ * s) * ε * (|K₁| + 1) := by ring
    exact le_trans hmul (add_le_add hp1 hp2)
  -- decomposition of the theta difference
  have hsplitθ : layerTheta Y (P.pointAt j x) - layerTheta Y (P.pointAt j x₀)
      = (∑ l : Fin m, (layerRatioCoeff A l : ℂ) *
          ((P.pointAt j x).1 (layerRatioIndex l) - (P.pointAt j x₀).1 (layerRatioIndex l))) +
        (Y.clock.value (complexOrdinaryPart x) * (P.pointAt j x).1 (2 : Fin (m + 3)) -
          Y.clock.value (complexOrdinaryPart x₀) * (P.pointAt j x₀).1 (2 : Fin (m + 3))) :=
    layerTheta_sub Y _ _
  calc ‖layerTheta Y (P.pointAt j x) - layerTheta Y (P.pointAt j x₀)‖
      ≤ ‖∑ l : Fin m, (layerRatioCoeff A l : ℂ) *
          ((P.pointAt j x).1 (layerRatioIndex l) - (P.pointAt j x₀).1 (layerRatioIndex l))‖ +
        ‖Y.clock.value (complexOrdinaryPart x) * (P.pointAt j x).1 (2 : Fin (m + 3)) -
          Y.clock.value (complexOrdinaryPart x₀) * (P.pointAt j x₀).1 (2 : Fin (m + 3))‖ := by
        rw [hsplitθ]; exact norm_add_le _ _
    _ ≤ (∑ l : Fin m, |layerRatioCoeff A l|) * (Real.exp (c₁ * s) * ε * (2 * c₁ * |K₁| + 1))
          + ((|K₀| + 1) * (Real.exp (c₁ * s) * ε * (2 * c₁ * |K₁| + 1))
            + Real.exp (c₁ * s) * ε * (|K₁| + 1)) :=
        add_le_add hratio hclock
    _ = Real.exp (c₁ * s) * ε * T := by rw [hTdef]; ring
    _ ≤ 1 / κ₁ * T := mul_le_mul_of_nonneg_right hEεκ hT
    _ = T / κ₁ := by ring
    _ ≤ 1 / 8 := by
        rw [div_le_iff₀ hκ₁]
        linarith [hκ₁def, hc₁]

end Hilbert16.OneRateLayers
