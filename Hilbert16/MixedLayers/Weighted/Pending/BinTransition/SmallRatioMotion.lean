import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallMotionInverseUnitMotion
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallMotionLateMotion
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# The small-damping retained ratio moves by a small relative amount on small balls
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Relative errors of four factors. If `a'` and `b'` move from `a` and `b`, and `c'` and `d'` move from `c` and `d`,
each by at most `η` times its size with `η ≤ 1/10`, then `a' b' / (c' d')` moves from `a b / (c d)` by at most `9 η`
times the size of `a b / (c d)`. -/
private theorem smallRatio_four_factor (a a' b b' c c' d d' : ℂ) (η : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10)
    (ha : ‖a' - a‖ ≤ η * ‖a‖) (hb : ‖b' - b‖ ≤ η * ‖b‖) (hc : ‖c' - c‖ ≤ η * ‖c‖) (hd : ‖d' - d‖ ≤ η * ‖d‖) :
    ‖a' * b' / (c' * d') - a * b / (c * d)‖ ≤ 9 * η * ‖a * b / (c * d)‖ := by
  have hprod : ∀ p p' q q' : ℂ, ‖p' - p‖ ≤ η * ‖p‖ → ‖q' - q‖ ≤ η * ‖q‖ →
      ‖p' * q' - p * q‖ ≤ 3 * η * ‖p * q‖ := by
    intro p p' q q' hp hq
    have hq' : ‖q'‖ ≤ (1 + η) * ‖q‖ := by
      linarith [norm_sub_norm_le q' q]
    have h1 : ‖(p' - p) * q'‖ ≤ η * ‖p‖ * ((1 + η) * ‖q‖) := by
      rw [norm_mul]
      exact mul_le_mul hp hq' (norm_nonneg _) (mul_nonneg hη0 (norm_nonneg _))
    have h2 : ‖p * (q' - q)‖ ≤ ‖p‖ * (η * ‖q‖) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)
    have h3 : η * ‖p‖ * ((1 + η) * ‖q‖) + ‖p‖ * (η * ‖q‖) ≤ 3 * η * ‖p * q‖ := by
      rw [norm_mul]
      have hnn : 0 ≤ η * (‖p‖ * ‖q‖) * (1 - η) :=
        mul_nonneg (mul_nonneg hη0 (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (by linarith)
      nlinarith [hnn]
    rw [show p' * q' - p * q = (p' - p) * q' + p * (q' - q) by ring]
    exact le_trans (norm_add_le _ _) (le_trans (add_le_add h1 h2) h3)
  have hP := hprod a a' b b' ha hb
  have hQ := hprod c c' d d' hc hd
  rcases eq_or_ne (c * d) 0 with hQ0 | hQ0
  · have hQ' : c' * d' = 0 := by
      rw [hQ0, norm_zero, mul_zero, sub_zero] at hQ
      exact norm_le_zero_iff.mp hQ
    rw [hQ', hQ0]
    simp
  · have hY : 0 < ‖c * d‖ := norm_pos_iff.mpr hQ0
    have h7 : 7 / 10 * ‖c * d‖ ≤ ‖c' * d'‖ := by
      have h1 := norm_sub_norm_le (c * d) (c' * d')
      rw [norm_sub_rev] at h1
      have h2 : 3 * η * ‖c * d‖ ≤ 3 / 10 * ‖c * d‖ := by nlinarith [norm_nonneg (c * d)]
      linarith
    have hY' : 0 < ‖c' * d'‖ := lt_of_lt_of_le (mul_pos (by norm_num) hY) h7
    have hQ'0 : c' * d' ≠ 0 := norm_pos_iff.mp hY'
    have hD : c' * d' * (c * d) ≠ 0 := mul_ne_zero hQ'0 hQ0
    have hLN : (a' * b' / (c' * d') - a * b / (c * d)) * (c' * d' * (c * d)) =
        a' * b' * (c * d) - c' * d' * (a * b) := by
      rw [div_sub_div _ _ hQ'0 hQ0, div_mul_cancel₀ _ hD]
    have hnum : ‖a' * b' * (c * d) - c' * d' * (a * b)‖ ≤ 6 * η * ‖a * b‖ * ‖c * d‖ := by
      have e : a' * b' * (c * d) - c' * d' * (a * b) =
          (a' * b' - a * b) * (c * d) - a * b * (c' * d' - c * d) := by ring
      rw [e]
      calc ‖(a' * b' - a * b) * (c * d) - a * b * (c' * d' - c * d)‖
          ≤ ‖(a' * b' - a * b) * (c * d)‖ + ‖a * b * (c' * d' - c * d)‖ := norm_sub_le _ _
        _ = ‖a' * b' - a * b‖ * ‖c * d‖ + ‖a * b‖ * ‖c' * d' - c * d‖ := by simp only [norm_mul]
        _ ≤ 3 * η * ‖a * b‖ * ‖c * d‖ + ‖a * b‖ * (3 * η * ‖c * d‖) :=
            add_le_add (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))
        _ = 6 * η * ‖a * b‖ * ‖c * d‖ := by ring
    have hLn : ‖a' * b' / (c' * d') - a * b / (c * d)‖ * (‖c' * d'‖ * ‖c * d‖) ≤
        6 * η * ‖a * b‖ * ‖c * d‖ := by
      calc ‖a' * b' / (c' * d') - a * b / (c * d)‖ * (‖c' * d'‖ * ‖c * d‖)
          = ‖(a' * b' / (c' * d') - a * b / (c * d)) * (c' * d' * (c * d))‖ := by
            simp only [norm_mul]
        _ = ‖a' * b' * (c * d) - c' * d' * (a * b)‖ := by rw [hLN]
        _ ≤ 6 * η * ‖a * b‖ * ‖c * d‖ := hnum
    have hLbound : ‖a' * b' / (c' * d') - a * b / (c * d)‖ * ‖c * d‖ * (7 / 10 * ‖c * d‖) ≤
        6 * η * ‖a * b‖ * ‖c * d‖ := by
      have h8 := mul_le_mul_of_nonneg_left h7
        (mul_nonneg (norm_nonneg (a' * b' / (c' * d') - a * b / (c * d))) hY.le)
      linarith [hLn, h8]
    have hfin : ‖a' * b' / (c' * d') - a * b / (c * d)‖ * ‖c * d‖ * (7 / 10) ≤ 6 * η * ‖a * b‖ := by
      refine le_of_mul_le_mul_right ?_ hY
      linarith [hLbound]
    rw [norm_div, ← mul_div_assoc, le_div_iff₀ hY]
    nlinarith [hfin, mul_nonneg hη0 (norm_nonneg (a * b))]

/-- A weighted sum of bounded terms: the norm is at most the total coefficient size times the bound. -/
private theorem smallRatio_sum_norm_le {ι : Type*} [Fintype ι] (c s : ι → ℂ) (ρ : ℝ)
    (hρ : ∀ t, ‖s t‖ ≤ ρ) : ‖∑ t, c t * s t‖ ≤ (∑ t, ‖c t‖) * ρ := by
  calc ‖∑ t, c t * s t‖ ≤ ∑ t, ‖c t * s t‖ := norm_sum_le _ _
    _ ≤ ∑ t, ‖c t‖ * ρ := Finset.sum_le_sum fun t _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hρ t) (norm_nonneg _)
    _ = (∑ t, ‖c t‖) * ρ := by rw [Finset.sum_mul]

/-- The factor `1 + ∑ c s` moves by a relative amount `η` when the arguments move by `δ` and the coefficients
are small against the bound `ρ` of the arguments. -/
private theorem smallRatio_one_add_rel {ι : Type*} [Fintype ι] (c s s' : ι → ℂ) (ρ δ η : ℝ) (hη : 0 ≤ η)
    (hρ : ∀ t, ‖s t‖ ≤ ρ) (hδ : ∀ t, ‖s' t - s t‖ ≤ δ) (hcρ : (∑ t, ‖c t‖) * ρ ≤ 1 / 8)
    (hcδ : (∑ t, ‖c t‖) * δ ≤ η * (7 / 8)) :
    ‖(1 + ∑ t, c t * s' t) - (1 + ∑ t, c t * s t)‖ ≤ η * ‖1 + ∑ t, c t * s t‖ := by
  have e : (1 + ∑ t, c t * s' t) - (1 + ∑ t, c t * s t) = ∑ t, c t * (s' t - s t) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hA : ‖∑ t, c t * (s' t - s t)‖ ≤ (∑ t, ‖c t‖) * δ :=
    smallRatio_sum_norm_le c (fun t => s' t - s t) δ hδ
  have hX : ‖∑ t, c t * s t‖ ≤ 1 / 8 := le_trans (smallRatio_sum_norm_le c s ρ hρ) hcρ
  have hlow : 7 / 8 ≤ ‖1 + ∑ t, c t * s t‖ := by
    have h := norm_sub_le (1 + ∑ t, c t * s t) (∑ t, c t * s t)
    rw [add_sub_cancel_right, norm_one] at h
    linarith
  rw [e]
  exact le_trans hA (le_trans hcδ (mul_le_mul_of_nonneg_left hlow hη))

/-- The extracted slots of the base presentation vanish at early bands. -/
private theorem smallRatio_fst_eq_zero {P : FlagPresentation (fastExtension D)} {j : ℕ} {t : Fin P.count}
    (h : P.Early j t) (y : ComplexSpace (n + k)) : (P.pointAt j y).1 t = 0 := by
  classical
  rw [show (P.pointAt j y).1 t = if P.Early j t then 0 else P.argument t y from rfl, if_pos h]

/-- The remaining slots of the base presentation are the actual arguments. -/
private theorem smallRatio_fst_eq_arg {P : FlagPresentation (fastExtension D)} {j : ℕ} {t : Fin P.count}
    (h : ¬ P.Early j t) (y : ComplexSpace (n + k)) : (P.pointAt j y).1 t = P.argument t y := by
  classical
  rw [show (P.pointAt j y).1 t = if P.Early j t then 0 else P.argument t y from rfl, if_neg h]

open Classical in
/-- The sum of the late slot values at a point, bounded slotwise by `σ`, is at most the number of slots times `σ`. -/
private theorem smallRatio_late_sum_le (P : FlagPresentation (fastExtension D)) (j : ℕ)
    (x₀ : ComplexSpace (n + k)) (σ : ℝ) (hσ : 0 ≤ σ) (hs : ∀ t, ‖(P.pointAt j x₀).1 t‖ ≤ σ) :
    ∑ t, (if P.Early j t then (0 : ℝ) else ‖P.argument t x₀‖) ≤ (P.count : ℝ) * σ := by
  calc ∑ t, (if P.Early j t then (0 : ℝ) else ‖P.argument t x₀‖)
      ≤ ∑ _t : Fin P.count, σ := by
        refine Finset.sum_le_sum fun t _ => ?_
        by_cases h : P.Early j t
        · rw [if_pos h]
          exact hσ
        · rw [if_neg h]
          have h' := hs t
          rw [smallRatio_fst_eq_arg h] at h'
          exact h'
    _ = (P.count : ℝ) * σ := by simp

/-- Up to the first index of the inverse ratio scale, on complex balls of radius `ε (C₀ W)^{-(m+1)}` about a box point
whose scales from node `j` on are at most `W` and whose slots at the extraction point lie in the slot polydisc, the
retained ratio at the extraction point of band `j` moves by at most `ε κ₅` times its size.
Source: `08-mixed.tex:105–137,646–651`.

Proof sketch. As the sketch of `fastRatio_relative_motion` (FastRatioRelativeMotion.lean:37) on the small data:
`C = unit · (1 + θ₀) / (Z_k⁻¹ (1 + θ₁))` with `θ_c = ∑ fastThetaCoeff g c · slot` (`fastPoleRatio`, dominant clock `0`).
At `pointAt j` the extracted slots are zero at both points; the late ones move by
`≤ ε κ₄ ∑_{late} ‖argument t' x₀‖ ≤ ε κ₄ card κ.slot` (`smallBin_lateArgument_relative_motion`,
SmallMotionLateMotion.lean), so for `ε ≤ ε₁ := 1 / (κ₄ card + 1)` all slots stay `≤ 2 κ.slot` and both corrections stay
within `1/4` of `1` (`κ.slot_small`) and move by `≤ ε κ₄ card κ.slot ∑|θ coeff|`. The inverse slot is late for
`j ≤ retirementNode` (`smallPreChart_pole_inverse_first`) and, with the ratio unit, moves relatively
(`smallBin_inverseUnit_relative_motion`, SmallMotionInverseUnitMotion.lean). Multiply the four relative changes
(`‖u'/u - 1‖ ≤ κ ε` each, product `≤ (1 + κε)^4 - 1`). Take `C₀` the larger of the motion constants. -/
theorem smallRatio_relative_motion {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ C₀ κ₅ ε₁ : ℝ, 1 ≤ C₀ ∧ 0 ≤ κ₅ ∧ 0 < ε₁ ∧
      ∀ (j : ℕ) (W ε : ℝ), j ≤ g.retirementNode.val → 1 ≤ W → 0 < ε → ε ≤ ε₁ →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ κ.box →
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
        (∀ t, ‖((smallBasePres g (fastChartData A) ν hν).pointAt j x₀).1 t‖ ≤ κ.slot) →
        ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) →
        ‖(fastPoleRatio g (fastExtension D)).value
            ((smallBasePres g (fastChartData A) ν hν).pointAt j x) -
          (fastPoleRatio g (fastExtension D)).value
            ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀)‖ ≤
          ε * κ₅ * ‖(fastPoleRatio g (fastExtension D)).value
            ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀)‖ := by
  classical
  obtain ⟨C₀a, κ₄, hC₀a, hκ₄, hLate⟩ := smallBin_lateArgument_relative_motion g κ ν hν
  obtain ⟨C₀b, κ₃, hC₀b, hκ₃, hInv⟩ := smallBin_inverseUnit_relative_motion g κ ν hν
  obtain ⟨LL, hLL⟩ : ∃ L : ℝ,
      L = κ₄ * (((smallBasePres g (fastChartData A) ν hν).count : ℝ) * κ.slot) := ⟨_, rfl⟩
  obtain ⟨MN, hMN⟩ : ∃ M : ℝ, M = ∑ t, ‖fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1‖ := ⟨_, rfl⟩
  obtain ⟨MD, hMD⟩ : ∃ M : ℝ,
      M = ∑ t, ‖fastThetaCoeff g (otherMixedClock 0) ((fastSlotEquiv g).symm t).1‖ := ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ M : ℝ, M = κ₃ + 8 / 7 * LL * (MN + MD) + 1 := ⟨_, rfl⟩
  have hLL0 : 0 ≤ LL := by
    rw [hLL]
    exact mul_nonneg hκ₄ (mul_nonneg (Nat.cast_nonneg _) κ.slot_pos.le)
  have hMN0 : 0 ≤ MN := by
    rw [hMN]
    exact Finset.sum_nonneg fun t _ => norm_nonneg _
  have hMD0 : 0 ≤ MD := by
    rw [hMD]
    exact Finset.sum_nonneg fun t _ => norm_nonneg _
  have hLMD : 0 ≤ 8 / 7 * LL * (MN + MD) :=
    mul_nonneg (mul_nonneg (by norm_num) hLL0) (add_nonneg hMN0 hMD0)
  have hK1 : 1 ≤ Kc := by
    rw [hKc]
    linarith
  have hκ3K : κ₃ ≤ Kc := by
    rw [hKc]
    linarith
  have hKN : LL * MN ≤ 7 / 8 * Kc := by
    rw [hKc]
    nlinarith [mul_nonneg hLL0 hMD0]
  have hKD : LL * MD ≤ 7 / 8 * Kc := by
    rw [hKc]
    nlinarith [mul_nonneg hLL0 hMN0]
  have hθ : ∀ (c : Fin 2) (s : FastSlot m),
      ‖fastThetaCoeff g c s‖ ≤ ‖fastThetaCoeff g 0 s‖ + ‖fastThetaCoeff g 1 s‖ := by
    intro c s
    fin_cases c <;> simp
  have hMNle : MN ≤ ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by
    rw [hMN]
    calc ∑ t, ‖fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1‖
        = ∑ s : FastSlotIndex g, ‖fastThetaCoeff g 0 s.1‖ :=
          Equiv.sum_comp (fastSlotEquiv g).symm (fun s : FastSlotIndex g => ‖fastThetaCoeff g 0 s.1‖)
      _ ≤ ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) :=
          Finset.sum_le_sum fun s _ => le_add_of_nonneg_right (norm_nonneg _)
  have hMDle : MD ≤ ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by
    rw [hMD]
    calc ∑ t, ‖fastThetaCoeff g (otherMixedClock 0) ((fastSlotEquiv g).symm t).1‖
        = ∑ s : FastSlotIndex g, ‖fastThetaCoeff g (otherMixedClock 0) s.1‖ :=
          Equiv.sum_comp (fastSlotEquiv g).symm
            (fun s : FastSlotIndex g => ‖fastThetaCoeff g (otherMixedClock 0) s.1‖)
      _ ≤ ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) :=
          Finset.sum_le_sum fun s _ => hθ (otherMixedClock 0) s.1
  have hMNsmall : MN * κ.slot ≤ 1 / 8 := by
    nlinarith [mul_le_mul_of_nonneg_right hMNle κ.slot_pos.le, κ.slot_small, κ.slot_pos]
  have hMDsmall : MD * κ.slot ≤ 1 / 8 := by
    nlinarith [mul_le_mul_of_nonneg_right hMDle κ.slot_pos.le, κ.slot_small, κ.slot_pos]
  refine ⟨max C₀a C₀b, 9 * Kc, 1 / (10 * Kc), le_trans hC₀a (le_max_left _ _), by linarith,
    div_pos one_pos (by linarith), ?_⟩
  intro j W ε hj hW hε hεε₁ x₀ x hbox hscale hslot hx
  have hεK : ε * Kc ≤ 1 / 10 := by
    have h := (le_div_iff₀ (by linarith : (0 : ℝ) < 10 * Kc)).mp hεε₁
    linarith
  have hε1 : ε ≤ 1 := by nlinarith
  have hεK0 : 0 ≤ ε * Kc := mul_nonneg hε.le (by linarith)
  have hW0 : 0 ≤ W := by linarith
  have hball : complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius :=
    (κ.box_sub hbox).2
  have hmono : ∀ c : ℝ, 0 < c → c ≤ max C₀a C₀b →
      ‖x - x₀‖ < ε / (max C₀a C₀b * W) ^ (m + 1) → ‖x - x₀‖ < ε / (c * W) ^ (m + 1) := by
    intro c hc hcC h
    exact lt_of_lt_of_le h (div_le_div_of_nonneg_left hε.le (pow_pos (mul_pos hc (by linarith)) _)
      (pow_le_pow_left₀ (mul_nonneg hc.le hW0) (mul_le_mul_of_nonneg_right hcC hW0) _))
  have hxa := hmono C₀a (by linarith) (le_max_left _ _) hx
  have hxb := hmono C₀b (by linarith) (le_max_right _ _) hx
  have hUrel : ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x) -
      g.ratioUnit (fastExtension D) (complexOrdinaryPart x₀)‖ ≤
      ε * Kc * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x₀)‖ :=
    le_trans (hInv j W ε hj hW hε hε1 x₀ x hball hscale hxb).2
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ3K hε.le) (norm_nonneg _))
  have hcoord : ∀ t, ‖((smallBasePres g (fastChartData A) ν hν).pointAt j x).1 t -
      ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀).1 t‖ ≤ ε * LL := by
    intro t
    by_cases hE : (smallBasePres g (fastChartData A) ν hν).Early j t
    · rw [smallRatio_fst_eq_zero hE, smallRatio_fst_eq_zero hE, sub_self, norm_zero]
      exact mul_nonneg hε.le hLL0
    · rw [smallRatio_fst_eq_arg hE, smallRatio_fst_eq_arg hE]
      have h := hLate j W ε hW hε hε1 x₀ x hball hscale hxa t hE
      exact le_trans h (le_trans
        (mul_le_mul_of_nonneg_left
          (smallRatio_late_sum_le (smallBasePres g (fastChartData A) ν hν) j x₀ κ.slot κ.slot_pos.le hslot)
          (mul_nonneg hε.le hκ₄))
        (le_of_eq (by rw [hLL]; ring)))
  have hNrel : ‖(1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
        ((smallBasePres g (fastChartData A) ν hν).pointAt j x).1 t) -
      (1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
        ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀).1 t)‖ ≤
      ε * Kc * ‖1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
        ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀).1 t‖ := by
    have hcρ : (∑ t, ‖fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1‖) * κ.slot ≤ 1 / 8 := by
      rw [← hMN]
      exact hMNsmall
    have hcδ : (∑ t, ‖fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1‖) * (ε * LL) ≤
        ε * Kc * (7 / 8) := by
      rw [← hMN]
      have h := mul_le_mul_of_nonneg_left hKN hε.le
      linarith
    exact smallRatio_one_add_rel _ _ _ κ.slot (ε * LL) (ε * Kc) hεK0 hslot hcoord hcρ hcδ
  have hDrel : ‖(1 + ∑ t, fastThetaCoeff g (otherMixedClock 0) ((fastSlotEquiv g).symm t).1 *
        ((smallBasePres g (fastChartData A) ν hν).pointAt j x).1 t) -
      (1 + ∑ t, fastThetaCoeff g (otherMixedClock 0) ((fastSlotEquiv g).symm t).1 *
        ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀).1 t)‖ ≤
      ε * Kc * ‖1 + ∑ t, fastThetaCoeff g (otherMixedClock 0) ((fastSlotEquiv g).symm t).1 *
        ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀).1 t‖ := by
    have hcρ : (∑ t, ‖fastThetaCoeff g (otherMixedClock 0) ((fastSlotEquiv g).symm t).1‖) * κ.slot ≤
        1 / 8 := by
      rw [← hMD]
      exact hMDsmall
    have hcδ : (∑ t, ‖fastThetaCoeff g (otherMixedClock 0) ((fastSlotEquiv g).symm t).1‖) * (ε * LL) ≤
        ε * Kc * (7 / 8) := by
      rw [← hMD]
      have h := mul_le_mul_of_nonneg_left hKD hε.le
      linarith
    exact smallRatio_one_add_rel _ _ _ κ.slot (ε * LL) (ε * Kc) hεK0 hslot hcoord hcρ hcδ
  have hZrel : ‖((smallBasePres g (fastChartData A) ν hν).pointAt j x).1
        (fastPoleRatio g (fastExtension D)).inverseSlot -
      ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀).1
        (fastPoleRatio g (fastExtension D)).inverseSlot‖ ≤
      ε * Kc * ‖((smallBasePres g (fastChartData A) ν hν).pointAt j x₀).1
        (fastPoleRatio g (fastExtension D)).inverseSlot‖ := by
    by_cases hE : (smallBasePres g (fastChartData A) ν hν).Early j
        (fastPoleRatio g (fastExtension D)).inverseSlot
    · rw [smallRatio_fst_eq_zero hE, smallRatio_fst_eq_zero hE]
      simp
    · rw [smallRatio_fst_eq_arg hE, smallRatio_fst_eq_arg hE]
      exact le_trans (hInv j W ε hj hW hε hε1 x₀ x hball hscale hxb).1
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ3K hε.le) (norm_nonneg _))
  have hfour := smallRatio_four_factor _ _ _ _ _ _ _ _ (ε * Kc) hεK0 hεK hUrel hNrel hZrel hDrel
  have h9 : ε * (9 * Kc) = 9 * (ε * Kc) := by ring
  rw [h9]
  exact hfour

end Hilbert16.MixedLayers
