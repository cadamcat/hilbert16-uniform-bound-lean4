import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastLateArgumentMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastNaturalStageBall.InverseMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseLate
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioNext
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.RatioMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastUnitLipschitz
import Hilbert16.MixedLayers.Weighted.Pending.FastUnitLowerBall
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# The retained ratio at the band after the ratio node moves by a small relative amount

On complex balls of radius `ε (C₀ W)^{-(m+1)}` about a box point whose scales from the band after the ratio node on are
at most `W` and whose slots at the extraction point lie in the slot polydisc, the retained ratio
`C = unit · (1 + θ_W) / (Z_k⁻¹ (1 + θ_L))` at the extraction point moves by at most `ε κ₅ |C|`: the late slots move by
`ε κ₄ card κ.slot`, the inverse slot moves relatively by `ε κ₃`, and the ratio unit moves relatively by `L ε` over its
lower bound. Source: `08-mixed.tex:105–137,646–651`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem ratioNext_numerator_inverse {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (w : ComplexSpace n) :
    (fastPoleRatio g (fastExtension D)).numerator (fastPoleRatio g (fastExtension D)).inverseSlot w = 0 := by
  let inv : FastSlotIndex g := ⟨.inverse, by change True; trivial⟩
  have hinv : (fastPoleRatio g (fastExtension D)).inverseSlot = fastSlotEquiv g inv := rfl
  show fastThetaCoeff g 1 ((fastSlotEquiv g).symm (fastPoleRatio g (fastExtension D)).inverseSlot).1 = 0
  rw [hinv, Equiv.symm_apply_apply]
  rfl

private theorem ratioNext_denominator_inverse {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (w : ComplexSpace n) :
    (fastPoleRatio g (fastExtension D)).denominator (fastPoleRatio g (fastExtension D)).inverseSlot w = 0 := by
  let inv : FastSlotIndex g := ⟨.inverse, by change True; trivial⟩
  have hinv : (fastPoleRatio g (fastExtension D)).inverseSlot = fastSlotEquiv g inv := rfl
  show fastThetaCoeff g (otherMixedClock 1)
    ((fastSlotEquiv g).symm (fastPoleRatio g (fastExtension D)).inverseSlot).1 = 0
  rw [hinv, Equiv.symm_apply_apply]
  rfl

private theorem ratioNext_ord_sub_le (x x₀ : ComplexSpace (n + k)) :
    ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  have h := norm_le_pi_norm (x - x₀) (Fin.castAdd k j)
  simpa [complexOrdinaryPart] using h

/-- Replacing one argument that carries no correction coefficient does not change the correction sums. -/
private theorem ratioNext_sum_update {d : ℕ} (c : Fin d → ℂ) (y : Fin d → ℂ) (i : Fin d) (v : ℂ) (hc : c i = 0) :
    ∑ t, c t * (if t = i then v else y t) = ∑ t, c t * y t := by
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t = i
  · subst ht; simp [hc]
  · rw [if_neg ht]

set_option maxHeartbeats 1600000 in
/-- At the band after the ratio node, on complex balls of radius `ε (C₀ W)^{-(m+1)}` about a box point whose scales from
that band on are at most `W` and whose slots at the extraction point lie in the slot polydisc, the retained ratio at the
extraction point moves by at most `ε κ₅` times its size. Source: `08-mixed.tex:105–137,646–651`. -/
theorem fastRatio_relative_motion_next {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ C₀ κ₅ ε₁ : ℝ, 1 ≤ C₀ ∧ 0 ≤ κ₅ ∧ 0 < ε₁ ∧
      ∀ (W ε : ℝ), 1 ≤ W → 0 < ε → ε ≤ ε₁ →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ κ.box →
        (∀ l : Fin m, g.ratioNode.val + 1 ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
        (∀ t, ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt
          (g.ratioNode.val + 1) x₀).1 t‖ ≤ κ.slot) →
        ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) →
        ‖(fastPoleRatio g (fastExtension D)).value
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x) -
          (fastPoleRatio g (fastExtension D)).value
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x₀)‖ ≤
          ε * κ₅ * ‖(fastPoleRatio g (fastExtension D)).value
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x₀)‖ := by
  classical
  set B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν with hB
  set Q := fastPoleRatio g (fastExtension D) with hQ
  obtain ⟨C₄, κ₄, hC₄, hκ₄, hlateM⟩ := fastLateArgument_relative_motion g Φ κ ν hν
  obtain ⟨C₃, κ₃, hC₃, hκ₃, hinvM⟩ := fastInverseArgument_relative_motion_uniform g Φ κ ν hν
  obtain ⟨L, U, hL, hU, hunitL⟩ := fastRatioUnit_lipschitz g Φ κ
  set cl : ℝ := g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp (-3 * κ.backgroundBound) with hcl
  have hcl0 : 0 < cl := mul_pos (div_pos (g.leading_pos 1) (g.leading_pos 0)) (Real.exp_pos _)
  set cd : ℝ := (Fintype.card (FastSlotIndex g) : ℝ) with hcd
  have hcd0 : 0 ≤ cd := Nat.cast_nonneg _
  have hrad := κ.radius_pos
  have hsl := κ.slot_pos
  set C₀ : ℝ := max C₃ C₄ with hC₀
  have hC₀1 : 1 ≤ C₀ := hC₃.trans (le_max_left _ _)
  set ε₁ : ℝ := min (min 1 (1 / (κ₄ * cd + 1))) (min (cl / (L + 1)) (min (1 / (2 * κ₃ + 1)) (κ.radius / 2)))
    with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (lt_min (by positivity)
    (by positivity)))
  refine ⟨C₀, κ₄ * cd + 2 * (L / cl) + 8 * κ₃, ε₁, hC₀1, by positivity, hε₁0, ?_⟩
  intro W ε hW hε hεε₁ x₀ x hbox hscale hslot hclose
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  have hε1 : ε ≤ 1 := hεε₁.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε4 : ε ≤ 1 / (κ₄ * cd + 1) := hεε₁.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεL : ε ≤ cl / (L + 1) := hεε₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε3 : ε ≤ 1 / (2 * κ₃ + 1) := hεε₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεr : ε ≤ κ.radius / 2 :=
    hεε₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hden1 : 1 ≤ C₀ * W := one_le_mul_of_one_le_of_one_le hC₀1 hW
  have hdist : ‖x - x₀‖ < ε := lt_of_lt_of_le hclose (div_le_self hε.le (one_le_pow₀ hden1))
  have hRle : ∀ C' : ℝ, 1 ≤ C' → C' ≤ C₀ → ε / (C₀ * W) ^ (m + 1) ≤ ε / (C' * W) ^ (m + 1) := by
    intro C' hC'1 hC'
    exact div_le_div_of_nonneg_left hε.le (by positivity)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hC' hW0.le) _)
  set b' : ComplexSpace n := fun i => (b i : ℂ) with hb'
  have hx₀ball : complexOrdinaryPart x₀ ∈ Metric.ball b' κ.radius := (κ.box_sub hbox).2
  have hx₀inner : complexOrdinaryPart x₀ ∈ Metric.ball b' (κ.radius / 2) := κ.box_inner hbox
  have hw₀cb : complexOrdinaryPart x₀ ∈ Metric.closedBall b' (3 / 2 * κ.radius) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx₀inner)
  have hwcb : complexOrdinaryPart x ∈ Metric.closedBall b' (3 / 2 * κ.radius) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 := ratioNext_ord_sub_le x x₀
    have h2 : ‖complexOrdinaryPart x₀ - b'‖ < κ.radius / 2 := by
      have := Metric.mem_ball.mp hx₀inner; rwa [dist_eq_norm] at this
    have h3 := norm_sub_le_norm_sub_add_norm_sub (complexOrdinaryPart x) (complexOrdinaryPart x₀) b'
    linarith
  set j : ℕ := g.ratioNode.val + 1 with hj
  set X := B.pointAt j x₀ with hX
  set Y := B.pointAt j x with hY
  have hlate : ¬ B.Early j Q.inverseSlot := by
    intro ht
    change flagFirstIndex (B.exponent Q.inverseSlot) < g.ratioNode.val + 1 at ht
    have hh : g.ratioNode.val < flagFirstIndex (B.exponent Q.inverseSlot) := fastPreChart_pole_inverse_late g ν hν
    omega
  have hXinv : X.1 Q.inverseSlot = B.argument Q.inverseSlot x₀ := by simp [hX, FlagPresentation.pointAt, hlate]
  have hYinv : Y.1 Q.inverseSlot = B.argument Q.inverseSlot x := by simp [hY, FlagPresentation.pointAt, hlate]
  -- the slots
  have hlate_sum : (∑ t', if B.Early j t' then (0 : ℝ) else ‖B.argument t' x₀‖) ≤ cd * κ.slot := by
    calc (∑ t', if B.Early j t' then (0 : ℝ) else ‖B.argument t' x₀‖) ≤ ∑ _t' : Fin B.count, κ.slot := by
          refine Finset.sum_le_sum fun t' _ => ?_
          by_cases ht : B.Early j t'
          · simp only [ht, if_true]; exact hsl.le
          · simp only [ht, if_false]
            have h := hslot t'
            have hXt : X.1 t' = B.argument t' x₀ := by simp [hX, FlagPresentation.pointAt, ht]
            rw [hXt] at h; exact h
      _ = cd * κ.slot := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
  have hYX : ∀ t, ‖Y.1 t - X.1 t‖ ≤ ε * κ₄ * (cd * κ.slot) := by
    intro t
    by_cases ht : B.Early j t
    · have h1 : Y.1 t = 0 := by simp [hY, FlagPresentation.pointAt, ht]
      have h2 : X.1 t = 0 := by simp [hX, FlagPresentation.pointAt, ht]
      rw [h1, h2, sub_zero, norm_zero]; positivity
    · have h1 : Y.1 t = B.argument t x := by simp [hY, FlagPresentation.pointAt, ht]
      have h2 : X.1 t = B.argument t x₀ := by simp [hX, FlagPresentation.pointAt, ht]
      rw [h1, h2]
      have h := hlateM j W ε hW hε hε1 x₀ x hx₀ball hscale (lt_of_lt_of_le hclose (hRle C₄ hC₄ (le_max_right _ _)))
        t ht
      exact h.trans (by gcongr)
  have hmot : ε * κ₄ * (cd * κ.slot) ≤ κ.slot := by
    have h1 : ε * (κ₄ * cd + 1) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hε4; linarith
    have h2 : ε * (κ₄ * cd) ≤ 1 := by nlinarith
    calc ε * κ₄ * (cd * κ.slot) = ε * (κ₄ * cd) * κ.slot := by ring
      _ ≤ 1 * κ.slot := mul_le_mul_of_nonneg_right h2 hsl.le
      _ = κ.slot := one_mul _
  set Y1 : Fin (Fintype.card (FastSlotIndex g)) → ℂ :=
    fun t => if t = Q.inverseSlot then X.1 Q.inverseSlot else Y.1 t with hY1
  have hY1inv : Y1 Q.inverseSlot = X.1 Q.inverseSlot := by simp only [hY1, if_true]
  have hY1ne : ∀ t, t ≠ Q.inverseSlot → Y1 t = Y.1 t := fun t ht => by simp only [hY1, if_neg ht]
  have hX2 : ∀ t, ‖X.1 t‖ ≤ 2 * κ.slot := fun t => (hslot t).trans (by linarith)
  have hY12 : ∀ t, ‖Y1 t‖ ≤ 2 * κ.slot := by
    intro t
    by_cases ht : t = Q.inverseSlot
    · rw [ht, hY1inv]; exact hX2 _
    · rw [hY1ne t ht]
      have h1 := norm_le_norm_add_norm_sub' (Y.1 t) (X.1 t)
      have h2 := hYX t
      have h3 := hslot t
      linarith
  have hY1X : ‖Y1 - (fun t : Fin (Fintype.card (FastSlotIndex g)) => X.1 t)‖ ≤ ε * κ₄ * (cd * κ.slot) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun t => ?_
    by_cases ht : t = Q.inverseSlot
    · rw [Pi.sub_apply, ht, hY1inv]; simp only [sub_self, norm_zero]; positivity
    · rw [Pi.sub_apply, hY1ne t ht]; exact hYX t
  have hnb := fastRatio_norm_bounds_next g Φ κ ν hν x₀ hX2
  have hregX : Q.Regular (X.1, X.2) := hnb.1
  obtain ⟨hregY1, hmove1⟩ := fastTaylorFalse_ratio_motion g Φ κ X.1 Y1 X.2 hX2 hY12
    hY1inv hregX
  -- the inverse slot
  have hinvmove : ‖Y.1 Q.inverseSlot - X.1 Q.inverseSlot‖ ≤ ε * κ₃ * ‖X.1 Q.inverseSlot‖ := by
    rw [hXinv, hYinv]
    have hjr : j ≤ g.retirementNode.val := by
      have := Fin.lt_iff_val_lt_val.mp g.ratio_lt_retirement; omega
    have h := hinvM j W W ε hjr hW hW0.le hε hε1 x₀ x hx₀ball hscale
      (fun l hl => (Complex.abs_re_le_norm _).trans (hscale l hl))
      (lt_of_lt_of_le hclose (hRle C₃ hC₃ (le_max_left _ _)))
    simpa only [zero_mul, Real.exp_zero, mul_one] using h
  have hεκ₃ : ε * κ₃ ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hε3; nlinarith
  have hX0 : X.1 Q.inverseSlot ≠ 0 := hregX.1
  have hXn : 0 < ‖X.1 Q.inverseSlot‖ := norm_pos_iff.mpr hX0
  have hYlow : ‖X.1 Q.inverseSlot‖ / 2 ≤ ‖Y.1 Q.inverseSlot‖ := by
    have := norm_sub_norm_le (X.1 Q.inverseSlot) (Y.1 Q.inverseSlot)
    rw [norm_sub_rev] at this
    nlinarith
  have hY0 : Y.1 Q.inverseSlot ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hYlow)
  -- the unit
  set u := g.ratioUnit (fastExtension D) X.2 with hu
  set u' := g.ratioUnit (fastExtension D) Y.2 with hu'
  have hul : cl ≤ ‖u‖ := fastRatioUnit_lower_ball g Φ κ X.2 hw₀cb
  have hu0 : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hcl0 hul)
  have huu : ‖u' - u‖ ≤ L * ε := by
    have h := (hunitL Y.2 hwcb).2 X.2 hw₀cb
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hL)
    exact (ratioNext_ord_sub_le x x₀).trans hdist.le
  -- the factorization
  set Nn : ℂ := 1 + ∑ t, Q.numerator t X.2 * Y.1 t with hNn
  set Dd : ℂ := 1 + ∑ t, Q.denominator t X.2 * Y.1 t with hDd
  have hNY1 : 1 + ∑ t, Q.numerator t X.2 * Y1 t = Nn := by
    rw [hNn, hY1]
    exact congrArg (1 + ·) (ratioNext_sum_update _ _ _ _ (ratioNext_numerator_inverse g X.2))
  have hDY1 : 1 + ∑ t, Q.denominator t X.2 * Y1 t = Dd := by
    rw [hDd, hY1]
    exact congrArg (1 + ·) (ratioNext_sum_update _ _ _ _ (ratioNext_denominator_inverse g X.2))
  have hDd0 : Dd ≠ 0 := by rw [← hDY1]; exact hregY1.2
  have hCY1 : Q.value (Y1, X.2) = u * Nn / (X.1 Q.inverseSlot * Dd) := by
    show Q.unit X.2 * (1 + ∑ t, Q.numerator t X.2 * Y1 t) /
      (Y1 Q.inverseSlot * (1 + ∑ t, Q.denominator t X.2 * Y1 t)) = _
    rw [hNY1, hDY1, hY1inv]
    rfl
  have hCY : Q.value Y = u' * Nn / (Y.1 Q.inverseSlot * Dd) := by
    show Q.unit Y.2 * (1 + ∑ t, Q.numerator t Y.2 * Y.1 t) /
      (Y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t Y.2 * Y.1 t)) = _
    rfl
  set ρ : ℂ := u' / u * (X.1 Q.inverseSlot / Y.1 Q.inverseSlot) with hρ
  have hfac : Q.value Y = Q.value (Y1, X.2) * ρ := by
    rw [hCY, hCY1, hρ]
    field_simp
  -- the size of the factor
  have hα : ‖u' / u - 1‖ ≤ L * ε / cl := by
    rw [show u' / u - 1 = (u' - u) / u by field_simp, norm_div]
    calc ‖u' - u‖ / ‖u‖ ≤ L * ε / ‖u‖ := by gcongr
      _ ≤ L * ε / cl := div_le_div_of_nonneg_left (by positivity) hcl0 hul
  have hα1 : L * ε / cl ≤ 1 := by
    rw [div_le_one hcl0]
    rw [le_div_iff₀ (by positivity)] at hεL
    nlinarith
  have hβ : ‖X.1 Q.inverseSlot / Y.1 Q.inverseSlot - 1‖ ≤ 2 * (ε * κ₃) := by
    rw [show X.1 Q.inverseSlot / Y.1 Q.inverseSlot - 1 =
      (X.1 Q.inverseSlot - Y.1 Q.inverseSlot) / Y.1 Q.inverseSlot by field_simp, norm_div, norm_sub_rev]
    rw [div_le_iff₀ (norm_pos_iff.mpr hY0)]
    calc ‖Y.1 Q.inverseSlot - X.1 Q.inverseSlot‖ ≤ ε * κ₃ * ‖X.1 Q.inverseSlot‖ := hinvmove
      _ = 2 * (ε * κ₃) * (‖X.1 Q.inverseSlot‖ / 2) := by ring
      _ ≤ 2 * (ε * κ₃) * ‖Y.1 Q.inverseSlot‖ := by gcongr
  have hρ1 : ‖ρ - 1‖ ≤ L * ε / cl + 4 * (ε * κ₃) := by
    have heq : ρ - 1 = (u' / u - 1) + (X.1 Q.inverseSlot / Y.1 Q.inverseSlot - 1) +
        (u' / u - 1) * (X.1 Q.inverseSlot / Y.1 Q.inverseSlot - 1) := by rw [hρ]; ring
    rw [heq]
    have h1 := norm_add₃_le (a := u' / u - 1) (b := X.1 Q.inverseSlot / Y.1 Q.inverseSlot - 1)
      (c := (u' / u - 1) * (X.1 Q.inverseSlot / Y.1 Q.inverseSlot - 1))
    have h2 : ‖(u' / u - 1) * (X.1 Q.inverseSlot / Y.1 Q.inverseSlot - 1)‖ ≤ 2 * (ε * κ₃) := by
      rw [norm_mul]
      calc ‖u' / u - 1‖ * ‖X.1 Q.inverseSlot / Y.1 Q.inverseSlot - 1‖ ≤ 1 * (2 * (ε * κ₃)) :=
            mul_le_mul (hα.trans hα1) hβ (norm_nonneg _) zero_le_one
        _ = 2 * (ε * κ₃) := one_mul _
    linarith
  -- assembly
  have hCX : Q.value X = Q.value (X.1, X.2) := rfl
  have hm1 : ‖Q.value (Y1, X.2) - Q.value X‖ ≤ ‖Q.value X‖ * (ε * κ₄ * cd) := by
    rw [hCX]
    refine hmove1.trans ?_
    rw [div_le_iff₀ hsl]
    calc ‖Q.value (X.1, X.2)‖ * ‖Y1 - (fun t : Fin (Fintype.card (FastSlotIndex g)) => X.1 t)‖ ≤
          ‖Q.value (X.1, X.2)‖ * (ε * κ₄ * (cd * κ.slot)) :=
          mul_le_mul_of_nonneg_left hY1X (norm_nonneg _)
      _ = ‖Q.value (X.1, X.2)‖ * (ε * κ₄ * cd) * κ.slot := by ring
  have hεκcd : ε * κ₄ * cd ≤ 1 := by
    have h1 : ε * (κ₄ * cd + 1) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hε4; linarith
    nlinarith
  have hCY1n : ‖Q.value (Y1, X.2)‖ ≤ 2 * ‖Q.value X‖ := by
    have := norm_le_norm_add_norm_sub' (Q.value (Y1, X.2)) (Q.value X)
    nlinarith [norm_nonneg (Q.value X)]
  have hsplit : Q.value Y - Q.value X = (Q.value (Y1, X.2) - Q.value X) + Q.value (Y1, X.2) * (ρ - 1) := by
    rw [hfac]; ring
  rw [hsplit]
  calc ‖(Q.value (Y1, X.2) - Q.value X) + Q.value (Y1, X.2) * (ρ - 1)‖
      ≤ ‖Q.value (Y1, X.2) - Q.value X‖ + ‖Q.value (Y1, X.2)‖ * ‖ρ - 1‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul]
    _ ≤ ‖Q.value X‖ * (ε * κ₄ * cd) + 2 * ‖Q.value X‖ * (L * ε / cl + 4 * (ε * κ₃)) := by
        gcongr
    _ = ε * (κ₄ * cd + 2 * (L / cl) + 8 * κ₃) * ‖Q.value X‖ := by ring

end Hilbert16.MixedLayers
