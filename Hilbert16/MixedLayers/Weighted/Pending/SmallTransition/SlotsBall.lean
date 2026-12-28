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
import Hilbert16.MixedLayers.SmallCentralPassage.Expansion
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallSlotFactor
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Root slots of a small presentation at ball points against the center
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The ordinary factors of the small slots are bounded on the closed chart ball. -/
private theorem smallSlotBall_factor_bound {G : MixedTreeCoefficients S} {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G) (ν : ℝ) :
    ∃ K_fac : ℝ, 1 ≤ K_fac ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ s : FastSlotIndex g, ‖smallSlotFactor g (fastChartData A) ν s.1 w‖ ≤ K_fac := by
  classical
  have hK_compact : IsCompact (Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius)) :=
    isCompact_closedBall _ _
  have hK_nonempty : (Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius)).Nonempty :=
    ⟨fun i => (b i : ℂ), Metric.mem_closedBall_self (by linarith [κ.radius_pos])⟩
  have hK_ord : Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) ⊆
      (fastChartData A).ordinaryDomain := fun w hw =>
    κ.ball_inside (Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by linarith [κ.radius_pos])))
  have h_each : ∀ s : FastSlotIndex g, ∃ B_s : ℝ, 0 ≤ B_s ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ‖smallSlotFactor g (fastChartData A) ν s.1 w‖ ≤ B_s := by
    intro s
    have hcont : ContinuousOn
        (fun w => ‖smallSlotFactor g (fastChartData A) ν s.1 w‖)
        (Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius)) :=
      ((smallSlotFactor_analytic g (fastChartData A) ν s.1).continuousOn.mono hK_ord).norm
    obtain ⟨w₀, _, hw₀⟩ := hK_compact.exists_isMaxOn hK_nonempty hcont
    exact ⟨‖smallSlotFactor g (fastChartData A) ν s.1 w₀‖, norm_nonneg _,
      fun w hw => hw₀ hw⟩
  choose B_s hB_nn hB_le using h_each
  refine ⟨1 + ∑ s : FastSlotIndex g, B_s s,
    le_add_of_nonneg_right (Finset.sum_nonneg fun s _ => hB_nn s), fun w hw s => ?_⟩
  have hsingle : B_s s ≤ ∑ s' : FastSlotIndex g, B_s s' :=
    Finset.single_le_sum (fun s' _ => hB_nn s') (Finset.mem_univ s)
  linarith [hB_le s w hw]

/-- Every small slot exponent vanishes in the entries before the leading node of the dominant clock. -/
private theorem smallSlotBall_exponent_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (s : FastSlotIndex g)
    {l : Fin m} (hl : l < g.leadingNode 0) :
    smallSlotExponent g ν s.1 l = 0 := by
  have ho : otherMixedClock 0 = 1 := rfl
  have h01 : g.leadingNode 0 < g.leadingNode 1 := by
    simpa [ho] using g.dominant_earlier
  have hl1 : l < g.leadingNode 1 := lt_trans hl h01
  have hrow0 : g.clockRow 0 l = 0 := g.leading_before 0 l hl
  have hrow1 : g.clockRow 1 l = 0 := g.leading_before 1 l hl1
  have hlead_c : ∀ c : Fin 2, l < g.leadingNode c := by
    intro c
    fin_cases c
    · exact hl
    · exact hl1
  rcases s with ⟨slot, hslot⟩
  cases slot with
  | charge =>
    simp only [smallSlotExponent, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ho]
    rw [hrow0, hrow1, F.triangular (g.leadingNode 0) l (le_of_lt hl)]
    ring
  | shift =>
    simp only [smallSlotExponent, fastSlotExponent, ho, Pi.smul_apply, smul_eq_mul]
    rw [hrow1, mul_zero]
  | shiftNode r =>
    have hr : g.leadingNode 1 ≤ r := by
      by_contra hlt
      exact hslot (by simpa [ho, MixedUnbalancedGeometry.clockRow] using
        g.leading_before 1 r (lt_of_not_ge hlt))
    have hlr : l ≤ r := le_of_lt (lt_of_lt_of_le hl1 hr)
    simp only [smallSlotExponent, fastSlotExponent, ho, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrow1, F.triangular r l hlr]
    ring
  | shiftOrdinary =>
    simp only [smallSlotExponent, fastSlotExponent, ho, Pi.smul_apply, smul_eq_mul]
    rw [hrow1, mul_zero]
  | inverse =>
    simp only [smallSlotExponent, fastSlotExponent]
    exact F.triangular g.ratioNode l (le_of_lt (lt_trans hl g.leading_lt_ratio))
  | thetaNode c r =>
    have hr : g.leadingNode c ≤ r := by
      by_contra hlt
      exact hslot.1 (by simpa [MixedUnbalancedGeometry.clockRow] using
        g.leading_before c r (lt_of_not_ge hlt))
    have hlr : l ≤ r := le_trans (le_of_lt (hlead_c c)) hr
    simp only [smallSlotExponent, fastSlotExponent, Pi.sub_apply]
    rw [F.triangular (g.leadingNode c) l (le_of_lt (hlead_c c)), F.triangular r l hlr, sub_self]
  | thetaOrdinary c =>
    simp only [smallSlotExponent, fastSlotExponent]
    exact F.triangular (g.leadingNode c) l (le_of_lt (hlead_c c))
  | leadInverse c =>
    simp only [smallSlotExponent, fastSlotExponent]
    exact F.triangular (g.leadingNode c) l (le_of_lt (hlead_c c))

/-- The root slot at the point `x` is the shift monomial times the ordinary factor. -/
private theorem smallSlotBall_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) (s : FastSlotIndex g) :
    ((smallBasePres g Y ν hν).pointAt 0 x).1 (fastSlotEquiv g s) =
      Complex.exp (-∑ l : Fin m, (smallSlotExponent g ν s.1 l : ℂ) * flagScales E x l) *
        smallSlotFactor g Y ν s.1 (complexOrdinaryPart x) := by
  have h0 : ((smallBasePres g Y ν hν).pointAt 0 x).1 (fastSlotEquiv g s) =
      (smallBasePres g Y ν hν).argument (fastSlotEquiv g s) x := by
    simp [FlagPresentation.pointAt, FlagPresentation.Early]
  rw [h0]
  change flagShiftFrom E 0 (smallSlotExponent g ν
      ((fastSlotEquiv g).symm (fastSlotEquiv g s)).1) x *
    smallSlotFactor g Y ν
      ((fastSlotEquiv g).symm (fastSlotEquiv g s)).1 (complexOrdinaryPart x) = _
  rw [(fastSlotEquiv g).symm_apply_apply]
  rfl

/-- The shift monomial of the small slots moves by at most `exp (∑ |e_l|)` when the scales move by at most `1`
in the entries from the leading node of the dominant clock on. -/
private theorem smallSlotBall_norm_exp_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (s : FastSlotIndex g) {x₀ x : ComplexSpace (n + k)}
    (hZ : ∀ l : Fin m, g.leadingNode 0 ≤ l →
      ‖flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l‖ ≤ 1) :
    ‖Complex.exp (-∑ l : Fin m, (smallSlotExponent g ν s.1 l : ℂ) * flagScales (fastExtension D) x l)‖ ≤
      Real.exp (∑ l : Fin m, |smallSlotExponent g ν s.1 l|) *
        ‖Complex.exp (-∑ l : Fin m, (smallSlotExponent g ν s.1 l : ℂ) *
          flagScales (fastExtension D) x₀ l)‖ := by
  have hsplit : (-∑ l : Fin m, (smallSlotExponent g ν s.1 l : ℂ) * flagScales (fastExtension D) x l) =
      (-∑ l : Fin m, (smallSlotExponent g ν s.1 l : ℂ) *
        (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)) +
      (-∑ l : Fin m, (smallSlotExponent g ν s.1 l : ℂ) * flagScales (fastExtension D) x₀ l) := by
    rw [← neg_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hsplit, Complex.exp_add, norm_mul, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  calc
    (-∑ l : Fin m, (smallSlotExponent g ν s.1 l : ℂ) *
        (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)).re
      ≤ ‖-∑ l : Fin m, (smallSlotExponent g ν s.1 l : ℂ) *
        (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)‖ :=
        Complex.re_le_norm _
    _ = ‖∑ l : Fin m, (smallSlotExponent g ν s.1 l : ℂ) *
        (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)‖ := norm_neg _
    _ ≤ ∑ l : Fin m, ‖(smallSlotExponent g ν s.1 l : ℂ) *
        (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ l : Fin m, |smallSlotExponent g ν s.1 l| := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hl : l < g.leadingNode 0
      · simp [smallSlotBall_exponent_zero g ν s hl]
      · exact mul_le_of_le_one_right (abs_nonneg _) (hZ l (not_lt.mp hl))

/-- The root slots of a small presentation at a point whose ordinary part lies in the doubled closed chart ball are at
most a constant times the exponential parts of the slots at a center whose scales from the leading node of `L` on
are within `1` of the point's. Source: `08-mixed.tex:105–127,1130–1135`. -/
theorem small_slot_ball_bound {G : MixedTreeCoefficients S} {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ K₂ : ℝ, 1 ≤ K₂ ∧ ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) →
      (∀ l : Fin m, g.leadingNode 0 ≤ l →
        ‖flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l‖ ≤ 1) →
      ∀ s : FastSlotIndex g,
        ‖((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).1 (fastSlotEquiv g s)‖ ≤
          K₂ * ‖Complex.exp (-∑ l : Fin m, (smallSlotExponent g ν s.1 l : ℂ) * flagScales (fastExtension D) x₀ l)‖ := by
  obtain ⟨K_fac, hK_fac1, hK_fac⟩ := smallSlotBall_factor_bound g κ ν
  have hE_nonneg : 0 ≤ ∑ s : FastSlotIndex g, ∑ l : Fin m, |smallSlotExponent g ν s.1 l| :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  refine ⟨K_fac * Real.exp (∑ s : FastSlotIndex g, ∑ l : Fin m, |smallSlotExponent g ν s.1 l|),
    one_le_mul_of_one_le_of_one_le hK_fac1 (Real.one_le_exp hE_nonneg), ?_⟩
  intro x₀ x hx_ord hZ s
  have hfac := hK_fac (complexOrdinaryPart x) hx_ord s
  have hexp_le : Real.exp (∑ l : Fin m, |smallSlotExponent g ν s.1 l|) ≤
      Real.exp (∑ s' : FastSlotIndex g, ∑ l : Fin m, |smallSlotExponent g ν s'.1 l|) := by
    apply Real.exp_le_exp.mpr
    exact Finset.single_le_sum
      (f := fun s' : FastSlotIndex g => ∑ l : Fin m, |smallSlotExponent g ν s'.1 l|)
      (fun s' _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ s)
  have hpert := smallSlotBall_norm_exp_le g ν s hZ
  rw [smallSlotBall_pointAt_zero g (fastChartData A) ν hν x s, norm_mul]
  calc
    ‖Complex.exp (-∑ l : Fin m, (smallSlotExponent g ν s.1 l : ℂ) * flagScales (fastExtension D) x l)‖ *
        ‖smallSlotFactor g (fastChartData A) ν s.1 (complexOrdinaryPart x)‖
      ≤ (Real.exp (∑ s' : FastSlotIndex g, ∑ l : Fin m, |smallSlotExponent g ν s'.1 l|) *
          ‖Complex.exp (-∑ l : Fin m, (smallSlotExponent g ν s.1 l : ℂ) *
            flagScales (fastExtension D) x₀ l)‖) * K_fac :=
        mul_le_mul (hpert.trans (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _))) hfac
          (norm_nonneg _) (by positivity)
    _ = K_fac * Real.exp (∑ s' : FastSlotIndex g, ∑ l : Fin m, |smallSlotExponent g ν s'.1 l|) *
          ‖Complex.exp (-∑ l : Fin m, (smallSlotExponent g ν s.1 l : ℂ) *
            flagScales (fastExtension D) x₀ l)‖ := by ring

end Hilbert16.MixedLayers
