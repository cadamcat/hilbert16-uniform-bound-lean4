import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.OneRateLayers.ChartRestriction
/-!
# The unit of the retained ratio at test inputs
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The argument of the exponential of a complex number is at most the size of its imaginary part. -/
private theorem abs_arg_exp_le_abs_im (w : ℂ) : |Complex.arg (Complex.exp w)| ≤ |w.im| := by
  have h : Complex.exp w = ((Real.exp w.re : ℝ) : ℂ) *
      (Complex.cos (w.im : ℂ) + Complex.sin (w.im : ℂ) * Complex.I) := by
    rw [Complex.exp_eq_exp_re_mul_sin_add_cos, Complex.ofReal_exp]
  rw [h, Complex.arg_real_mul _ (Real.exp_pos _)]
  by_cases hθ : w.im ∈ Set.Ioc (-Real.pi) Real.pi
  · exact le_of_eq (by rw [Complex.arg_cos_add_sin_mul_I hθ])
  · have hpi : Real.pi ≤ |w.im| := by
      by_cases hlo : -Real.pi < w.im
      · have hhi : Real.pi < w.im := by
          by_contra hc
          exact hθ ⟨hlo, not_lt.1 hc⟩
        exact hhi.le.trans (le_abs_self _)
      · exact le_abs.2 (Or.inr (by linarith [not_lt.1 hlo]))
    exact (Complex.abs_arg_le_pi _).trans hpi

/-- The unit of the retained ratio is bounded above and below at the test inputs, and its argument is below any
prescribed multiple of the angular phase at ready room points. Source: `08-mixed.tex:120–140`. -/
theorem smallRatioUnit_shape {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G) (j : Fin m) (hjk : j ≤ g.ratioNode) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (W : PacketRequest m n k b) (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (ε : ℝ), 0 < ε →
        ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
          ∀ T : PacketTest F n b W,
            ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos)
              ((fastExtension D).restrict κ.radius κ.radius_pos).domain M pw εm T →
            ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
              c₀ ≤ ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart (T.input z))‖ ∧
              ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart (T.input z))‖ ≤ c₀⁻¹ ∧
              |Complex.arg (g.ratioUnit (fastExtension D) (complexOrdinaryPart (T.input z)))| ≤
                ε * |z.im| * T.path.rate g.ratioNode z.re := by
  have hother : otherMixedClock (0 : Fin 2) = 1 := by simp [otherMixedClock]
  have hp0 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hp1 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hp0' : g.leadingCoeff 1 ≠ 0 := hp0.ne'
  have hp1' : g.leadingCoeff 0 ≠ 0 := hp1.ne'
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = g.leadingCoeff 0 / g.leadingCoeff 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = g.leadingCoeff 1 / g.leadingCoeff 0 := ⟨_, rfl⟩
  have hpq : 0 < p := by rw [hp]; exact div_pos hp1 hp0
  have hqp : 0 < q := by rw [hq]; exact div_pos hp0 hp1
  have hpq1 : p * q = 1 := by rw [hp, hq]; field_simp
  have hc0 : 0 < min p q * Real.exp (-3 * κ.backgroundBound) :=
    mul_pos (lt_min hpq hqp) (Real.exp_pos _)
  have hexp : Real.exp (3 * κ.backgroundBound) * Real.exp (-3 * κ.backgroundBound) = 1 := by
    have h0 : 3 * κ.backgroundBound + -3 * κ.backgroundBound = 0 := by ring
    rw [← Real.exp_add, h0, Real.exp_zero]
  refine ⟨min p q * Real.exp (-3 * κ.backgroundBound), hc0, ?_⟩
  intro W M pw εm ε hε
  set R : ℝ := max (3 * M / ε) (Real.pi / ε) with hRdef
  refine ⟨⟨[(RateExpression.logarithm g.ratioNode, max 1 (M * R))]⟩, ?_, ?_⟩
  · intro e he
    simp at he
    subst he
    exact Or.inl ⟨g.ratioNode, rfl⟩
  · intro T hT sign z hz hready
    obtain ⟨h1, -, -, -, -, h6, -, h8, -, -, -, -, -⟩ := hT
    have hstart : (T.geometry.room sign j).start < z.re := hz.1
    have hMpos : 0 < M := lt_of_lt_of_le T.geometry.constant_positive h8
    have hR0 : 0 ≤ R := le_trans (div_nonneg (by linarith) hε.le) (le_max_left _ _)
    have hR1 : 3 * M ≤ R * ε := (div_le_iff₀ hε).1 (le_max_left _ _)
    have hR2 : Real.pi ≤ R * ε := (div_le_iff₀ hε).1 (le_max_right _ _)
    have hlog : M * R ≤ T.path.referenceLog g.ratioNode z.re :=
      le_trans (le_max_right _ _) (hready (RateExpression.logarithm g.ratioNode, max 1 (M * R)) (by simp))
    have hrate : R ≤ T.path.rate g.ratioNode z.re := by
      refine le_trans ?_ (T.geometry.real_rate_bounds sign j g.ratioNode z.re hstart).1
      rw [le_div_iff₀ T.geometry.constant_positive]
      nlinarith [mul_le_mul_of_nonneg_left h8 hR0]
    have hx : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
      funext i
      simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
    have hunit : g.ratioUnit (fastExtension D) (complexOrdinaryPart (T.input z)) =
        (p : ℂ) * Complex.exp ((fastExtension D).background (T.ordinary.value z) (g.leadingNode 0) -
          (fastExtension D).background (T.ordinary.value z) (g.leadingNode 1) -
          (fastExtension D).background (T.ordinary.value z) g.ratioNode) := by
      rw [hx, hp]
      simp only [MixedUnbalancedGeometry.ratioUnit, hother]
    have hxball : T.ordinary.value z ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
      Metric.closedBall_subset_closedBall (by linarith [κ.radius_pos])
        (Metric.ball_subset_closedBall
          (FlagChartExtension.restrict_domain (fastExtension D) κ.radius κ.radius_pos (h1 sign j z hz)))
    have hBnd : ∀ l, ‖(fastExtension D).background (T.ordinary.value z) l‖ ≤ κ.backgroundBound :=
      fun l => κ.ball_background _ hxball l
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = (fastExtension D).background (T.ordinary.value z) (g.leadingNode 0) -
        (fastExtension D).background (T.ordinary.value z) (g.leadingNode 1) -
        (fastExtension D).background (T.ordinary.value z) g.ratioNode := ⟨_, rfl⟩
    rw [hunit, ← hw]
    have hwre : -3 * κ.backgroundBound ≤ w.re ∧ w.re ≤ 3 * κ.backgroundBound := by
      have a1 := abs_le.1 ((Complex.abs_re_le_norm _).trans (hBnd (g.leadingNode 0)))
      have a0 := abs_le.1 ((Complex.abs_re_le_norm _).trans (hBnd (g.leadingNode 1)))
      have ar := abs_le.1 ((Complex.abs_re_le_norm _).trans (hBnd g.ratioNode))
      rw [hw, Complex.sub_re, Complex.sub_re]
      constructor <;> linarith [a1.1, a1.2, a0.1, a0.2, ar.1, ar.2]
    have hnorm : ‖(p : ℂ) * Complex.exp w‖ = p * Real.exp w.re := by
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hpq.le]
    rw [hnorm, Complex.arg_real_mul _ hpq]
    refine ⟨?_, ?_, ?_⟩
    · exact mul_le_mul (min_le_left _ _) (Real.exp_le_exp.2 hwre.1) (Real.exp_pos _).le hpq.le
    · rw [← one_div, le_div_iff₀ hc0]
      calc p * Real.exp w.re * (min p q * Real.exp (-3 * κ.backgroundBound))
          ≤ p * Real.exp (3 * κ.backgroundBound) * (min p q * Real.exp (-3 * κ.backgroundBound)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hwre.2) hpq.le) hc0.le
        _ = (p * min p q) * (Real.exp (3 * κ.backgroundBound) * Real.exp (-3 * κ.backgroundBound)) := by
            ring
        _ = p * min p q := by rw [hexp, mul_one]
        _ ≤ p * q := mul_le_mul_of_nonneg_left (min_le_right _ _) hpq.le
        _ = 1 := hpq1
    · by_cases hzim : |z.im| ≤ 1
      · have hdr : ∀ l, ‖(fastExtension D).background (T.ordinary.value z) l -
            (T.path.referenceBackground z.re l : ℂ)‖ ≤ M * |z.im| :=
          fun l => h6 sign j z hz hzim l
        have hImB : ∀ l, |((fastExtension D).background (T.ordinary.value z) l).im| ≤ M * |z.im| := by
          intro l
          have h := (Complex.abs_im_le_norm _).trans (hdr l)
          simpa using h
        have hwim : |w.im| ≤ 3 * M * |z.im| := by
          have a1 := abs_le.1 (hImB (g.leadingNode 0))
          have a0 := abs_le.1 (hImB (g.leadingNode 1))
          have ar := abs_le.1 (hImB g.ratioNode)
          rw [hw, Complex.sub_im, Complex.sub_im, abs_le]
          constructor <;> linarith [a1.1, a1.2, a0.1, a0.2, ar.1, ar.2]
        calc |Complex.arg (Complex.exp w)| ≤ |w.im| := abs_arg_exp_le_abs_im w
          _ ≤ 3 * M * |z.im| := hwim
          _ ≤ R * ε * |z.im| := mul_le_mul_of_nonneg_right hR1 (abs_nonneg _)
          _ = ε * |z.im| * R := by ring
          _ ≤ ε * |z.im| * T.path.rate g.ratioNode z.re :=
              mul_le_mul_of_nonneg_left hrate (mul_nonneg hε.le (abs_nonneg _))
      · have h1z : 1 ≤ |z.im| := le_of_lt (not_le.1 hzim)
        have hεr : 0 ≤ ε * T.path.rate g.ratioNode z.re := mul_nonneg hε.le (hR0.trans hrate)
        calc |Complex.arg (Complex.exp w)| ≤ Real.pi := Complex.abs_arg_le_pi _
          _ ≤ R * ε := hR2
          _ = ε * R := mul_comm _ _
          _ ≤ ε * T.path.rate g.ratioNode z.re := mul_le_mul_of_nonneg_left hrate hε.le
          _ ≤ ε * T.path.rate g.ratioNode z.re * |z.im| := le_mul_of_one_le_right hεr h1z
          _ = ε * |z.im| * T.path.rate g.ratioNode z.re := by ring

end Hilbert16.MixedLayers
