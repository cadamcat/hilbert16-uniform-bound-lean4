import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.PlanChartControlled
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
/-! # The positive clock comparison for cosine cutoff sources -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The ordinary remainder of either clock is bounded on the inner chart ball. -/
theorem ordinary_clock_bound (X : MixedWeightedChart word A) (q : Fin 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Metric.ball (complexify b) X.radius,
      ‖(X.baseData.clock q).value x‖ ≤ B := by
  have hinside : Metric.closedBall (complexify b) (2 * X.radius) ⊆
      (X.baseData.clock q).domain := by
    intro x hx
    have hx' := X.ball_inside
      (Metric.closedBall_subset_ball (by linarith [X.radius_pos]) hx)
    fin_cases q
    · exact hx'.1.1.2
    · exact hx'.1.2
  obtain ⟨B, hB⟩ := (isCompact_closedBall (complexify b) (2 * X.radius)).exists_bound_of_continuousOn
    ((X.baseData.clock q).analytic.continuousOn.mono hinside)
  refine ⟨max 0 B, le_max_left _ _, fun x hx => ?_⟩
  exact (hB x (Metric.ball_subset_closedBall
    (Metric.ball_subset_ball (by linarith [X.radius_pos]) hx))).trans
    (le_max_right _ _)

/-- The constant comparing a cosine node with its primary clock is chosen before any
neighbouring-bin decay constants. -/
theorem source_clock_comparison (X : MixedWeightedChart word A)
    (j node l : Fin m) (hsrc : X.sourceMechanism j.val = some (node, some l))
    (W : PacketRequest m n k b) (hW : 2 + X.extraWeight ≤ W.minimumSideWeight)
    (M : ℝ) (pw : ℕ) (εm : VanishingModulus) :
    ∃ Kr : ℝ, 0 < Kr ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest X.extension X.boxRoom M pw εm T → ChartTestRooms X.extension T →
        ∀ sign z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          (flagScales X.baseExtension (T.input z) l).re ≤
            Kr * (Kr + (flagComplexClock X.baseExtension
              (A.clockExpression (otherMixedClock X.poleDominant))
              (X.baseData.clock (otherMixedClock X.poleDominant)) (T.input z)).re) := by
  obtain ⟨p, hprimary, hc, hbefore, hreserve⟩ := X.source_cos_clock j node l hsrc
  obtain ⟨B, hB, hbound⟩ := ordinary_clock_bound X (otherMixedClock X.poleDominant)
  obtain ⟨H, hH, hdom⟩ := chart_primary_dominance_of_start (C := D)
    (A.primary p).coefficient l hc hbefore M pw εm
  let a₀ : ℝ := 2 / (A.primary p).coefficient l
  let Kr : ℝ := max 1 (max a₀ B)
  have hKr1 : 1 ≤ Kr := le_max_left _ _
  have haKr : a₀ ≤ Kr := (le_max_left _ _).trans (le_max_right _ _)
  have hBKr : B ≤ Kr := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Kr, zero_lt_one.trans_le hKr1, H, hH, ?_⟩
  intro T hcontrol hrooms sign z hz hready
  rcases hcontrol with ⟨hbox, hbg, him, hjets, hderiv, hdrift, hfree,
    hM, hbuffer, hpolylog, herror, href, hord⟩
  have hjl : j ≤ l := (X.sourceMechanism_spec j node (some l) hsrc).2.2.2 l rfl
  have hweight : 2 + 4 * ∑ s, |if s = l then 0 else
      (A.primary p).coefficient s / (A.primary p).coefficient l| ≤ T.geometry.sideWeight := by
    have hw := hW.trans T.side_weight_guard
    linarith
  have hdominance := hdom X.extension T hrooms hweight hM hbuffer hpolylog
    herror sign j z hjl hz hready
  let Z := fun s => (T.geometry.determination sign j).scale s z
  let R := flagComplexClock X.baseExtension
    (A.clockExpression (otherMixedClock X.poleDominant))
    (X.baseData.clock (otherMixedClock X.poleDominant)) (T.input z)
  let o := (X.baseData.clock (otherMixedClock X.poleDominant)).value (T.ordinary.value z)
  have hscale (s : Fin m) : flagScales X.baseExtension (T.input z) s = Z s := by
    exact flagScales_input_eq_scale X.extension T hz (hrooms.1 sign j z hz) s
  have hordinary : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext s
    simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
  have hcoeff : clockCoefficients (A.clockExpression (otherMixedClock X.poleDominant)) =
      (A.primary p).coefficient := by
    rw [hprimary]
    rfl
  have hR : R = (∑ s, ((A.primary p).coefficient s : ℂ) * Z s) + o := by
    dsimp only [R, flagComplexClock]
    rw [hcoeff, hordinary]
    simpa only [hscale, o]
  have ho : ‖o‖ ≤ B := hbound _ (X.boxRoom_sub (hbox sign j z hz)).2
  have hoLower : -B ≤ o.re := (abs_le.mp ((Complex.abs_re_le_norm o).trans ho)).1
  have hZ : 0 ≤ (Z l).re := by
    have hlog := T.geometry.reference_positive sign j l z.re hz.1
    have hbuffer := T.geometry.retained_buffer sign j l z hjl hz
    exact (div_pos (Real.exp_pos _) (pow_pos (by linarith) _)).le.trans hbuffer
  have hmain : (A.primary p).coefficient l / 2 * (Z l).re ≤ R.re + B := by
    rw [hR, Complex.add_re]
    linarith
  have hRB : 0 ≤ R.re + B := (mul_nonneg (by linarith [hc]) hZ).trans hmain
  have hleading : (Z l).re ≤ a₀ * (R.re + B) := by
    have hid : a₀ * ((A.primary p).coefficient l / 2) = 1 := by
      dsimp [a₀]
      field_simp [hc.ne']
    have h := mul_le_mul_of_nonneg_left hmain (by dsimp [a₀]; positivity : 0 ≤ a₀)
    rw [← mul_assoc, hid, one_mul] at h
    exact h
  rw [hscale l]
  change (Z l).re ≤ Kr * (Kr + R.re)
  calc
    (Z l).re ≤ a₀ * (R.re + B) := hleading
    _ ≤ Kr * (R.re + B) := mul_le_mul_of_nonneg_right haKr hRB
    _ ≤ Kr * (Kr + R.re) :=
      mul_le_mul_of_nonneg_left (by linarith) (zero_lt_one.trans_le hKr1).le

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
