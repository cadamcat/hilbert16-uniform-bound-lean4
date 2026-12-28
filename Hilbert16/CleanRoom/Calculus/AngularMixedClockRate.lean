import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.WeightedCurves.OverlayGoodColumns
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.ClockComparison
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
/-! # The mixed clock comparison before family controls

The positive coefficient of the selected clock and the bound of its
ordinary remainder fix the comparison number. The family controls
enter only in the threshold for primary dominance.
Source: 08-mixed.tex:111–117,1185–1188; 04-calculus.tex:42–77.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The clock comparison coefficient is chosen on the chart alone. -/
theorem source_clock_comparison_fixed (X : MixedWeightedChart word A)
    (j node l : Fin m) (hsrc : X.sourceMechanism j.val = some (node, some l))
    :
    ∃ Kr : ℝ, 0 < Kr ∧ ∀ (W : PacketRequest m n k b), 2 + X.extraWeight ≤ W.minimumSideWeight →
      ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus), ∃ H : RateThreshold m,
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
  let a₀ : ℝ := 2 / (A.primary p).coefficient l
  let Kr : ℝ := max 1 (max a₀ B)
  have hKr1 : 1 ≤ Kr := le_max_left _ _
  have haKr : a₀ ≤ Kr := (le_max_left _ _).trans (le_max_right _ _)
  have hBKr : B ≤ Kr := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Kr, zero_lt_one.trans_le hKr1, ?_⟩
  intro W hW M pw εm
  obtain ⟨H, hH, hdom⟩ := chart_primary_dominance_of_start (C := D)
    (A.primary p).coefficient l hc hbefore M pw εm
  refine ⟨H, hH, ?_⟩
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

/-- At each band the same comparison number pays every cosine-source read. -/
theorem source_clock_inputs_fixed (X : MixedWeightedChart word A) (j : Fin m) :
    ∃ Kr : ℝ, 0 < Kr ∧ ∀ (W : PacketRequest m n k b), 2 + X.extraWeight ≤ W.minimumSideWeight →
      ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus), ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest X.extension X.boxRoom M pw εm T → ChartTestRooms X.extension T →
        ∀ sign z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          ∀ node l, X.sourceMechanism j.val = some (node, some l) →
            (flagScales X.baseExtension (T.input z) l).re ≤
              Kr * (Kr + (flagComplexClock X.baseExtension
                (A.clockExpression (otherMixedClock X.poleDominant))
                (X.baseData.clock (otherMixedClock X.poleDominant)) (T.input z)).re) := by
  classical
  by_cases hc : ∃ node l, X.sourceMechanism j.val = some (node, some l)
  · obtain ⟨node, l, hsrc⟩ := hc
    obtain ⟨Kr, hKr, clock⟩ := source_clock_comparison_fixed X j node l hsrc
    refine ⟨Kr, hKr, ?_⟩
    intro W hW M pw εm
    obtain ⟨H, hH, hclock⟩ := clock W hW M pw εm
    refine ⟨H, hH, ?_⟩
    intro T hcontrol hrooms sign z hz hready node' l' hsrc'
    have hpair : (node', some l') = (node, some l) := Option.some.inj (hsrc'.symm.trans hsrc)
    have hl : l' = l := Option.some.inj (congrArg Prod.snd hpair)
    subst l'
    exact hclock T hcontrol hrooms sign z hz hready
  · refine ⟨1, one_pos, ?_⟩
    intro W _ M pw εm
    refine ⟨⟨[]⟩, ?_, ?_⟩
    · intro e he
      simp at he
    · intro T hcontrol hrooms sign z hz hready node l hsrc
      exact (hc ⟨node, l, hsrc⟩).elim

#print axioms source_clock_inputs_fixed

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
