import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.BandScalePhase
import Hilbert16.MixedLayers.Weighted.Pending.FastDetuningDecay
import Hilbert16.MixedLayers.Weighted.Pending.FastDetuningEarly
import Hilbert16.MixedLayers.Weighted.Pending.FastExtraWeightBound
import Hilbert16.MixedLayers.Weighted.Pending.FastFactorBound
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleSeparation
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioShape
import Hilbert16.MixedLayers.Weighted.Pending.LogSpeedScaleLater
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmallBox
/-!
# The damping argument is much smaller than the pole separation on the meromorphic bands
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- On a meromorphic band the damping argument at the evaluated room points of any test whose rooms lie in the chart
domain is at most any fixed fraction of a pole separation of the retained ratio, beyond thresholds depending on that
fraction. Source: `08-mixed.tex:129–140,579–613,646–651,941–944,1009–1032`. -/
theorem fastPreChart_pole_detuning (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m), g.leadingNode 1 < j → j ≤ g.ratioNode →
      ∀ (W : PacketRequest m n k b), 2 + fastExtraWeight g ≤ W.minimumSideWeight →
        ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (eps : ℝ), 0 < eps →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
            ∀ T : PacketTest F n b W,
              ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
                ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
                  ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                    ∃ delta : ℝ, 0 < delta ∧
                      (fastPoleLattices S ν).Separated
                        ((fastPoleRatio g (fastExtension D)).value
                          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val (T.input z))) delta ∧
                      fastDetuning g (fastChartData A) (fastOmega_pos S) ν hν j.val (T.input z) ≤ eps * delta := by
  intro ν hν j hj hjr W hW M pw εm eps heps
  let l₀ := g.leadingNode (otherMixedClock 1)
  obtain ⟨a₀, H₁, ha₀, hH₁, h₁⟩ :=
    fastPreChart_pole_separation h g Φ κ ν hν j hj hjr W hW M pw εm
  by_cases hjl : j ≤ l₀
  · obtain ⟨c₀, Kd, H₂, hc₀, hH₂, h₂⟩ :=
      fastPreChart_detuning_decay g Φ κ ν hν j hjl W hW M pw εm
    obtain ⟨H₃, hH₃, h₃⟩ :=
      log_rate_le_scale_of_le j l₀ hjl W M pw εm (c₀ / 2) (by positivity)
    let R₀ := 2 * (Kd - Real.log (eps * a₀)) / c₀
    obtain ⟨H₄, hH₄, h₄⟩ := bandScale_phase j l₀ hjl W M pw εm R₀
    let H := thresholdJoin H₁ (thresholdJoin H₂ (thresholdJoin H₃ H₄))
    refine ⟨H, thresholdJoin_comparisons hH₁
      (thresholdJoin_comparisons hH₂ (thresholdJoin_comparisons hH₃ hH₄)), ?_⟩
    intro T hT sign z hz hready hrooms
    have hc := hT.testControls
    simp only [H, ready_thresholdJoin] at hready
    obtain ⟨hr₁, hr₂, hr₃, hr₄⟩ := hready
    have hrateLower := (T.geometry.real_rate_bounds sign j l₀ z.re hz.1).1
    have hreference := T.geometry.reference_positive sign j l₀ z.re hz.1
    have hconstant := T.geometry.constant_positive
    have hratePos : 0 < T.path.rate l₀ z.re := by
      have hbase : 0 < T.path.referenceLog l₀ z.re / T.geometry.constant :=
        div_pos (by linarith) hconstant
      exact lt_of_lt_of_le hbase hrateLower
    let delta := a₀ / (2 + T.path.rate l₀ z.re)
    have hden : 0 < 2 + T.path.rate l₀ z.re := by linarith
    have hdelta : 0 < delta := by
      dsimp [delta]
      exact div_pos ha₀ hden
    refine ⟨delta, hdelta, ?_, ?_⟩
    · exact h₁ T hT sign z hz hr₁ hrooms
    · have hdecay := h₂ T hT hrooms sign z hz hr₂
      have hlogRate := h₃ T hc sign z hz hr₃
      have hscale := h₄ T hc sign z hz hr₄
      let Z := ((T.geometry.determination sign j).scale l₀ z).re
      have hscaleMargin : 2 * (Kd - Real.log (eps * a₀)) ≤ c₀ * Z := by
        calc
          2 * (Kd - Real.log (eps * a₀)) = c₀ * R₀ := by
            dsimp [R₀]
            field_simp [ne_of_gt hc₀]
          _ ≤ c₀ * Z := by
            dsimp [Z]
            exact mul_le_mul_of_nonneg_left hscale.1 hc₀.le
      have harg : Kd - c₀ * Z ≤ Real.log (eps * a₀) - Real.log (2 + T.path.rate l₀ z.re) := by
        nlinarith
      have hepsa : 0 < eps * a₀ := mul_pos heps ha₀
      have hlogDelta : Real.log (eps * delta) =
          Real.log (eps * a₀) - Real.log (2 + T.path.rate l₀ z.re) := by
        rw [show eps * delta = (eps * a₀) / (2 + T.path.rate l₀ z.re) by
          dsimp [delta]
          ring]
        rw [Real.log_div (ne_of_gt hepsa) (ne_of_gt hden)]
      have hexp : Real.exp (Kd - c₀ * Z) ≤ eps * delta := by
        calc
          Real.exp (Kd - c₀ * Z) ≤ Real.exp (Real.log (eps * delta)) :=
            Real.exp_le_exp.mpr (harg.trans_eq hlogDelta.symm)
          _ = eps * delta := Real.exp_log (mul_pos heps hdelta)
      calc
        fastDetuning g (fastChartData A) (fastOmega_pos S) ν hν j.val (T.input z) ≤
            Real.exp (Kd - c₀ * ((T.geometry.determination sign j).scale l₀ z).re) := hdecay
        _ = Real.exp (Kd - c₀ * Z) := by rfl
        _ ≤ eps * delta := hexp
  · have hlt : l₀ < j := lt_of_not_ge hjl
    refine ⟨H₁, hH₁, ?_⟩
    intro T hT sign z hz hready hrooms
    have hrateLower := (T.geometry.real_rate_bounds sign j l₀ z.re hz.1).1
    have hreference := T.geometry.reference_positive sign j l₀ z.re hz.1
    have hconstant := T.geometry.constant_positive
    have hratePos : 0 < T.path.rate l₀ z.re := by
      have hbase : 0 < T.path.referenceLog l₀ z.re / T.geometry.constant :=
        div_pos (by linarith) hconstant
      exact lt_of_lt_of_le hbase hrateLower
    let delta := a₀ / (2 + T.path.rate l₀ z.re)
    have hden : 0 < 2 + T.path.rate l₀ z.re := by linarith
    have hdelta : 0 < delta := by
      dsimp [delta]
      exact div_pos ha₀ hden
    have hltVal : l₀.val < j.val := by
      simpa only [Fin.lt_def] using hlt
    have hzero := fastDetuning_eq_zero_of_early (d := 1) g (fastChartData A)
      (fastOmega_pos S) ν hν j.val hltVal (T.input z)
    refine ⟨delta, hdelta, ?_, ?_⟩
    · exact h₁ T hT sign z hz hready hrooms
    · rw [hzero]
      positivity

end Hilbert16.MixedLayers
