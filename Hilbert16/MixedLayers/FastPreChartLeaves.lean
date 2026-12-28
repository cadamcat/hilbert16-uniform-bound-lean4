import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.FastBall
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastPrefixBall
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastBinTransitionEstimate
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralData
import Hilbert16.MixedLayers.Weighted.Pending.FastExtraWeightBound
import Hilbert16.MixedLayers.Weighted.Pending.FastFactorBound
import Hilbert16.MixedLayers.Weighted.Pending.FastFinalAgree
import Hilbert16.MixedLayers.Weighted.Pending.FastNeighbourClose
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleCollar
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleComplexShift
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleCrossing
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleDetuning
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleFamily
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleSweeps
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioRegular
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioShape
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.FastStageClose
import Hilbert16.MixedLayers.Weighted.Pending.FastTerminalLeaf
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmallBox
/-!
# The hard leaves of the fast-damping pre-chart

The analytic and estimate fields of the fast-damping pre-chart that need the source's arguments: the
continued passage and its leading expansion, the pole-preserving Cauchy bounds of the extractions, the
Gevrey/full and neighbouring-cutoff comparisons, the shape of the retained ratio, the real pole fields,
and the identification of the terminal coefficients with the endpoint recipe.
Source: `08-mixed.tex:519–770,771–1137,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}


/-- After the ratio transition the regular bin extractions have margin-free ball bounds. Source: `08-mixed.tex:1152–1183`. -/
theorem fastPreChart_prefix_ball (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) :
    ∀ (j : Fin m) (α : Space j.val),
      g.ratioNode.val < j.val →
        j.val < g.retirementNode.val + 1 →
          ∀ (hν : 0 ≤ weightedCharge (g.leadingNode 1) (g.leadingCoeff 1) α),
            ∃ (C₀ : ℝ) (ε₀ : ℝ) (M : ℝ) (c : ℝ),
              1 ≤ C₀ ∧
                0 < ε₀ ∧
                  0 ≤ M ∧
                    0 ≤ c ∧
                      ∀ (p : ℤ) (W s : ℝ),
                        1 ≤ W →
                          0 ≤ s →
                            ∀
                              x₀ ∈
                                (((fastBasePres g (fastChartData A) (fastOmega_pos S)
                                              (weightedCharge (g.leadingNode 1)
                                                (g.leadingCoeff 1) α)
                                              hν).withRoomValue
                                          (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                                            (weightedCharge (g.leadingNode 1)
                                              (g.leadingCoeff 1) α)
                                            (bandStage g.ratioNode j.val) p)
                                          (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                            κ.parameter
                                            (weightedCharge (g.leadingNode 1)
                                              (g.leadingCoeff 1) α)
                                            (bandStage g.ratioNode j.val) p)
                                          (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey
                                            (weightedCharge (g.leadingNode 1)
                                              (g.leadingCoeff 1) α)
                                            (bandStage g.ratioNode j.val) p)
                                          (AnalyticOnNhd.mono
                                            (fastValue_analytic_wide g Φ κ word
                                              (weightedCharge (g.leadingNode 1)
                                                (g.leadingCoeff 1) α)
                                              (bandStage g.ratioNode j.val) p)
                                            (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                              κ.parameter
                                              (weightedCharge (g.leadingNode 1)
                                                (g.leadingCoeff 1) α)
                                              (bandStage g.ratioNode j.val) p))).restrictBall
                                      κ.radius κ.radius_pos).extractDomain
                                  j.val,
                              binModulus (fastExtension D) g.ratioNode x₀ ∈ binRange p →
                                (∀ (l : Fin m), j ≤ l → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
                                  (∀ (l : Fin m), j ≤ l → |(flagScales (fastExtension D) x₀ l).re| ≤ s) →
                                    AnalyticOnNhd ℂ
                                        (((fastBasePres g (fastChartData A) (fastOmega_pos S)
                                                  (weightedCharge (g.leadingNode 1)
                                                    (g.leadingCoeff 1) α)
                                                  hν).withRoomValue
                                              (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                                κ.parameter
                                                (weightedCharge (g.leadingNode 1)
                                                  (g.leadingCoeff 1) α)
                                                (bandStage g.ratioNode j.val) p)
                                              (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                                κ.parameter
                                                (weightedCharge (g.leadingNode 1)
                                                  (g.leadingCoeff 1) α)
                                                (bandStage g.ratioNode j.val) p)
                                              (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey
                                                (weightedCharge (g.leadingNode 1)
                                                  (g.leadingCoeff 1) α)
                                                (bandStage g.ratioNode j.val) p)
                                              (AnalyticOnNhd.mono
                                                (fastValue_analytic_wide g Φ κ word
                                                  (weightedCharge (g.leadingNode 1)
                                                    (g.leadingCoeff 1) α)
                                                  (bandStage g.ratioNode j.val) p)
                                                (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                                  κ.parameter
                                                  (weightedCharge (g.leadingNode 1)
                                                    (g.leadingCoeff 1) α)
                                                  (bandStage g.ratioNode j.val) p))).extract
                                          j.val (LT.lt.le j.isLt) α)
                                        (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
                                      ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
                                        ‖((fastBasePres g (fastChartData A) (fastOmega_pos S)
                                                      (weightedCharge (g.leadingNode 1)
                                                        (g.leadingCoeff 1) α)
                                                      hν).withRoomValue
                                                  (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                                    κ.parameter
                                                    (weightedCharge (g.leadingNode 1)
                                                      (g.leadingCoeff 1) α)
                                                    (bandStage g.ratioNode j.val) p)
                                                  (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                                    κ.parameter
                                                    (weightedCharge (g.leadingNode 1)
                                                      (g.leadingCoeff 1) α)
                                                    (bandStage g.ratioNode j.val) p)
                                                  (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey
                                                    (weightedCharge (g.leadingNode 1)
                                                      (g.leadingCoeff 1) α)
                                                    (bandStage g.ratioNode j.val) p)
                                                  (AnalyticOnNhd.mono
                                                    (fastValue_analytic_wide g Φ κ word
                                                      (weightedCharge (g.leadingNode 1)
                                                        (g.leadingCoeff 1) α)
                                                      (bandStage g.ratioNode j.val) p)
                                                    (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude
                                                      κ.state κ.parameter
                                                      (weightedCharge (g.leadingNode 1)
                                                        (g.leadingCoeff 1) α)
                                                      (bandStage g.ratioNode j.val) p))).extract
                                              j.val (LT.lt.le j.isLt) α x‖ ≤
                                          M * Real.exp (c * s) := by
  intro j α hl hjr hν
  have hst : bandStage g.ratioNode j.val = true := by simp [bandStage, hl]
  obtain ⟨C₀, ε₀, M, c, h1, h2, h3, h4, hb⟩ := fastPrefixBall_true g Φ κ word _ hν j.val (LT.lt.le j.isLt)
    (Nat.lt_succ_iff.mp hjr) α
  refine ⟨C₀, ε₀, M, c, h1, h2, h3, h4, ?_⟩
  rw [hst]
  exact fun p W s hW hs x₀ hx₀ hbin hWx hsx => hb p W s hW hs x₀ hx₀ hbin
    (fun l hl => hWx l (Fin.le_iff_val_le_val.mpr hl)) (fun l hl => hsx l (Fin.le_iff_val_le_val.mpr hl))

/-- On meromorphic bands the Cauchy radius and value bound retain a finite pole loss. All constants precede the bin and the positive separation parameter. Source: `08-mixed.tex:553–570,607–610,646–675,1299–1303`. -/
theorem fastPreChart_prefix_pole_ball (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) :
    ∀ (j : Fin m) (α : Space j.val),
      g.leadingNode 1 < j →
        j ≤ g.ratioNode →
          ∀ (hν : 0 ≤ weightedCharge (g.leadingNode 1) (g.leadingCoeff 1) α),
            ∃ (C₀ : ℝ) (ε₀ : ℝ) (M : ℝ) (c : ℝ) (N : ℕ),
              1 ≤ C₀ ∧
                0 < ε₀ ∧
                  0 ≤ M ∧
                    0 ≤ c ∧
                      ∀ (p : ℤ) (W s delta : ℝ),
                        1 ≤ W →
                          0 ≤ s →
                            0 < delta →
                              delta ≤ 1 →
                                ∀
                                  x₀ ∈
                                    (((fastBasePres g (fastChartData A) (fastOmega_pos S)
                                                  (weightedCharge (g.leadingNode 1)
                                                    (g.leadingCoeff 1) α)
                                                  hν).withRoomValue
                                              (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                                κ.parameter
                                                (weightedCharge (g.leadingNode 1)
                                                  (g.leadingCoeff 1) α)
                                                false p)
                                              (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                                κ.parameter
                                                (weightedCharge (g.leadingNode 1)
                                                  (g.leadingCoeff 1) α)
                                                false p)
                                              (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey
                                                (weightedCharge (g.leadingNode 1)
                                                  (g.leadingCoeff 1) α)
                                                false p)
                                              (AnalyticOnNhd.mono
                                                (fastValue_analytic_wide g Φ κ word
                                                  (weightedCharge (g.leadingNode 1)
                                                    (g.leadingCoeff 1) α)
                                                  false p)
                                                (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                                  κ.parameter
                                                  (weightedCharge (g.leadingNode 1)
                                                    (g.leadingCoeff 1) α)
                                                  false p))).restrictBall
                                          κ.radius κ.radius_pos).extractDomain
                                      j.val,
                                  binModulus (fastExtension D) g.ratioNode x₀ ∈ binRange p →
                                    (∀ (l : Fin m), j ≤ l → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
                                      (∀ (l : Fin m), j ≤ l → |(flagScales (fastExtension D) x₀ l).re| ≤ s) →
                                        (fastPoleRatio g (fastExtension D)).Regular
                                            ((fastBasePres g (fastChartData A) (fastOmega_pos S)
                                                  (weightedCharge (g.leadingNode 1)
                                                    (g.leadingCoeff 1) α)
                                                  hν).pointAt
                                              j.val x₀) →
                                          poleRatioSector (1 / 256)
                                              ((fastPoleRatio g (fastExtension D)).value
                                                ((fastBasePres g (fastChartData A) (fastOmega_pos S)
                                                      (weightedCharge (g.leadingNode 1)
                                                        (g.leadingCoeff 1) α)
                                                      hν).pointAt
                                                  j.val x₀)) →
                                            (fastPoleLattices S
                                                    (weightedCharge (g.leadingNode 1)
                                                      (g.leadingCoeff 1) α)).Separated
                                                ((fastPoleRatio g (fastExtension D)).value
                                                  ((fastBasePres g (fastChartData A) (fastOmega_pos S)
                                                        (weightedCharge (g.leadingNode 1)
                                                          (g.leadingCoeff 1) α)
                                                        hν).pointAt
                                                    j.val x₀))
                                                delta →
                                              AnalyticOnNhd ℂ
                                                  (((fastBasePres g (fastChartData A) (fastOmega_pos S)
                                                            (weightedCharge (g.leadingNode 1)
                                                              (g.leadingCoeff 1) α)
                                                            hν).withRoomValue
                                                        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                                          κ.parameter
                                                          (weightedCharge (g.leadingNode 1)
                                                            (g.leadingCoeff 1) α)
                                                          false p)
                                                        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude
                                                          κ.state κ.parameter
                                                          (weightedCharge (g.leadingNode 1)
                                                            (g.leadingCoeff 1) α)
                                                          false p)
                                                        (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey
                                                          (weightedCharge (g.leadingNode 1)
                                                            (g.leadingCoeff 1) α)
                                                          false p)
                                                        (AnalyticOnNhd.mono
                                                          (fastValue_analytic_wide g Φ κ word
                                                            (weightedCharge (g.leadingNode 1)
                                                              (g.leadingCoeff 1) α)
                                                            false p)
                                                          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot
                                                            κ.amplitude κ.state κ.parameter
                                                            (weightedCharge (g.leadingNode 1)
                                                              (g.leadingCoeff 1) α)
                                                            false p))).extract
                                                    j.val (LT.lt.le j.isLt) α)
                                                  (Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s delta)) ∧
                                                ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s delta),
                                                  ‖((fastBasePres g (fastChartData A) (fastOmega_pos S)
                                                                (weightedCharge (g.leadingNode 1)
                                                                  (g.leadingCoeff 1) α)
                                                                hν).withRoomValue
                                                            (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude
                                                              κ.state κ.parameter
                                                              (weightedCharge (g.leadingNode 1)
                                                                (g.leadingCoeff 1) α)
                                                              false p)
                                                            (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot
                                                              κ.amplitude κ.state κ.parameter
                                                              (weightedCharge (g.leadingNode 1)
                                                                (g.leadingCoeff 1) α)
                                                              false p)
                                                            (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey
                                                              (weightedCharge (g.leadingNode 1)
                                                                (g.leadingCoeff 1) α)
                                                              false p)
                                                            (AnalyticOnNhd.mono
                                                              (fastValue_analytic_wide g Φ κ word
                                                                (weightedCharge (g.leadingNode 1)
                                                                  (g.leadingCoeff 1) α)
                                                                false p)
                                                              (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot
                                                                κ.amplitude κ.state κ.parameter
                                                                (weightedCharge (g.leadingNode 1)
                                                                  (g.leadingCoeff 1) α)
                                                                false p))).extract
                                                        j.val (LT.lt.le j.isLt) α x‖ ≤
                                                    M * W ^ N * delta⁻¹ ^ N * Real.exp (c * s) := by
  intro j α _ hjk hν
  obtain ⟨C₀, ε₀, M, c, N, h1, h2, h3, h4, hb⟩ := fastPoleBall_false g Φ κ word _ hν j.val (LT.lt.le j.isLt)
    (Fin.le_iff_val_le_val.mp hjk) α
  exact ⟨C₀, ε₀, M, c, N, h1, h2, h3, h4, fun p W s δ hW hs hδ hδ1 x₀ hx₀ hbin hWx hsx hreg hsec hsep =>
    hb p W s δ hW hs hδ hδ1 x₀ hx₀ hbin (fun l hl => hWx l (Fin.le_iff_val_le_val.mpr hl))
      (fun l hl => hsx l (Fin.le_iff_val_le_val.mpr hl)) hreg hsec hsep⟩

/-- At the bands without bins: the extraction of the label's bin is holomorphic and bounded on small balls. Source: `08-mixed.tex:664–675,1138–1183`. -/
theorem fastPreChart_final_ball (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) :
    ∀ (j : Fin m) (α : Space j.val),
      g.retirementNode.val + 1 ≤ j.val →
        ∀ (hν : 0 ≤ weightedCharge (g.leadingNode 1) (g.leadingCoeff 1) α),
          ∃ (C₀ : ℝ) (ε₀ : ℝ) (M : ℝ) (c : ℝ),
            1 ≤ C₀ ∧
              0 < ε₀ ∧
                0 ≤ M ∧
                  0 ≤ c ∧
                    ∀ (W s : ℝ),
                      1 ≤ W →
                        0 ≤ s →
                          ∀
                            x₀ ∈
                              (((fastBasePres g (fastChartData A) (fastOmega_pos S)
                                            (weightedCharge (g.leadingNode 1)
                                              (g.leadingCoeff 1) α)
                                            hν).withRoomValue
                                        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                                          (weightedCharge (g.leadingNode 1)
                                            (g.leadingCoeff 1) α)
                                          true
                                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                                        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                          κ.parameter
                                          (weightedCharge (g.leadingNode 1)
                                            (g.leadingCoeff 1) α)
                                          true
                                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                                        (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey
                                          (weightedCharge (g.leadingNode 1)
                                            (g.leadingCoeff 1) α)
                                          true
                                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                                        (AnalyticOnNhd.mono
                                          (fastValue_analytic_wide g Φ κ word
                                            (weightedCharge (g.leadingNode 1)
                                              (g.leadingCoeff 1) α)
                                            true
                                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1)
                                              α))
                                          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                            κ.parameter
                                            (weightedCharge (g.leadingNode 1)
                                              (g.leadingCoeff 1) α)
                                            true
                                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1)
                                              α)))).restrictBall
                                    κ.radius κ.radius_pos).extractDomain
                                j.val,
                            (∀ (l : Fin m), j ≤ l → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
                              (∀ (l : Fin m), j ≤ l → |(flagScales (fastExtension D) x₀ l).re| ≤ s) →
                                AnalyticOnNhd ℂ
                                    (((fastBasePres g (fastChartData A) (fastOmega_pos S)
                                              (weightedCharge (g.leadingNode 1)
                                                (g.leadingCoeff 1) α)
                                              hν).withRoomValue
                                          (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                                            (weightedCharge (g.leadingNode 1)
                                              (g.leadingCoeff 1) α)
                                            true
                                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1)
                                              α))
                                          (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                            κ.parameter
                                            (weightedCharge (g.leadingNode 1)
                                              (g.leadingCoeff 1) α)
                                            true
                                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1)
                                              α))
                                          (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey
                                            (weightedCharge (g.leadingNode 1)
                                              (g.leadingCoeff 1) α)
                                            true
                                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1)
                                              α))
                                          (AnalyticOnNhd.mono
                                            (fastValue_analytic_wide g Φ κ word
                                              (weightedCharge (g.leadingNode 1)
                                                (g.leadingCoeff 1) α)
                                              true
                                              (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1)
                                                α))
                                            (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                              κ.parameter
                                              (weightedCharge (g.leadingNode 1)
                                                (g.leadingCoeff 1) α)
                                              true
                                              (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1)
                                                α)))).extract
                                      j.val (LT.lt.le j.isLt) α)
                                    (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
                                  ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
                                    ‖((fastBasePres g (fastChartData A) (fastOmega_pos S)
                                                  (weightedCharge (g.leadingNode 1)
                                                    (g.leadingCoeff 1) α)
                                                  hν).withRoomValue
                                              (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                                κ.parameter
                                                (weightedCharge (g.leadingNode 1)
                                                  (g.leadingCoeff 1) α)
                                                true
                                                (fastFinalBin κ.gevrey κ.finalConstant
                                                  (g.retirementNode.val + 1) α))
                                              (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                                κ.parameter
                                                (weightedCharge (g.leadingNode 1)
                                                  (g.leadingCoeff 1) α)
                                                true
                                                (fastFinalBin κ.gevrey κ.finalConstant
                                                  (g.retirementNode.val + 1) α))
                                              (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey
                                                (weightedCharge (g.leadingNode 1)
                                                  (g.leadingCoeff 1) α)
                                                true
                                                (fastFinalBin κ.gevrey κ.finalConstant
                                                  (g.retirementNode.val + 1) α))
                                              (AnalyticOnNhd.mono
                                                (fastValue_analytic_wide g Φ κ word
                                                  (weightedCharge (g.leadingNode 1)
                                                    (g.leadingCoeff 1) α)
                                                  true
                                                  (fastFinalBin κ.gevrey κ.finalConstant
                                                    (g.retirementNode.val + 1) α))
                                                (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                                  κ.parameter
                                                  (weightedCharge (g.leadingNode 1)
                                                    (g.leadingCoeff 1) α)
                                                  true
                                                  (fastFinalBin κ.gevrey κ.finalConstant
                                                    (g.retirementNode.val + 1) α)))).extract
                                          j.val (LT.lt.le j.isLt) α x‖ ≤
                                      M * Real.exp (c * s) := by
  intro j α _ hν
  obtain ⟨C₀, ε₀, M, c, h1, h2, h3, h4, hb⟩ := fastBall_true g Φ κ word _ hν j.val (LT.lt.le j.isLt) α
    (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α)
  exact ⟨C₀, ε₀, M, c, h1, h2, h3, h4, fun W s hW hs x₀ hx₀ hWx hsx =>
    hb W s hW hs x₀ hx₀ (fun l hl => hWx l (Fin.le_iff_val_le_val.mpr hl))
      (fun l hl => hsx l (Fin.le_iff_val_le_val.mpr hl))⟩

/-- Before the bin transition this uses the sector of the retained ratio, inside the open sector of the chart domain. Small late arguments cover later extractions only at pole-admissible evaluation points on the meromorphic stage. After the ratio transition this extra condition is absent. Source: `08-mixed.tex:553–570,646–675,1144–1183`. -/
theorem fastPreChart_extract_small (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν),
      ∃ (eps : ℝ),
        0 < eps ∧
          ∀ (p : ℤ) (j : ℕ) (x : ComplexSpace (n + k)),
            (g.leadingNode 1).val < j →
              complexOrdinaryPart x ∈ κ.box →
                binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
                  (j ≤ g.ratioNode.val →
                      (fastPoleRatio g (fastExtension D)).Regular
                          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x) ∧
                        poleRatioSector (1 / 256)
                            ((fastPoleRatio g (fastExtension D)).value
                              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)) ∧
                          ∃ (δ : ℝ), 0 < δ ∧
                            (fastPoleLattices S ν).Separated
                              ((fastPoleRatio g (fastExtension D)).value
                                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)) δ ∧
                            fastDetuning g (fastChartData A) (fastOmega_pos S) ν hν j x ≤ eps * δ) →
                    (∀ (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count),
                        ¬(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t →
                          ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x‖ ≤ eps) →
                      x ∈
                        (((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                                  (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
                                    (bandStage g.ratioNode j) p)
                                  (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
                                    (bandStage g.ratioNode j) p)
                                  (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν (bandStage g.ratioNode j) p)
                                  (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν (bandStage g.ratioNode j) p)
                                    (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                                      ν (bandStage g.ratioNode j) p))).restrictBall
                              κ.radius κ.radius_pos).extractDomain
                          j := by
  intro ν hν
  have hM : (1 : ℝ) ≤ (fastFiberOrder ν : ℝ) := by exact_mod_cast le_max_right _ _
  have hMpos : (0 : ℝ) < 4 * (fastFiberOrder ν : ℝ) := by linarith
  refine ⟨min (κ.slot / 2) (1 / (4 * (fastFiberOrder ν : ℝ))),
    lt_min (half_pos κ.slot_pos) (one_div_pos.mpr hMpos), ?_⟩
  intro p j x _ hx hbin hpole harg
  have harg' : ∀ t, ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t →
      ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x‖ ≤ κ.slot / 2 :=
    fun t ht => (harg t ht).trans (min_le_left _ _)
  by_cases hj : j ≤ g.ratioNode.val
  · have hst : bandStage g.ratioNode j = false := by simp [bandStage]; omega
    rw [hst]
    obtain ⟨hreg, hsec, δ, hδ, hsep, hdD⟩ := hpole hj
    refine fastSmall_false g Φ κ word ν hν p j x hj hx hbin hreg hsec ⟨δ, hδ, hsep, ?_⟩ harg'
    have hmin : min (κ.slot / 2) (1 / (4 * (fastFiberOrder ν : ℝ))) * δ ≤
        1 / (4 * (fastFiberOrder ν : ℝ)) * δ := mul_le_mul_of_nonneg_right (min_le_right _ _) hδ.le
    calc 4 * (fastFiberOrder ν : ℝ) * fastDetuning g (fastChartData A) (fastOmega_pos S) ν hν j x
        ≤ 4 * (fastFiberOrder ν : ℝ) * (1 / (4 * (fastFiberOrder ν : ℝ)) * δ) :=
          mul_le_mul_of_nonneg_left (hdD.trans hmin) hMpos.le
      _ = δ := by field_simp
  · have hst : bandStage g.ratioNode j = true := by simp [bandStage]; omega
    rw [hst]
    exact fastSmall_true g Φ κ word ν hν p j x hx harg'

/-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
theorem fastPreChart_final_small (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ),
      ∃ (δ : ℝ),
        0 < δ ∧
          ∀ (j : ℕ) (x : ComplexSpace (n + k)),
            g.retirementNode.val + 1 ≤ j →
              complexOrdinaryPart x ∈ κ.box →
                (∀ (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count),
                    ¬(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t →
                      ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x‖ ≤ δ) →
                  x ∈
                    (((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                              (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
                              (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true
                                p)
                              (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p)
                              (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν true p)
                                (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
                                  true p))).restrictBall
                          κ.radius κ.radius_pos).extractDomain
                      j := by
  intro ν hν p
  exact ⟨κ.slot / 2, half_pos κ.slot_pos, fun j x _ hx harg => fastSmall_true g Φ κ word ν hν p j x hx harg⟩

/-- Final cutoff-free extractions use ordinary fixed polydiscs. Source: `08-mixed.tex:1175–1183`. -/
theorem fastPreChart_final_later_bound (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (p : ℤ),
      g.retirementNode.val + 1 ≤ j →
        ∃ (ρ : ℝ) (M : ℝ),
          0 < ρ ∧
            ρ ≤ 1 ∧
              ∀
                x ∈
                  ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
                        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
                        (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p)
                        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν true p)
                          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true
                            p))).extractDomain
                    j,
                (∀ (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count),
                    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early (j + 1) t →
                      ¬(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t →
                        ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x‖ ≤ ρ / 4) →
                  ∀ (y : (Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count → ℂ) × ComplexSpace n),
                    y.2 = ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (j + 1) x).2 →
                      (∀ (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count),
                          ‖y.1 t -
                                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (j + 1) x).1
                                  t‖ ≤
                            ρ) →
                        y ∈ fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p ∧
                          ‖fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p y‖ ≤ M := by
  intro ν hν j p _
  obtain ⟨M, hb⟩ := fastLaterBound_true g Φ κ word ν hν j p
  exact ⟨κ.slot / 2, M, half_pos κ.slot_pos, by linarith [κ.slot_le, κ.slot_pos],
    fun x hx _ y hy2 hyd => hb x hx y hy2 hyd⟩

end Hilbert16.MixedLayers
