import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerLeafBridge
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerBoxRoomGerm
import Hilbert16.OneRateLayers.Pending.LayerBoxRoomOpen
import Hilbert16.OneRateLayers.Pending.LayerTerminalLeafBall
import Hilbert16.OneRateLayers.Pending.LeafBridgeAssembly
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.FormalArray
/-! # Terminal layer coefficients on the plan rooms -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- **Terminal layer coefficients on the plan room**: at every point of the plan room of a request, the
representative of a requested terminal coefficient of the layer jet is defined and equals the terminal
function `layerLeafValue`.
Source: `07-regular.tex:478–509`; `04-calculus.tex:245–277`. -/
theorem layerRequestedCoefficient_eq_leafValue (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (W : PacketRequest m n k b) (sign : Bool) (α : PacketLabel m) (h : α.1 = Fin.last m)
    (hα : W.RequestedMainLabel sign α) {w : ComplexSpace n} (hw : w ∈ layerPlanRoom X C hC A word W) :
    w ∈ ((layerJet X C hC A word).coefficient sign (α.terminalExponent h)).domain ∧
      ((layerJet X C hC A word).coefficient sign (α.terminalExponent h)).value w =
        layerLeafValue X C word A (α.terminalExponent h) w := by
  set ν : Space m := α.terminalExponent h with hν
  set coef := (layerJet X C hC A word).coefficient sign ν with hcoef
  set U := layerBoxRoom B (layerChartData A) with hU
  set V := connectedComponentIn (coef.domain ∩ U) (fun j => (b j : ℂ)) with hV
  have hgerm : (fun j => (b j : ℂ)) ∈ U := germ_mem_layerBoxRoom B hC (layerChartData A)
  have hUopen : IsOpen U := isOpen_layerBoxRoom B (layerChartData A)
  have hVopen : IsOpen V := (coef.domain_open.inter hUopen).connectedComponentIn
  have hVpre : IsPreconnected V := isPreconnected_connectedComponentIn
  have hVsub : V ⊆ coef.domain ∩ U := connectedComponentIn_subset _ _
  have hgermV : (fun j => (b j : ℂ)) ∈ V :=
    mem_connectedComponentIn ⟨coef.contains_germ, hgerm⟩
  have hcanV : AnalyticOnNhd ℂ coef.value V :=
    coef.analytic.mono (hVsub.trans Set.inter_subset_left)
  obtain ⟨r, M, hr, _, hball⟩ := layerLeafValue_ball_bound X C word A ν
  have hGV : AnalyticOnNhd ℂ (layerLeafValue X C word A ν) V := fun v hv =>
    (hball v (hVsub hv).2).1 v (Metric.mem_ball_self hr)
  have hw' : w ∈ layerBoxRoom B (layerChartData A) ∩
      leafComponentRoom (layerJet X C hC A word).toPacketAtlas W (layerBoxRoom B (layerChartData A)) :=
    ⟨hw.1, hw.2.1⟩
  have hwV : w ∈ V := by
    have hlc := hw'.2
    unfold leafComponentRoom at hlc
    rcases hα with listed | ⟨u, used, _, rfl, rfl, _⟩
    · have h2 := Set.mem_iInter₂.mp hlc.2 (sign, α) listed
      try dsimp only at h2
      rw [dif_pos h] at h2
      exact h2
    · have h2 := Set.mem_iInter₂.mp hlc.1 u used
      try dsimp only at h2
      rw [dif_pos h] at h2
      exact h2
  have hwc : w ∈ coef.domain := (hVsub hwV).1
  have hcoeffEq : ((layerExtractedArray X C A word) sign).coeff (exponentOfCoordinates m ν) =
      ((layerJet X C hC A word).tree.array sign).coeff (exponentOfCoordinates m ν) := by
    rw [(layerJet X C hC A word).tree_array]
  have hgAt : AnalyticAt ℝ (fun t : Space n => layerLeafValue X C word A ν (complexify t)) b := by
    have h1 : AnalyticAt ℂ (layerLeafValue X C word A ν) (complexify b) :=
      (hball (complexify b) hgerm).1 (complexify b) (Metric.mem_ball_self hr)
    have h2 : AnalyticAt ℝ (fun t : Space n => complexify t) b := by
      have hL : (fun t : Space n => complexify t) = ⇑(ContinuousLinearMap.pi fun j : Fin n =>
          Complex.ofRealCLM.comp (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)) := by
        funext t
        funext j
        rfl
      rw [hL]
      exact ContinuousLinearMap.analyticAt _ b
    exact (AnalyticAt.restrictScalars (𝕜 := ℝ) h1).comp h2
  have hord : ordinaryGermAt b (fun t : Space n => layerLeafValue X C word A ν (complexify t)) =
      ComplexOrdinaryGerm.ofFun (fun t : Space n => layerLeafValue X C word A ν (complexify t)) hgAt := by
    unfold ordinaryGermAt
    rw [dif_pos hgAt]
  have hEvR : (fun t : Space n => coef.value (fun j => (t j : ℂ))) =ᶠ[nhds b]
      (fun t : Space n => layerLeafValue X C word A ν (complexify t)) := by
    refine Germ.coe_eq.mp ?_
    refine coef.coefficient_germ.trans ?_
    rw [← hcoeffEq, layerExtractedArray_coeff_eq X C hC word A sign ν, hord]
    try rfl
  have hEvR' : ∀ᶠ t in nhds b, coef.value (fun j => (t j : ℂ)) =
      layerLeafValue X C word A ν (complexify t) := hEvR
  obtain ⟨ε₁, hε₁, hεR⟩ := Metric.eventually_nhds_iff.mp hEvR'
  obtain ⟨ε₂, hε₂, hballV⟩ := Metric.isOpen_iff.mp hVopen _ hgermV
  have hrpos : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have hreal : ∀ x : Fin n → ℝ, (∀ i, ‖(x i : ℂ) - (b i : ℂ)‖ < min ε₁ ε₂) →
      coef.value (fun i => (x i : ℂ)) = layerLeafValue X C word A ν (fun i => (x i : ℂ)) := by
    intro x hx
    have hdist : dist x b < ε₁ := by
      rw [dist_pi_lt_iff hε₁]
      intro i
      rw [Real.dist_eq]
      have hi : ‖(x i : ℂ) - (b i : ℂ)‖ = |x i - b i| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hxi := hx i
      rw [hi] at hxi
      exact lt_of_lt_of_le hxi (min_le_left _ _)
    exact hεR hdist
  have hcomplex := ComplexExtension.analytic_eq_of_real_eq b hrpos (min_le_right _ _)
    (hcanV.mono hballV) (hGV.mono hballV) hreal
  have hEvC : coef.value =ᶠ[nhds (fun j => (b j : ℂ))] layerLeafValue X C word A ν := by
    filter_upwards [Metric.ball_mem_nhds (fun j => (b j : ℂ)) hrpos] with z hz
    apply hcomplex z
    intro i
    have hz' := (dist_pi_lt_iff hrpos).mp (Metric.mem_ball.mp hz) i
    simpa only [dist_eq_norm] using hz'
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hcanV hGV hVpre hgermV hEvC
  exact ⟨hwc, hEq hwV⟩

/-- The same terminal identity for a label listed explicitly. -/
theorem layerCoefficient_eq_leafValue (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (W : PacketRequest m n k b) (sign : Bool) (α : PacketLabel m) (h : α.1 = Fin.last m)
    (hα : (sign, α) ∈ W.labels) {w : ComplexSpace n} (hw : w ∈ layerPlanRoom X C hC A word W) :
    w ∈ ((layerJet X C hC A word).coefficient sign (α.terminalExponent h)).domain ∧
      ((layerJet X C hC A word).coefficient sign (α.terminalExponent h)).value w =
        layerLeafValue X C word A (α.terminalExponent h) w :=
  layerRequestedCoefficient_eq_leafValue X C hC A word W sign α h (Or.inl hα) hw

end Hilbert16.OneRateLayers
