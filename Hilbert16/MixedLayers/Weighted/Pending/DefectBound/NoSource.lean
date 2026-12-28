import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.AtPoint
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.ChartInputs
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.FiniteRequests
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.LocalJetBound
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.NeighbourJets
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.PoleInputs
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.WeightBudget
import Hilbert16.MixedLayers.Weighted.Pending.FarBins
import Hilbert16.MixedLayers.Weighted.Pending.PlanChartControlled
import Hilbert16.MixedLayers.Weighted.Pending.Sources.CurrentCost
import Hilbert16.MixedLayers.Weighted.Pending.Sources.RetainedScales
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
/-! # Exact vanishing of weighted defects without a cutoff source -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

theorem no_source_label (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hmem : (X.plan array R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (hp : X.LabelWeighted array sign j α) (hν : 0 ≤ X.charge α)
    (hsrc : X.sourceMechanism j.val = none) :
    EventuallyInThreshold T fun _K H =>
      ∀ i w, w ∈ (X.plan array R').working.derivatives → ∀ direction z,
        z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w direction z = 0 := by
  classical
  let Rw := (X.plan array R').working
  let J := Rw.derivatives.sup List.length + 1
  have hlead : X.lead < j := Fin.lt_def.mpr hp.2.2.1
  have hbin : j.val < X.binLimit := hp.2.2.2
  obtain ⟨hW, M, pw, εm, hcontrol⟩ := X.plan_chartControlled array R' T E'
  obtain ⟨p₀, Kc, ac, N, hKc, hac, hneighbour⟩ :=
    neighbour_jets X (X.charge α) hν j α J 1 one_pos hlead hbin
  obtain ⟨B, hB, hCorr⟩ := request_product_constant Rw.derivatives
  obtain ⟨Cpt, εw, Cw, hCpt, hεw, hεw1, hCw, hweight⟩ := weight_budget X j hbin J
  obtain ⟨Cb, hCb, hbudget⟩ := exponential_budget X (X.charge α) hν
  obtain ⟨Ka, hKa, Hp, hHp, hpole⟩ := pole_inputs X (X.charge α) hν j hlead Rw hW M pw εm
  obtain ⟨Hr, hHr, hret⟩ := SourceFactory.retained_scale_bounds X.extension T hrooms
  obtain ⟨He, hHe, herror⟩ := SourceFactory.error_threshold T X.nodes_pos (1 / 10) (by norm_num)
  obtain ⟨Hf, hHf, hfar⟩ := X.far_bins Rw M pw εm ((2 : ℝ) ^ (p₀ + 2))
  let H₀ : RateThreshold m := ⟨Hp.comparisons ++ Hr.comparisons ++ He.comparisons ++ Hf.comparisons⟩
  refine ⟨0, H₀, ?_, ?_⟩
  · intro e he
    simp only [H₀, List.mem_append, or_assoc] at he
    rcases he with he | he | he | he
    · exact chartComparison_mem T (hHp e he)
    · exact hHr e he
    · exact hHe e he
    · exact chartComparison_mem T (hHf e he)
  intro Kbound H _hK hKeep i w hw direction z hz admitted hready
  let Ti := T.test i
  have hJ : w.length + 1 ≤ J := Nat.add_le_add_right (Finset.le_sup hw) 1
  have hKeepR : ∀ e ∈ Hr.comparisons, e ∈ H.comparisons :=
    fun e he => hKeep e (by simp [H₀, he])
  have hreadyP : Hp.Ready Ti.path z.re := fun e he => hready e (hKeep e (by simp [H₀, he]))
  have hreadyE : He.Ready Ti.path z.re := fun e he => hready e (hKeep e (by simp [H₀, he]))
  have hreadyF : Hf.Ready Ti.path z.re := fun e he => hready e (hKeep e (by simp [H₀, he]))
  rcases hcontrol i with ⟨hbox, hbg, him, hjets, hderiv, hdrift, hfree,
    hM, hbuffer, hpoly, herr, href, hord⟩
  have hOrdEq : complexOrdinaryPart (Ti.input z) = Ti.ordinary.value z := by
    funext t
    simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
  have hboxInput : complexOrdinaryPart (Ti.input z) ∈ X.boxRoom := by
    rw [hOrdEq]
    exact hbox sign j z hz
  have hOrdBall : Ti.ordinary.value z ∈ Metric.ball (complexify b) X.radius :=
    (X.boxRoom_sub (hbox sign j z hz)).2
  have hOrdInput : complexOrdinaryPart (Ti.input z) ∈ Metric.ball (complexify b) X.radius := by
    rw [hOrdEq]
    exact hOrdBall
  have hscaleEq (l : Fin m) : flagScales X.baseExtension (Ti.input z) l =
      (Ti.geometry.determination sign j).scale l z :=
    flagScales_input_eq_scale X.extension Ti hz ((hrooms i).1 sign j z hz) l
  let s : ℝ := ((Ti.geometry.determination sign j).scale j z).re
  have hs : 1 ≤ s := (hret H hKeepR i sign j j le_rfl z hz hready).1
  have hretBase (l : Fin m) (hl : j ≤ l) :
      |(flagScales X.baseExtension (Ti.input z) l).re| +
        logPlusNorm (flagScales X.baseExtension (Ti.input z) l) ≤ 2 * s + 1 := by
    simpa only [hscaleEq l, s] using (hret H hKeepR i sign j l hl z hz hready).2
  let W : ℝ := Real.exp (Cb * (s + 1))
  have hb := hbudget j (Ti.input z) s (zero_le_one.trans hs) hOrdInput hretBase
  have hW₁ : 1 ≤ W := hb.1
  have hscales : ∀ l : Fin m, j ≤ l → ‖flagScales X.baseExtension (Ti.input z) l‖ ≤ W := hb.2.1
  have hshift : ∀ t, ‖(X.basePres (X.charge α) hν).shifted j.val t (Ti.input z)‖ ≤ W := hb.2.2
  have herrPoint := herror i sign j z hz hreadyE
  have hlarge := hfar Ti (hrooms i) hM hbuffer hpoly herr sign j z hbin hz hOrdBall herrPoint hreadyF
  obtain ⟨δ, hδ, hδ1, hPole, hlogδ⟩ := hpole Ti (hcontrol i) (hrooms i) sign z hz hreadyP
  have hinput (q : ℤ)
      (hd₀ : Ti.input z ∈ (X.pres (X.charge α) hν (bandStage X.binNode j.val) q).extractDomain j.val)
      (hd₁ : Ti.input z ∈ (X.pres (X.charge α) hν (bandStage X.binNode j.val) (q + 1)).extractDomain j.val)
      (hbq : binModulus X.baseExtension X.binNode (Ti.input z) ∈ binRange q) :
      NeighbourInput X (X.charge α) hν j 1 q W δ (Ti.input z) := by
    refine ⟨hW₁, hδ, hδ1, hPole, hboxInput, hd₀, hd₁, hbq, hshift, ?_, ?_⟩
    · intro l hl
      exact hscales l (Fin.le_def.mpr hl)
    · intro node l hc
      rw [hsrc] at hc
      cases hc
  have hcost : ∀ node cos, X.sourceMechanism j.val = some (node, cos) →
      0 ≤ mechanismCost X.baseExtension node cos (Ti.input z) := by
    intro node cos hc
    rw [hsrc] at hc
    cases hc
  have hclose (q : ℤ) (hq : p₀ ≤ q) (hI : NeighbourInput X (X.charge α) hν j 1 q W δ (Ti.input z))
      (v : List (ComplexDerivativeSlot (n + k))) (hv : v.length ≤ J) :
      ‖complexIndependentJet v (neighbourDifference X (X.charge α) hν j α q) (Ti.input z)‖ ≤ 0 := by
    simpa only [hsrc] using hneighbour q hq W δ (Ti.input z) hI hcost v hv
  let Mw : ℝ := Cw * (Cpt * W) ^ ((m + 1) * J) / εw ^ J
  have hMw : 0 ≤ Mw := by dsimp [Mw]; positivity
  have hweights (q : ℤ) (v : List (ComplexDerivativeSlot (n + k))) (hv : v.length ≤ J) :
      ‖complexIndependentJet v (fun y => (X.weight q y : ℂ)) (Ti.input z)‖ ≤ Mw :=
    hweight (Ti.input z) W hW₁ hOrdInput hscales q v hv
  let Pd : ℝ := ‖deriv Ti.input z‖
  have hpath (t : Fin (n + k)) (_ht : ∀ q : Fin k, t = Fin.natAdd n q → j ≤ F.freeNode q) :
      ‖deriv Ti.input z t‖ ≤ Pd * W ^ (0 : ℕ) := by
    simpa only [pow_zero, mul_one, Pd] using norm_le_pi_norm (deriv Ti.input z) t
  have hbound := weighted_at_point X array Ti (seed i) (E' i) (hE i) sign j α hmem hp hν
    J w hJ direction z hz admitted 1 p₀ W δ B Mw 0 Pd 0 hW₁ (zero_le_one.trans hB) hMw le_rfl
    (norm_nonneg _) (hCorr w hw) hlarge hinput hclose hweights hpath
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa only [mul_zero, zero_mul] using hbound) (norm_nonneg _)

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
