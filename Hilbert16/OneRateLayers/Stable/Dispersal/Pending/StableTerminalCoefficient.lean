import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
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
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LeafBridgeAssembly
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxRoomGerm
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableTerminalLeafBall
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableLeafBridge
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
/-! # Terminal stable coefficients on the plan rooms -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- **Terminal stable coefficients on the plan room**: at every point of the plan room of a request, the
representative of a requested terminal coefficient of the stable jet is defined and equals the terminal
function `stableLeafValue`.
Source: `07-regular.tex:478–509`; `04-calculus.tex:245–277`. -/
theorem stableRequestedCoefficient_eq_leafValue (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (W : PacketRequest m n k b) (sign : Bool) (α : PacketLabel m) (h : α.1 = Fin.last m)
    (hα : W.RequestedMainLabel sign α) {w : ComplexSpace n} (hw : w ∈ stablePlanRoom X C hC A word W) :
    w ∈ ((stableJet X C hC A word).coefficient sign (α.terminalExponent h)).domain ∧
      ((stableJet X C hC A word).coefficient sign (α.terminalExponent h)).value w =
        stableLeafValue X C word A (α.terminalExponent h) w := by
  set e : Space m := α.terminalExponent h with he
  set c := (stableJet X C hC A word).coefficient sign e with hc
  set U := stableBoxRoom B (stableChartData A) with hU
  set c0 : ComplexSpace n := fun j => (b j : ℂ) with hc0
  set V := connectedComponentIn (c.domain ∩ U) c0 with hV
  have hc0U : c0 ∈ U := germ_mem_stableBoxRoom B hC (stableChartData A)
  have hc0dom : c0 ∈ c.domain := c.contains_germ
  -- `w` lies in the connected component of the germ point in the terminal room of the request.
  have hwV : w ∈ V := by
    unfold stablePlanRoom at hw
    have hL : w ∈ leafComponentRoom (stableJet X C hC A word).toPacketAtlas W U := hw.2.1
    unfold leafComponentRoom at hL
    rcases hα with listed | ⟨u, used, _, rfl, rfl, _⟩
    · have hL2 := Set.mem_iInter₂.1 hL.2 (sign, α) listed
      dsimp only at hL2
      rw [dif_pos h] at hL2
      exact hL2
    · have hL2 := Set.mem_iInter₂.1 hL.1 u used
      try dsimp only at hL2
      rw [dif_pos h] at hL2
      exact hL2
  have hVsub : V ⊆ c.domain ∩ U := connectedComponentIn_subset _ _
  have hcz : c0 ∈ V := mem_connectedComponentIn ⟨hc0dom, hc0U⟩
  have hfV : AnalyticOnNhd ℂ c.value V := c.analytic.mono fun z hz => (hVsub hz).1
  have hgU : AnalyticOnNhd ℂ (stableLeafValue X C word A e) U := by
    obtain ⟨r, M, hr, -, hball⟩ := stableLeafValue_ball_bound X C word A e
    exact fun z hz => (hball z hz).1 z (Metric.mem_ball_self hr)
  have hgV : AnalyticOnNhd ℂ (stableLeafValue X C word A e) V :=
    hgU.mono fun z hz => (hVsub hz).2
  -- The terminal function is real analytic at the base point.
  have hA : AnalyticAt ℝ (fun t : Space n => stableLeafValue X C word A e (complexify t)) b := by
    have h1 : AnalyticAt ℂ (stableLeafValue X C word A e) c0 := hgU c0 hc0U
    have h2 : AnalyticAt ℝ (stableLeafValue X C word A e) (complexify b) := h1.restrictScalars
    have hL : AnalyticAt ℝ (fun t : Space n => complexify t) b := by
      have hlin : (fun t : Space n => complexify t) = ⇑(ContinuousLinearMap.pi fun j : Fin n =>
          (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ) :
            Space n →L[ℝ] ℂ)) := by
        funext t
        funext j
        simp [complexify]
      rw [hlin]
      exact (ContinuousLinearMap.pi fun j : Fin n =>
          (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ) :
            Space n →L[ℝ] ℂ)).analyticAt b
    exact h2.comp hL
  -- The coefficient germ is the terminal function's germ at the base point.
  have hidx : ((stableJet X C hC A word).tree.array sign).coeff (exponentOfCoordinates m e) =
      ordinaryGermAt b (fun t => stableLeafValue X C word A e (complexify t)) := by
    rw [(stableJet X C hC A word).tree_array]
    exact stableExtractedArray_coeff_eq X C hC word A sign e
  have hOG : ordinaryGermAt b (fun t => stableLeafValue X C word A e (complexify t)) =
      ComplexOrdinaryGerm.ofFun (fun t => stableLeafValue X C word A e (complexify t)) hA := by
    unfold ordinaryGermAt
    exact dif_pos hA
  have hgerm : ((fun t : Space n => c.value (fun j => (t j : ℂ))) : Filter.Germ (nhds b) ℂ) =
      ((fun t : Space n => stableLeafValue X C word A e (complexify t)) :
        Filter.Germ (nhds b) ℂ) := by
    have h1 : ((fun t : Space n => c.value (fun j => (t j : ℂ))) : Filter.Germ (nhds b) ℂ) =
        ((ordinaryGermAt b (fun t => stableLeafValue X C word A e (complexify t)) :
          ComplexOrdinaryGerm b) : Filter.Germ (nhds b) ℂ) := by
      rw [← hidx]
      exact c.coefficient_germ
    exact h1.trans ((congrArg (fun x : ComplexOrdinaryGerm b => (x : Filter.Germ (nhds b) ℂ)) hOG).trans rfl)
  have hev_real : Filter.EventuallyEq (nhds b) (fun t : Space n => c.value (fun j => (t j : ℂ)))
      (fun t : Space n => stableLeafValue X C word A e (complexify t)) :=
    Filter.Germ.coe_eq.1 hgerm
  -- A complex neighbourhood of the base point where the two functions agree.
  have hopen : IsOpen (c.domain ∩ U) :=
    c.domain_open.inter (isOpen_stableBoxRoom B (stableChartData A))
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.1 hopen c0 ⟨hc0dom, hc0U⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.eventually_nhds_iff.1 hev_real
  set r := min ε R with hr_def
  have hr : 0 < r := lt_min hε hR
  have hrR : r ≤ R := min_le_right _ _
  have hreal : ∀ x : Fin n → ℝ, (∀ i, ‖(x i : ℂ) - (b i : ℂ)‖ < r) →
      c.value (fun i => (x i : ℂ)) = stableLeafValue X C word A e (fun i => (x i : ℂ)) := by
    intro x hx
    have hxb : dist x b < ε := by
      rw [dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq]
      have h3 := hx i
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
      exact lt_of_lt_of_le h3 (min_le_left _ _)
    exact hεsub hxb
  have hf_ball : AnalyticOnNhd ℂ c.value (Metric.ball c0 R) :=
    c.analytic.mono fun z hz => (hRsub hz).1
  have hg_ball : AnalyticOnNhd ℂ (stableLeafValue X C word A e) (Metric.ball c0 R) :=
    hgU.mono fun z hz => (hRsub hz).2
  have hlocal := Hilbert16.ComplexExtension.analytic_eq_of_real_eq b hr hrR hf_ball hg_ball hreal
  have hev : Filter.EventuallyEq (nhds c0) c.value (stableLeafValue X C word A e) := by
    refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun z hz => hlocal z fun i => ?_⟩
    have h4 := (dist_pi_lt_iff hr).1 hz i
    rw [dist_eq_norm] at h4
    exact h4
  have hfinal := hfV.eqOn_of_preconnected_of_eventuallyEq hgV isPreconnected_connectedComponentIn
    hcz hev
  exact ⟨(hVsub hwV).1, hfinal hwV⟩

/-- The same terminal identity for a label listed explicitly. -/
theorem stableCoefficient_eq_leafValue (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (W : PacketRequest m n k b) (sign : Bool) (α : PacketLabel m) (h : α.1 = Fin.last m)
    (hα : (sign, α) ∈ W.labels) {w : ComplexSpace n} (hw : w ∈ stablePlanRoom X C hC A word W) :
    w ∈ ((stableJet X C hC A word).coefficient sign (α.terminalExponent h)).domain ∧
      ((stableJet X C hC A word).coefficient sign (α.terminalExponent h)).value w =
        stableLeafValue X C word A (α.terminalExponent h) w :=
  stableRequestedCoefficient_eq_leafValue X C hC A word W sign α h (Or.inl hα) hw

end Hilbert16.OneRateLayers
