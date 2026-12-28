import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixSources
import Hilbert16.AdditiveA.Pending.RawSourceLossEventOfModulus
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.TransitionWindow
/-! # Planned estimates for additive column certificates -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Assemble the planned source bounds from `additivePrefix_sources_afterLead`, keeping its
constants, precision, loss and post-lead decompositions. For central and absent labels use
`holomorphic_sourceDecomposition_zero_on_region` and the raw identities
`additiveCentral_raw_eq_local`, `additiveAbsent_raw_eq_local`. On prefix labels the cutoff, count,
precision, prefactor, cost, raw, normalization and scale clauses are exactly the supplied ones;
on other labels the index type is empty. The rule-loss clause follows from
`logPlusNorm_additivePrefixCutoff_jet_eq_zero` and the supplied cost-large inequality, using
`chartBackgroundEvaluation_of_reevaluation_local` and `ChartReevaluation.cutoff_jet`. This is
the assembly of `additivePrefix_sources`, repeated without importing its column-certificate consumer.
Source: `06-additive.tex:1436–1587`; `04-calculus.tex:455–489`. -/
theorem additivePrefix_columnSources (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) :
    let pd := additivePrefixData_mk hmodel X G word
    ∀ (R' : PacketRequest m n k b) {ι : Type}
      (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word pd R').working ι)
      (seed E' : ∀ i, PacketEvaluation
        ((additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G))
        (T.test i)),
      T.Covers (additivePrefixPlan hmodel X G word pd R').comparisons →
      (∀ i, ChartTestRooms (additiveChartExtension G) (T.test i)) →
      (∀ i, ChartReevaluation (additivePrefixJet hmodel X G word pd)
        (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i)) →
      PacketFamilyCoverage T seed →
      EventuallyInThreshold T fun K H =>
        Nonempty (RawSourceBounds T E' H K
          (fun i sign r _ => chartNormalization (E' i) sign r)) := by
  classical
  intro pd R' ι T seed E' hT hrooms hE window
  obtain ⟨K₀, H₀, hexpr, hev⟩ :=
    eventuallyInThreshold_and T (additivePrefix_sources_afterLead hmodel X G word R' T seed E' hT hrooms hE window) window.event
  refine ⟨K₀, H₀, hexpr, fun K H hK hH => ?_⟩
  obtain ⟨⟨sc, sp, hsp, loss, src_after, hcut_a, hcnt_a, hprec_a, hpref_a, hcl_a,
    hcost_a, hraw_a, hnorm_a, hscale_a⟩, covered⟩ := hev K H hK hH
  let build_src (idx : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
      (hα : (additivePrefixPlan hmodel X G word pd R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩)
      (w : List (ComplexDerivativeSlot (n + k)))
      (hw : w ∈ (additivePrefixPlan hmodel X G word pd R').working.derivatives)
      (dir : DefectDirection (n + k)) :
      SourceDecomposition (E' idx) sign j (.raw sign ⟨j.castSucc, α⟩) w dir H :=
    if hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α then
      src_after idx sign j α hα hp w hw dir
    else if hc : additiveLabelCentral hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α then
      holomorphic_sourceDecomposition_zero_on_region (E' idx) sign j α
        (additiveCentral_raw_eq_local hmodel X G word hc)
        (fun _ => analyticOnNhd_additiveCentral X (additiveChartData G) word) w dir H
        (fun z hz => by
          rw [(hE idx).domain]
          exact (covered idx z hz.1.2).1 _ _ hz.2)
    else
      have habs : additiveLabelAbsent X G word (additivePrefixData_mk hmodel X G word) sign j α := by
        rcases additiveLabel_cover hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α with hc' | (hp' | ha')
        · exact False.elim (hc hc')
        · exact False.elim (hp hp')
        · exact ha'
      holomorphic_sourceDecomposition_zero_on_region (E' idx) sign j α
        (additiveAbsent_raw_eq_local hmodel X G word habs)
        (fun _ => analyticOnNhd_const) w dir H
        (fun z hz => by
          rw [(hE idx).domain]
          exact (covered idx z hz.1.2).1 _ _ hz.2)
  have build_src_prefix (idx : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
      (hα : (additivePrefixPlan hmodel X G word pd R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩)
      (hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α)
      (w : List (ComplexDerivativeSlot (n + k)))
      (hw : w ∈ (additivePrefixPlan hmodel X G word pd R').working.derivatives)
      (dir : DefectDirection (n + k)) :
      build_src idx sign j α hα w hw dir = src_after idx sign j α hα hp w hw dir :=
    dite_eq_left hp
  have build_src_not_prefix_count (idx : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
      (hα : (additivePrefixPlan hmodel X G word pd R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩)
      (hnp : ¬ additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α)
      (w : List (ComplexDerivativeSlot (n + k)))
      (hw : w ∈ (additivePrefixPlan hmodel X G word pd R').working.derivatives)
      (dir : DefectDirection (n + k)) :
      (build_src idx sign j α hα w hw dir).count = 0 := by
    dsimp only [build_src]
    rw [dite_eq_right hnp]
    by_cases hc : additiveLabelCentral hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
    · rw [dite_eq_left hc]; rfl
    · rw [dite_eq_right hc]; rfl
  refine ⟨{
    sourceCount := sc
    sourcePrecision := sp
    sourcePrecision_positive := hsp
    sources := build_src
    source_cutoff := by
      intro idx sign j α hα w hw dir
      by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
      · rw [build_src_prefix idx sign j α hα hp w hw dir]
        exact hcut_a idx sign j α hα hp w hw dir
      · intro q
        exact Fin.elim0 ((build_src_not_prefix_count idx sign j α hα hp w hw dir) ▸ q)
    source_count := by
      intro idx sign j α hα w hw dir
      by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
      · rw [build_src_prefix idx sign j α hα hp w hw dir]
        exact hcnt_a idx sign j α hα hp w hw dir
      · rw [build_src_not_prefix_count idx sign j α hα hp w hw dir]
        exact Nat.zero_le _
    source_precision := by
      intro idx sign j α hα w hw dir
      by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
      · rw [build_src_prefix idx sign j α hα hp w hw dir]
        exact hprec_a idx sign j α hα hp w hw dir
      · intro q
        exact Fin.elim0 ((build_src_not_prefix_count idx sign j α hα hp w hw dir) ▸ q)
    source_prefactor := by
      intro idx sign j α hα w hw dir
      by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
      · rw [build_src_prefix idx sign j α hα hp w hw dir]
        exact hpref_a idx sign j α hα hp w hw dir
      · intro q
        exact Fin.elim0 ((build_src_not_prefix_count idx sign j α hα hp w hw dir) ▸ q)
    source_cost_lower := by
      intro idx sign j α hα w hw dir
      by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
      · rw [build_src_prefix idx sign j α hα hp w hw dir]
        exact hcl_a idx sign j α hα hp w hw dir
      · intro q
        exact Fin.elim0 ((build_src_not_prefix_count idx sign j α hα hp w hw dir) ▸ q)
    sourceLossEvent := rawSourceLossEvent_of_modulus T E' H build_src
      (fun i sign r _ => chartNormalization (E' i) sign r) loss K
      (by
        intro idx sign j α hα w hw dir
        by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
        · rw [build_src_prefix idx sign j α hα hp w hw dir]
          exact hcost_a idx sign j α hα hp w hw dir
        · intro q
          exact Fin.elim0 ((build_src_not_prefix_count idx sign j α hα hp w hw dir) ▸ q)
      )
      (by
        intro idx sign j α hα w hw dir
        by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
        · rw [build_src_prefix idx sign j α hα hp w hw dir]
          exact hraw_a idx sign j α hα hp w hw dir
        · intro q
          exact Fin.elim0 ((build_src_not_prefix_count idx sign j α hα hp w hw dir) ▸ q)
      )
      (by
        intro idx sign j α hα w hw dir
        by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
        · rw [build_src_prefix idx sign j α hα hp w hw dir]
          intro q z hz hr hne c r_node hr_lt hd hl cos hc_cos hmech w' _
          have hz_pre : z ∈ chartPreimage (T.test idx) (additiveChartExtension G).domain :=
            (chartBackgroundEvaluation_of_reevaluation_local hmodel X G word R' (hE idx)).1 sign j hz
          have hcut_jet := (hE idx).cutoff_jet c (flagBandLift (T.test idx).path j) w' z hz_pre
          let c' : Fin (n + k) × Bool := c
          have hzero : logPlusNorm (complexIndependentJet w'
              (((additivePrefixJet hmodel X G word pd).cutoff c).value (flagBandLift (T.test idx).path j))
              ((T.test idx).input z)) = 0 :=
            logPlusNorm_additivePrefixCutoff_jet_eq_zero G c' (flagBandLift (T.test idx).path j) w' ((T.test idx).input z)
          rw [hcut_jet, hzero]
          exact zero_le_one.trans (hcost_a idx sign j α hα hp w hw dir q z hz hr hne)
        · intro q
          exact Fin.elim0 ((build_src_not_prefix_count idx sign j α hα hp w hw dir) ▸ q)
      )
      (by
        intro idx sign j α hα w hw dir
        by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
        · rw [build_src_prefix idx sign j α hα hp w hw dir]
          exact hnorm_a idx sign j α hα hp w hw dir
        · intro q
          exact Fin.elim0 ((build_src_not_prefix_count idx sign j α hα hp w hw dir) ▸ q)
      )
      (by
        intro idx sign j α hα w hw dir
        by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
        · rw [build_src_prefix idx sign j α hα hp w hw dir]
          exact hscale_a idx sign j α hα hp w hw dir
        · intro q
          exact Fin.elim0 ((build_src_not_prefix_count idx sign j α hα hp w hw dir) ▸ q)
      )
  }⟩

end Hilbert16.AdditiveA

#print axioms Hilbert16.AdditiveA.holomorphic_sourceDecomposition_zero_on_region
#print axioms Hilbert16.AdditiveA.additivePrefix_terminalPointBound
#print axioms Hilbert16.AdditiveA.additivePrefix_weightedDefect_independent
#print axioms Hilbert16.AdditiveA.additivePrefix_rawPointGrowth
#print axioms Hilbert16.AdditiveA.additivePrefix_columnSources
