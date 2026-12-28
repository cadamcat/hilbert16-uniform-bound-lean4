import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixRatioCoverage
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartCoveredCases
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Coverage of the additive prefix data
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The chart coverage of the additive prefix data. Source: `04-calculus.tex:90–158,288–304`;
`06-additive.tex:1588–1748`. -/
theorem additivePrefix_coverage (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) :
    ChartCoverage
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G)
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word)) := by
  let pd := additivePrefixData_mk hmodel X G word
  let J := additivePrefixJet hmodel X G word pd
  let hm := additiveMap_nodes_pos hmodel G
  let plan := additivePrefixPlan hmodel X G word pd
  intro R' M p ε
  let P_init := buildInitialPlan_local (J.toCore hm) R'
  have hord_mem : ∀ (T : PacketTest F n b (plan R').working) sign (j : Fin m) z,
      z ∈ (T.geometry.room sign j).domain →
      T.ordinary.value z ∈
        additivePlanRoom hmodel X G word (additiveChartData G) pd P_init.working := by
    intro T sign j z hz
    exact fitPlanRoom_inside P_init
      (additivePlanRoom hmodel X G word (additiveChartData G) pd P_init.working)
      (isOpen_additivePlanRoom hmodel X G word (additiveChartData G) pd P_init.working)
      (germ_mem_additivePlanRoom hmodel X G word (additiveChartData G) pd P_init.working)
      ((T.room_ordinary_range hz).2)
  have hord_ball : ∀ (T : PacketTest F n b (plan R').working) sign (j : Fin m) z,
      z ∈ (T.geometry.room sign j).domain →
      T.ordinary.value z ∈ Metric.ball (complexify b) (additiveOrdRadius X G) :=
    fun T sign j z hz => (hord_mem T sign j z hz).2.2
  have hord_target : ∀ (T : PacketTest F n b (plan R').working) sign (j : Fin m) z,
      z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ additiveOrdTarget X G := by
    intro T sign j z hz
    have hb_in := hord_ball T sign j z hz
    apply additiveGeomOrdDomain_subset_target X G
    unfold additiveGeomOrdDomain
    rw [Metric.mem_ball] at hb_in ⊢
    linarith [additiveOrdRadius_pos X G]
  have hsw_ge : additivePrefixSideWeight hmodel X G word P_init.working ≤
      (plan R').working.minimumSideWeight :=
    le_max_right _ _
  obtain ⟨_, hw_pres, hw_outer, hw_charge, hw_dep, hw_inner⟩ :=
    additivePrefixSideWeight_bounds hmodel X G word P_init.working hsw_ge
  obtain ⟨H_pres, hH_pres, hpres⟩ := additiveGeomPresentation_coverage hmodel X G
    (plan R').working hord_ball hw_pres M p ε
  obtain ⟨H_cent, hH_cent, hcent⟩ := centralClockRoom_coverage hmodel X G
    (plan R').working hord_target hw_outer hw_charge (fun r0 hc => (hw_inner r0 hc).1) M p ε
  obtain ⟨H_rat, hH_rat, hrat⟩ := additivePrefix_ratioMargin_coverage hmodel X G
    (plan R').working hord_target hw_dep hw_inner M p ε
  obtain ⟨H_ext, hH_ext, hext⟩ := prefixExtra_coverage hmodel X G
    (plan R').working hord_target hw_dep hw_inner M p ε H_rat hrat
  let H : RateThreshold m :=
    ⟨H_pres.comparisons ++ H_cent.comparisons ++ H_ext.comparisons ++ H_rat.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    simp only [H, List.mem_append] at he
    rcases he with ((he1 | he2) | he3) | he4
    · exact hH_pres e he1
    · exact hH_cent e he2
    · exact hH_ext e he3
    · exact hH_rat e he4
  intro T hT hM hp_buf hp_poly herr
  apply Hilbert16.OneRateLayers.ChartCovered.of_requests
  · intro sign j α z _hreq hz time _demand
    have hr := time.2
    have hr_pres : H_pres.Ready T.path z.re := fun e he => hr e (by simp [H, he])
    have hr_cent : H_cent.Ready T.path z.re := fun e he => hr e (by simp [H, he])
    have hr_ext : H_ext.Ready T.path z.re := fun e he => hr e (by simp [H, he])
    have hr_rat : H_rat.Ready T.path z.re := fun e he => hr e (by simp [H, he])
    have hnot_last : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := by
      intro h
      exact Nat.ne_of_lt j.isLt (congrArg Fin.val h)
    have hcent_mem : ∀ hle : j ≤ additiveOuterLeadNode hmodel G,
        T.input z ∈ additiveCentralDomain X (additiveChartData G) := by
      intro hle
      have hbox := (hord_mem T sign j z hz).1
      have hord_eq := complexOrdinaryPart_test_input_local T z
      refine ⟨by rw [hord_eq]; exact hbox.1, ?_, ?_⟩
      · have hclk := hcent T hT hM hp_buf hp_poly herr sign j z hle hz hr_cent
        cases hsign_eff : effectiveLateralSign sign z
        · rw [hsign_eff] at hclk
          exact Or.inr hclk
        · rw [hsign_eff] at hclk
          exact Or.inl hclk
      · change (additiveChartData G).boundedOrd (complexOrdinaryPart (T.input z)) ∈ X.room
        rw [hord_eq]
        exact hbox.2
    change ∃ r, (additiveRaw X (additiveChartData G) word (additiveTree X G word pd) pd.raw sign
        ⟨j.castSucc, α⟩).tag r = flagBandLift T.path j ∧
      T.input z ∈ (additiveRaw X (additiveChartData G) word (additiveTree X G word pd) pd.raw sign
        ⟨j.castSucc, α⟩).domain r
    unfold additiveRaw
    by_cases hroot : (⟨j.castSucc, α⟩ : PacketLabel m).1 = 0
    · rw [ite_eq_left hroot]
      have hj0 : j.val = 0 := congrArg Fin.val hroot
      exact ⟨flagBandLift T.path j, rfl, hcent_mem (Fin.le_def.mpr (by omega))⟩
    · rw [ite_eq_right hroot]
      by_cases habs : labelAbsent_local (additiveTree X G word pd) sign ⟨j.castSucc, α⟩
      · rw [ite_eq_left habs]
        exact ⟨flagBandLift T.path j, rfl, Set.mem_univ _⟩
      · rw [ite_eq_right habs, dite_eq_right hnot_last]
        by_cases hle : j.val ≤ (additiveOuterLeadNode hmodel G).val
        · exact additivePrefixRaw_mem_of_le hmodel X G word sign ⟨j.castSucc, α⟩ hle
            (flagBandLift T.path j) (hcent_mem (Fin.le_def.mpr hle))
        · have hextr := hpres T hT hM hp_buf hp_poly herr sign j z hz hr_pres
          have hpdom := hext T hT hM hp_buf hp_poly herr sign j z
            (Nat.lt_of_not_ge hle) hz hextr hr_ext hr_rat
          exact additivePrefixRaw_mem_of_gt hmodel X G word sign ⟨j.castSucc, α⟩ hle
            (flagBandLift T.path j)
            ⟨hpdom, by
              rw [Set.mem_setOf_eq, complexOrdinaryPart_test_input_local]
              exact hord_ball T sign j z hz⟩
  · intro u hu hlast z hz _time _main _owned _region
    have hnot_root : u.label.1 ≠ 0 := by
      rw [hlast]
      intro h0
      have hv := congrArg Fin.val h0
      simp only [Fin.val_last, Fin.val_zero] at hv
      omega
    change ∃ r, (additiveRaw X (additiveChartData G) word (additiveTree X G word pd) pd.raw
        u.sign u.label).tag r = some T.path ∧
      T.input z ∈ (additiveRaw X (additiveChartData G) word (additiveTree X G word pd) pd.raw
        u.sign u.label).domain r
    unfold additiveRaw
    rw [ite_eq_right hnot_root]
    by_cases habs : labelAbsent_local (additiveTree X G word pd) u.sign u.label
    · rw [ite_eq_left habs]
      exact ⟨some T.path, rfl, Set.mem_univ _⟩
    · rw [ite_eq_right habs, dite_eq_left hlast]
      refine ⟨some T.path, rfl, ?_⟩
      change complexOrdinaryPart (T.input z) ∈
        (J.toPacketAtlas.coefficient u.sign (leafExponent_local u.label hlast)).domain
      rw [complexOrdinaryPart_test_input_local T z]
      have hleaf_mem := (hord_mem T u.sign u.owner z hz).2.1
      have hu_init : u ∈ P_init.working.domainUses := hu
      have hleaf_uses := Set.mem_iInter₂.mp hleaf_mem.1 u hu_init
      rw [dite_eq_left hlast] at hleaf_uses
      exact Set.inter_subset_left (connectedComponentIn_subset _ _ hleaf_uses)

end Hilbert16.AdditiveA
