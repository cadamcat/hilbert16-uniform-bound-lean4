import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.PrefixSupport
/-! # The side weight dominates the later charge coefficients -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The prefix side weight of the initial request of an additive plan is at most the minimum
side weight of the plan it is fitted into. -/
private theorem prefixPlan_sideWeight_exists_le (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    ∃ W : PacketRequest m n k b,
      additivePrefixSideWeight hmodel X G word W ≤
        (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight := by
  refine ⟨(buildInitialPlan_local ((additiveRawJet hmodel X G word (additiveChartData G)
    (additivePrefixData_mk hmodel X G word)).toCore (additiveMap_nodes_pos hmodel G)) R').working, ?_⟩
  exact fitPlanRoom_sideWeight _ _ _ _ _

/-- The side weight of every test of the plan dominates four times the mass of the later
coefficients of the charge shift against the leading coefficient `A₀`.

Proof sketch: `T.side_weight_guard` and `fitPlanRoom_sideWeight` (`OneRateLayers/PlanRoom.lean:196`,
the plan is `fitPlanRoom … (additivePrefixSideWeight hmodel X G word P.working)` by `additiveRequestPlan`,
`ChargeChart.lean:1941`) give `additivePrefixSideWeight hmodel X G word P.working ≤ sw`; then
`additivePrefixSideWeight_bounds` (`PrefixValues.lean:60`) gives
`dominanceSideWeight (chargeBaseShift hmodel G) i ≤ sw`. By `chargeBaseShift_leading_local`
(`PrefixValues.lean:866`) `chargeBaseShift i = A₀` and the earlier entries vanish, so
`dominanceSideWeight … i = 2 + 4 Σ_l |if l = i then 0 else c_l / A₀| ≥ 4 Σ_{l > i} |c_l| / A₀`
(`Finset.sum_le_sum_of_subset_of_nonneg`, `abs_div`, `Finset.sum_div`). Multiply by `A₀ > 0`.
Source: `02-flags.tex:581–634`; `06-additive.tex:1253–1269`. -/
theorem chargeMass_le_sideWeight (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b)
    (T : PacketTest F n b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working) :
    4 * (∑ u : Fin m, if additiveOuterLeadNode hmodel G < u then |chargeBaseShift hmodel G u| else 0) ≤
      additiveOuterLeadCoeff hmodel G * T.geometry.sideWeight := by
  obtain ⟨W, hW⟩ := prefixPlan_sideWeight_exists_le hmodel X G word R'
  have hsw : additivePrefixSideWeight hmodel X G word W ≤ T.geometry.sideWeight :=
    hW.trans T.side_weight_guard
  obtain ⟨-, -, -, hcharge₀, -⟩ := additivePrefixSideWeight_bounds hmodel X G word W hsw
  have hcharge : dominanceSideWeight (chargeBaseShift hmodel G) (additiveOuterLeadNode hmodel G) ≤
      T.geometry.sideWeight := hcharge₀
  obtain ⟨hcb_pos, hcb_eq, -⟩ := chargeBaseShift_leading_local hmodel G
  have hA0 : 0 < additiveOuterLeadCoeff hmodel G := additiveOuterLeadCoeff_pos hmodel G
  have hA0ne : additiveOuterLeadCoeff hmodel G ≠ 0 := hA0.ne'
  have hterm : ∀ l : Fin m,
      (if additiveOuterLeadNode hmodel G < l then |chargeBaseShift hmodel G l| else 0) ≤
        additiveOuterLeadCoeff hmodel G *
          |if l = additiveOuterLeadNode hmodel G then 0 else
            chargeBaseShift hmodel G l / chargeBaseShift hmodel G (additiveOuterLeadNode hmodel G)| := by
    intro l
    by_cases hl : l = additiveOuterLeadNode hmodel G
    · simp [hl]
    · rw [if_neg hl]
      by_cases hil : additiveOuterLeadNode hmodel G < l
      · rw [if_pos hil, abs_div, abs_of_pos hcb_pos, hcb_eq]
        exact le_of_eq (by field_simp)
      · rw [if_neg hil]
        exact mul_nonneg hA0.le (abs_nonneg _)
  have hsum : (∑ u : Fin m, if additiveOuterLeadNode hmodel G < u then |chargeBaseShift hmodel G u| else 0) ≤
      additiveOuterLeadCoeff hmodel G *
        ∑ l : Fin m, |if l = additiveOuterLeadNode hmodel G then 0 else
          chargeBaseShift hmodel G l / chargeBaseShift hmodel G (additiveOuterLeadNode hmodel G)| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => hterm l
  unfold dominanceSideWeight at hcharge
  have hmul := mul_le_mul_of_nonneg_left hcharge hA0.le
  linarith [hsum, hmul, hA0]

end Hilbert16.AdditiveA
