import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixValueHolo
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-! # Holomorphy of the prefix value at the last band on the prefix ball -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- At the last band every small argument is extracted, so the evaluation point of the geometric
presentation has zero small arguments and the ordinary part of the point. -/
private theorem additiveGeomPresentation_pointAt_last (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (z : ComplexSpace (n + k)) :
    (additiveGeomPresentation hmodel X G).pointAt m z =
      ((fun _ => (0 : ℂ)), complexOrdinaryPart z) := by
  have hE : ∀ t, (additiveGeomPresentation hmodel X G).Early m t := fun t =>
    flagFirstIndex_lt_of_pos_local (additiveGeomExponent_positive hmodel X G t)
  unfold FlagPresentation.pointAt
  exact Prod.ext (funext fun t => ite_eq_left (hE t)) rfl

/-- At a point of the geometric ordinary domain with zero slots, the small arguments lie in the
ball of half the charge radius: the clock slots vanish, and the only surviving entry is the
ordinary power of the outer clock, bounded by the last clause of the ordinary target. -/
private theorem additiveSmallArgs_zero_mem (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (w : ComplexSpace n)
    (hw : w ∈ additiveGeomOrdDomain X G) :
    additiveSmallArgs hmodel X G ((fun _ => (0 : ℂ)), w) ∈
      Metric.ball (0 : Fin 5 → ℂ) (X.radius / 2) := by
  have hR : 0 < X.radius / 2 := half_pos X.radius_positive
  have hT : w ∈ additiveOrdTarget X G := additiveGeomOrdDomain_subset_target X G hw
  rw [mem_ball_zero_iff, pi_norm_lt_iff hR]
  intro i
  unfold additiveSmallArgs
  cases hc : G.clockExpression 0 with
  | primary r0 =>
      fin_cases i <;> simp [hR]
  | ordinary v =>
      have hM := hT.2.2.2.2
      simp only [hc] at hM
      have hMg := (germ_mem_additiveOrdTarget X G).2.2.2.2
      have hc0 : chartClock0Ord G (complexify b) = ((v.value b : ℝ) : ℂ) := by
        rw [chartClock0Ord_real_agreement G b
          (Metric.mem_ball_self (additiveChartExtension G).radius_positive), hc]
        rfl
      simp only [hc] at hMg
      rw [hc0] at hMg
      have hcb : ‖chargePower X.denominator (-1) (chartClock0Ord G w) *
          Complex.log (chartClock0Ord G w)‖ < X.radius / 2 := by
        linarith [hM.2.2, hMg.2.2]
      fin_cases i
      all_goals first
        | (simp [hR]; done)
        | simpa [hR] using hcb

/-- The zero-slot point over the geometric ordinary domain lies in the geometric room. -/
private theorem additiveGeomRoom_zero_mem (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (w : ComplexSpace n)
    (hw : w ∈ additiveGeomOrdDomain X G) :
    ((fun _ => (0 : ℂ)), w) ∈ additiveGeomRoom hmodel X G := by
  have hQ : additiveThetaQ hmodel G ((fun _ => (0 : ℂ)), w) = 0 := by
    unfold additiveThetaQ
    simp
  have hI : additiveThetaInner G ((fun _ => (0 : ℂ)), w) = 0 := by
    unfold additiveThetaInner
    split <;> simp
  exact ⟨hw, by rw [hQ]; norm_num, by rw [hI]; norm_num,
    additiveSmallArgs_zero_mem hmodel X G w hw⟩

/-- A point whose ordinary part lies in the geometric ordinary domain lies in the extraction domain
of the geometric presentation at the last band. -/
private theorem mem_extractDomain_last (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ additiveGeomOrdDomain X G) :
    x ∈ (additiveGeomPresentation hmodel X G).extractDomain m := by
  refine ⟨hx, ?_⟩
  rw [additiveGeomPresentation_pointAt_last]
  exact additiveGeomRoom_zero_mem hmodel X G _ hx

/-- At the last band the prefix domain is the extraction domain: every first index is below `m`,
so no band condition cuts it. -/
private theorem mem_additivePrefixDomain_last (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (sign : Bool)
    (x : ComplexSpace (n + k))
    (hx : x ∈ (additiveGeomPresentation hmodel X G).extractDomain m) :
    x ∈ additivePrefixDomain hmodel X G sign m := by
  have hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < m :=
    flagFirstIndex_lt_of_pos_local (outerLead_coeff_pos_local hmodel G).1
  unfold additivePrefixDomain
  dsimp only
  cases hc : G.clockExpression 0 with
  | ordinary _ =>
      dsimp only
      rw [ite_eq_right (not_le.mpr hs)]
      exact hx
  | primary r0 =>
      dsimp only
      rw [ite_eq_right (not_le.mpr (lt_of_le_of_lt (min_le_left _ _) (primaryLead (G.primary r0)).isLt)),
        ite_eq_right (not_le.mpr (primaryLead (G.primary r0)).isLt)]
      exact hx

/-- At the last band no bin weight is present. -/
private theorem not_additiveWeightedBand_last (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) : ¬ additiveWeightedBand hmodel G m := by
  have hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < m :=
    flagFirstIndex_lt_of_pos_local (outerLead_coeff_pos_local hmodel G).1
  unfold additiveWeightedBand
  cases hc : G.clockExpression 0 with
  | ordinary _ => exact not_le.mpr hs
  | primary r0 =>
      have hl : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < m :=
        flagFirstIndex_lt_of_pos_local
          (dependent_coeff_pos_local (primaryLead_not_free_local (G.primary r0))).1
      have hlm := (primaryLead (G.primary r0)).isLt
      rintro (h | ⟨-, h⟩ | ⟨-, -, h⟩)
      · exact absurd (h.trans (min_le_left _ _)) (not_le.mpr hlm)
      · exact absurd h (not_le.mpr hs)
      · exact absurd h (not_le.mpr hl)

/-- At the last band the prefix value is holomorphic at every point whose ordinary part lies in the
prefix ball `additivePrefixOrdRoom` (the room of `additivePrefixData_mk`): every small argument is extracted,
so the evaluation point is `(0, w)`, which lies in the room of the geometric presentation.
Source: `06-additive.tex:1713–1748`; `07-regular.tex:478–509`. -/
theorem analyticOnNhd_additivePrefixValue_last (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (ν : Space m) :
    AnalyticOnNhd ℂ (additivePrefixValue hmodel X G word sign m le_rfl ν)
      {x | complexOrdinaryPart x ∈ Metric.ball (complexify b) (additiveOrdRadius X G)} := by
  intro x hx
  have hw2 : complexOrdinaryPart x ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hx
  exact (analyticOnNhd_additivePrefixValue_of_not_weighted hmodel X G word sign m le_rfl ν
    (additiveOuterLeadNode hmodel G).isLt (not_additiveWeightedBand_last hmodel G))
    x (mem_additivePrefixDomain_last hmodel X G sign x
      (mem_extractDomain_last hmodel X G x hw2))

end Hilbert16.AdditiveA
