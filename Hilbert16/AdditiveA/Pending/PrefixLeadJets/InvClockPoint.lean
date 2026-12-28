import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.GeomArguments
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ScaleNodeLog
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ThetaQPoint
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # The inverse outer clock at the geometric point -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- At the geometric point, `1 + Θ_Q` equals the outer clock `chartClock1Val` times
`exp (-outerLeadLog)`. This is the statement of `one_add_additiveThetaQ_geomPoint`
(`ThetaQPoint.lean`), proved here directly. Source: `06-additive.tex:1211–1252`. -/
private theorem oneAdd_additiveThetaQ_geomPoint_aux (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) :
    1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x) =
      chartClock1Val G x * Complex.exp (-outerLeadLog hmodel G x) := by
  obtain ⟨-, h2, h3, -, -⟩ := additiveGeom_argument_formulas hmodel X G x
  have hA0 : 0 < additiveOuterLeadCoeff hmodel G := additiveOuterLeadCoeff_pos hmodel G
  have hcoef : (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient
      (additiveOuterLeadNode hmodel G) = additiveOuterLeadCoeff hmodel G := rfl
  have hi0 : (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient
      (additiveOuterLeadNode hmodel G) ≠ 0 := by
    rw [hcoef]
    exact hA0.ne'
  have hlt : ∀ u : Fin m, u < additiveOuterLeadNode hmodel G →
      (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u = 0 := fun u hu =>
    (Classical.choose_spec (G.primary (additiveOuterPrimaryIndex hmodel G)).positive_leading).2
      u hu
  have hdep : ∀ u : Fin m, (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0 →
      flagScales (additiveChartExtension G) x u =
        Complex.exp (nodeScaleLog (additiveChartExtension G) u x) := fun u hu =>
    flagScales_eq_exp_nodeScaleLog (additiveChartExtension G) x
      ((G.primary (additiveOuterPrimaryIndex hmodel G)).primary_logs u hu)
  have hexp : Complex.exp (-outerLeadLog hmodel G x) =
      ((additiveOuterLeadCoeff hmodel G : ℝ) : ℂ)⁻¹ *
        Complex.exp (-nodeScaleLog (additiveChartExtension G)
          (additiveOuterLeadNode hmodel G) x) := by
    unfold outerLeadLog
    rw [neg_add, Complex.exp_add]
    congr 1
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hA0]
  have hpt : ∀ u : Fin m,
      (((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u : ℝ) : ℂ) *
          flagScales (additiveChartExtension G) x u * Complex.exp (-outerLeadLog hmodel G x) =
        (if additiveOuterLeadNode hmodel G < u ∧
            (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0 then
          ((((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u /
            additiveOuterLeadCoeff hmodel G : ℝ)) : ℂ) *
            (additiveGeomPresentation hmodel X G).argument (slotBlock 0 u) x
        else 0) + (if u = additiveOuterLeadNode hmodel G then 1 else 0) := by
    intro u
    by_cases hu0 : (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u = 0
    · have hne : u ≠ additiveOuterLeadNode hmodel G := by
        intro h
        rw [h] at hu0
        exact hi0 hu0
      simp [hu0, hne]
    · rcases lt_trichotomy (additiveOuterLeadNode hmodel G) u with hiu | hiu | hui
      · rw [if_pos (And.intro hiu hu0), if_neg hiu.ne', h3 u hiu hu0, hdep u hu0, hexp,
          sub_eq_add_neg, Complex.exp_add]
        push_cast
        ring
      · have hnlt : ¬ (additiveOuterLeadNode hmodel G < additiveOuterLeadNode hmodel G ∧
            (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient
              (additiveOuterLeadNode hmodel G) ≠ 0) := fun h => lt_irrefl _ h.1
        rw [← hiu, if_neg hnlt, if_pos rfl, hdep _ hi0, hexp, hcoef]
        have hA0c : ((additiveOuterLeadCoeff hmodel G : ℝ) : ℂ) *
            ((additiveOuterLeadCoeff hmodel G : ℝ) : ℂ)⁻¹ = 1 :=
          mul_inv_cancel₀ (by exact_mod_cast hA0.ne')
        have hEf : Complex.exp (nodeScaleLog (additiveChartExtension G)
            (additiveOuterLeadNode hmodel G) x) * Complex.exp (-nodeScaleLog
            (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x) = 1 := by
          rw [← Complex.exp_add]
          simp
        linear_combination (Complex.exp (nodeScaleLog (additiveChartExtension G)
            (additiveOuterLeadNode hmodel G) x) * Complex.exp (-nodeScaleLog
            (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x)) * hA0c + hEf
      · exact absurd (hlt u hui) hu0
  unfold additiveThetaQ
  dsimp only [additiveGeomPoint]
  rw [h2, chartClock1Val_eq_sum, additiveMap_clockExpression_one hmodel G]
  dsimp only [clockCoefficients_local]
  rw [add_mul, Finset.sum_mul, Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- At the geometric point of an input, `invClockQ = h_Q^d (1 + Θ_Q)⁻¹` is the inverse outer
clock (both sides `0` when the clock vanishes).

Proof sketch: unfold `invClockQ` (`PrefixShifts.lean:2668`, `y.1 (slotHQ m) ^ d *
(1 + additiveThetaQ hmodel G y)⁻¹`); rewrite `y.1 (slotHQ m)` by `additiveGeom_argument_formulas`
(`GeomArguments.lean`) and `1 + Θ_Q` by `one_add_additiveThetaQ_geomPoint` (`ThetaQPoint.lean`).
`exp (-(1/d) L) ^ d = exp (-L)` (`← Complex.exp_nat_mul`, `d ≠ 0` from `X.denominator_pos`,
`field_simp`), then `(Q * exp (-L))⁻¹ = Q⁻¹ * exp (-L)⁻¹` (`mul_inv`) and
`exp (-L) * exp (-L)⁻¹ = 1` (`Complex.exp_ne_zero`). Source: `06-additive.tex:1211–1252`. -/
theorem invClockQ_geomPoint (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) :
    invClockQ hmodel X G (additiveGeomPoint hmodel X G x) = (chartClock1Val G x)⁻¹ := by
  obtain ⟨h1, -, -, -, -⟩ := additiveGeom_argument_formulas hmodel X G x
  have hy : (additiveGeomPoint hmodel X G x).1 (slotHQ m) =
      Complex.exp (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G x) := h1
  have hd : (X.denominator : ℂ) ≠ 0 := by exact_mod_cast X.denominator_pos.ne'
  have hE0 : Complex.exp (-outerLeadLog hmodel G x) ≠ 0 := Complex.exp_ne_zero _
  have hexpd : (X.denominator : ℂ) * (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G x) =
      -outerLeadLog hmodel G x := by
    field_simp
  unfold invClockQ
  rw [hy, oneAdd_additiveThetaQ_geomPoint_aux hmodel X G x, ← Complex.exp_nat_mul, hexpd, mul_inv,
    mul_left_comm, mul_inv_cancel₀ hE0, mul_one]

end Hilbert16.AdditiveA
