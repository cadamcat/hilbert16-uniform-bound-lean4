import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.GeomArguments
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ScaleNodeLog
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
/-! # The outer correction at the geometric point -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The first block index `0` of the geometric slots: slot `5 + u` for a node `u`. -/
private theorem slotBlock_zero_val (u : Fin m) : (slotBlock 0 u).val = 5 + u.val := by
  simp [slotBlock]

private theorem slotBlock_zero_not_lt (u : Fin m) : ¬ (slotBlock 0 u).val < 5 := by
  rw [slotBlock_zero_val]
  omega

/-- The exponential of the negated outer leading log is the inverse leading coefficient times the
exponential of the negated node log at the outer leading node. -/
private theorem exp_neg_outerLeadLog_eq (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    (x : ComplexSpace (n + k)) :
    Complex.exp (-outerLeadLog hmodel G x) =
      ((additiveOuterLeadCoeff hmodel G : ℝ) : ℂ)⁻¹ *
        Complex.exp (-nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x) := by
  have hexp : Complex.exp (Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) =
      ((additiveOuterLeadCoeff hmodel G : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (additiveOuterLeadCoeff_pos hmodel G)]
  unfold outerLeadLog
  rw [neg_add, Complex.exp_add, Complex.exp_neg ((Real.log (additiveOuterLeadCoeff hmodel G) : ℝ) : ℂ),
    hexp]

/-- The outer clock slot of the geometric presentation is the inverse outer leading term. -/
private theorem argument_slotZiInv (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) :
    (additiveGeomPresentation hmodel X G).argument (slotZiInv m) x =
      Complex.exp (-outerLeadLog hmodel G x) := by
  have hexp : additiveGeomExponent hmodel X G (slotZiInv m) =
      F.coefficient (additiveOuterLeadNode hmodel G) := by
    unfold additiveGeomExponent
    rw [dif_pos (show (slotZiInv m).val < 5 by simp [slotZiInv])]
    rfl
  have hfac : additiveGeomFactor hmodel X G (slotZiInv m) (complexOrdinaryPart x) =
      Complex.exp (-(additiveChartExtension G).background (complexOrdinaryPart x)
          (additiveOuterLeadNode hmodel G)) /
        ((additiveOuterLeadCoeff hmodel G : ℝ) : ℂ) := by
    unfold additiveGeomFactor
    rw [dif_pos (show (slotZiInv m).val < 5 by simp [slotZiInv])]
    rfl
  show flagShiftFrom (additiveChartExtension G) 0 (additiveGeomExponent hmodel X G (slotZiInv m)) x *
      additiveGeomFactor hmodel X G (slotZiInv m) (complexOrdinaryPart x) = _
  rw [hexp, hfac, exp_neg_outerLeadLog_eq hmodel G x]
  unfold flagShiftFrom nodeScaleLog
  simp only [Nat.zero_le, ↓reduceIte, neg_add, Complex.exp_add]
  ring

/-- The first block slot at a node `u` strictly after the outer leading node, with nonzero
coefficient of the outer primary combination, is the ratio of the two node scales. -/
private theorem argument_slotBlock0 (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) (u : Fin m)
    (hi : additiveOuterLeadNode hmodel G < u)
    (hu : (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0) :
    (additiveGeomPresentation hmodel X G).argument (slotBlock 0 u) x =
      Complex.exp (nodeScaleLog (additiveChartExtension G) u x -
        nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x) := by
  have hdiv : ((slotBlock 0 u).val - 5) / m = 0 := by
    rw [slotBlock_zero_val, Nat.add_sub_cancel_left]
    exact Nat.div_eq_of_lt u.isLt
  have hmod : ((slotBlock 0 u).val - 5) % m = u.val := by
    rw [slotBlock_zero_val, Nat.add_sub_cancel_left]
    exact Nat.mod_eq_of_lt u.isLt
  have hexp : additiveGeomExponent hmodel X G (slotBlock 0 u) =
      F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient u := by
    unfold additiveGeomExponent
    rw [dif_neg (slotBlock_zero_not_lt u)]
    simp only [hdiv, hmod, Fin.eta]
    unfold additiveGeomBlockExp
    simp [hi, hu]
  have hfac : additiveGeomFactor hmodel X G (slotBlock 0 u) (complexOrdinaryPart x) =
      Complex.exp ((additiveChartExtension G).background (complexOrdinaryPart x) u -
        (additiveChartExtension G).background (complexOrdinaryPart x)
          (additiveOuterLeadNode hmodel G)) := by
    unfold additiveGeomFactor
    rw [dif_neg (slotBlock_zero_not_lt u)]
    simp only [hdiv, hmod, Fin.eta]
    unfold additiveGeomBlockFactor
    simp [hi, hu]
  show flagShiftFrom (additiveChartExtension G) 0 (additiveGeomExponent hmodel X G (slotBlock 0 u)) x *
      additiveGeomFactor hmodel X G (slotBlock 0 u) (complexOrdinaryPart x) = _
  rw [hexp, hfac]
  unfold flagShiftFrom nodeScaleLog
  rw [← Complex.exp_add]
  congr 1
  simp only [Nat.zero_le, ↓reduceIte, Pi.sub_apply, Complex.ofReal_sub, sub_mul,
    Finset.sum_sub_distrib]
  ring

/-- At the geometric point of an input, `1 + Θ_Q` is the outer clock divided by its leading term
`exp (outerLeadLog) = A₀ Z_i`.

Proof sketch: unfold `additiveThetaQ` (`PrefixShifts.lean:1490`) at `additiveGeomPoint`
(`OuterBins.lean`), rewrite the slots by `additiveGeom_argument_formulas` (`GeomArguments.lean`,
slots `slotBlock 0 u` and `slotZiInv m`). On the right `chartClock1Val_eq_sum`
(`PrefixShifts.lean:820`) with `clockCoefficients_local (G.clockExpression 1) =` the coefficients
of `P1 := G.primary (additiveOuterPrimaryIndex hmodel G)` (`additiveMap_clockExpression_one`,
unfold `clockCoefficients_local`). For `P1.coefficient u ≠ 0` the node is dependent
(`P1.primary_logs`), so `flagScales E x u = exp (nodeScaleLog E u x)`
(`flagScales_eq_exp_nodeScaleLog`, `ScaleNodeLog.lean`). Multiply out `exp (-outerLeadLog)` =
`exp (-nodeScaleLog i) / A₀` (`Complex.exp_add`, `Complex.exp_neg`, `Complex.exp_log`): the term
`u = i` gives `1` (`P1.coefficient i = A₀`, `additiveOuterLeadCoeff`), terms `u < i` vanish
(`positive_leading`), terms `u > i` with `P1.coefficient u ≠ 0` give `(P1_u / A₀) exp (nsl u − nsl i)`,
the remaining terms vanish on both sides (`Finset.sum_congr`, `split_ifs`).
Source: `06-additive.tex:1211–1252`. -/
theorem one_add_additiveThetaQ_geomPoint (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) :
    1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x) =
      chartClock1Val G x * Complex.exp (-outerLeadLog hmodel G x) := by
  classical
  have hA0 : 0 < additiveOuterLeadCoeff hmodel G := additiveOuterLeadCoeff_pos hmodel G
  have hlow : ∀ u : Fin m, u < additiveOuterLeadNode hmodel G →
      (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u = 0 :=
    (Classical.choose_spec (G.primary (additiveOuterPrimaryIndex hmodel G)).positive_leading).2
  have hc1 : ∀ u : Fin m, clockCoefficients_local (G.clockExpression 1) u =
      (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u := by
    intro u
    rw [additiveMap_clockExpression_one hmodel G]
    rfl
  have hpt : ∀ u : Fin m,
      ((clockCoefficients_local (G.clockExpression 1) u : ℝ) : ℂ) *
          flagScales (additiveChartExtension G) x u *
        Complex.exp (-outerLeadLog hmodel G x) =
      (if u = additiveOuterLeadNode hmodel G then (1 : ℂ) else 0) +
        (if additiveOuterLeadNode hmodel G < u ∧
            (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0 then
          ((((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u /
              additiveOuterLeadCoeff hmodel G : ℝ)) : ℂ) *
            Complex.exp (nodeScaleLog (additiveChartExtension G) u x -
              nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x)
        else 0) := by
    intro u
    rw [hc1 u, exp_neg_outerLeadLog_eq hmodel G x]
    rcases lt_trichotomy u (additiveOuterLeadNode hmodel G) with h | h | h
    · have hnle : ¬ (additiveOuterLeadNode hmodel G < u) := not_lt.mpr h.le
      simp [hlow u h, h.ne, hnle]
    · subst h
      have hne : (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient
          (additiveOuterLeadNode hmodel G) ≠ 0 := hA0.ne'
      have hnot : ¬ (additiveOuterLeadNode hmodel G < additiveOuterLeadNode hmodel G ∧
          (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient
            (additiveOuterLeadNode hmodel G) ≠ 0) :=
        fun hh => lt_irrefl _ hh.1
      rw [flagScales_eq_exp_nodeScaleLog (additiveChartExtension G) x
        ((G.primary (additiveOuterPrimaryIndex hmodel G)).primary_logs _ hne),
        if_pos rfl, if_neg hnot, add_zero, Complex.exp_neg]
      have hA0c : ((additiveOuterLeadCoeff hmodel G : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast hA0.ne'
      have hE : Complex.exp (nodeScaleLog (additiveChartExtension G)
          (additiveOuterLeadNode hmodel G) x) ≠ 0 := Complex.exp_ne_zero _
      change ((additiveOuterLeadCoeff hmodel G : ℝ) : ℂ) *
          Complex.exp (nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x) *
          (((additiveOuterLeadCoeff hmodel G : ℝ) : ℂ)⁻¹ *
            (Complex.exp (nodeScaleLog (additiveChartExtension G)
              (additiveOuterLeadNode hmodel G) x))⁻¹) = 1
      field_simp
    · have hui : u ≠ additiveOuterLeadNode hmodel G := h.ne'
      rw [if_neg hui, zero_add]
      by_cases hc : (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u = 0
      · simp [hc]
      · have hcond : additiveOuterLeadNode hmodel G < u ∧
            (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0 := ⟨h, hc⟩
        rw [flagScales_eq_exp_nodeScaleLog (additiveChartExtension G) x
          ((G.primary (additiveOuterPrimaryIndex hmodel G)).primary_logs u hc),
          if_pos hcond, Complex.exp_sub, Complex.exp_neg]
        push_cast
        ring
  have hsum : (∑ u : Fin m, ((clockCoefficients_local (G.clockExpression 1) u : ℝ) : ℂ) *
        flagScales (additiveChartExtension G) x u) * Complex.exp (-outerLeadLog hmodel G x) =
      1 + ∑ u : Fin m, (if additiveOuterLeadNode hmodel G < u ∧
          (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0 then
          ((((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u /
              additiveOuterLeadCoeff hmodel G : ℝ)) : ℂ) *
            Complex.exp (nodeScaleLog (additiveChartExtension G) u x -
              nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x)
        else 0) := by
    rw [Finset.sum_mul]
    simp only [hpt, Finset.sum_add_distrib]
    simp
  have hθ : (∑ u : Fin m, if additiveOuterLeadNode hmodel G < u ∧
        (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0 then
          ((((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u /
              additiveOuterLeadCoeff hmodel G : ℝ)) : ℂ) *
            (additiveGeomPresentation hmodel X G).argument (slotBlock 0 u) x
        else 0) =
      ∑ u : Fin m, (if additiveOuterLeadNode hmodel G < u ∧
          (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0 then
          ((((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u /
              additiveOuterLeadCoeff hmodel G : ℝ)) : ℂ) *
            Complex.exp (nodeScaleLog (additiveChartExtension G) u x -
              nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x)
        else 0) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with h
    · rw [argument_slotBlock0 hmodel X G x u h.1 h.2]
    · rfl
  unfold additiveThetaQ additiveGeomPoint
  dsimp only
  rw [hθ, argument_slotZiInv hmodel X G x, chartClock1Val_eq_sum, add_mul, hsum]
  ring

end Hilbert16.AdditiveA
