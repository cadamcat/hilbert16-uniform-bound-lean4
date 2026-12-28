import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeLifted
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LiftedArgs
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.GeomArguments
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # The small arguments of an ordinary inner clock at the geometric point in the lifted logarithm -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The five lifted charge arguments of an ordinary inner clock, written with the outer exponential `HQ`,
the unit `U` and the lifted logarithmic combination `L`, are the components of `chargeLiftedArguments`. -/
private lemma ordinary_lifted_components (d : ℕ) (q Lo lθ HQ U L : ℂ) (hq : q ≠ 0)
    (hHQ : HQ = Complex.exp (-(1 / (d : ℂ)) * Lo))
    (hU : U = Complex.exp (-(1 / (d : ℂ)) * lθ))
    (hL : L = HQ * (Lo + lθ)) :
    ![chargePower d 1 q * HQ * U, chargePower d 1 q * U * (L - HQ * Complex.log q),
        U * L, HQ * U * Complex.log q, chargePower d (-1) q * Complex.log q] =
      chargeLiftedArguments d q (Lo + lθ) := by
  have hA : HQ * U = Complex.exp (-(Lo + lθ) / (d : ℂ)) := by
    rw [hHQ, hU, ← Complex.exp_add]
    congr 1
    ring
  have h0 : Complex.exp ((Complex.log q - (Lo + lθ)) / (d : ℂ)) =
      chargePower d 1 q * Complex.exp (-(Lo + lθ) / (d : ℂ)) := by
    unfold chargePower
    rw [Complex.cpow_def_of_ne_zero hq, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h4 : chargePower d (-1) q = Complex.exp (-Complex.log q / (d : ℂ)) := by
    unfold chargePower
    rw [Complex.cpow_def_of_ne_zero hq]
    congr 1
    push_cast
    ring
  unfold chargeLiftedArguments
  ext idx
  fin_cases idx
  · show chargePower d 1 q * HQ * U = Complex.exp ((Complex.log q - (Lo + lθ)) / (d : ℂ))
    rw [h0]
    linear_combination (chargePower d 1 q) * hA
  · show chargePower d 1 q * U * (L - HQ * Complex.log q) =
      Complex.exp ((Complex.log q - (Lo + lθ)) / (d : ℂ)) * ((Lo + lθ) - Complex.log q)
    rw [h0]
    linear_combination (chargePower d 1 q * U) * hL +
      (chargePower d 1 q * ((Lo + lθ) - Complex.log q)) * hA
  · show U * L = Complex.exp (-(Lo + lθ) / (d : ℂ)) * (Lo + lθ)
    linear_combination U * hL + (Lo + lθ) * hA
  · show HQ * U * Complex.log q = Complex.exp (-(Lo + lθ) / (d : ℂ)) * Complex.log q
    linear_combination (Complex.log q) * hA
  · show chargePower d (-1) q * Complex.log q = Complex.exp (-Complex.log q / (d : ℂ)) * Complex.log q
    rw [h4]

/-- A primary combination's coefficients at the nodes after its leading node are dependent. -/
private lemma primaryLead_dependent (P : PrimaryCombination D) {u : Fin m}
    (hu : F.coefficient (primaryLead P) u ≠ 0) : u ∉ Set.range F.freeNode :=
  P.polynomial_logs _ (Classical.choose_spec P.positive_leading).1.ne' u hu

/-- A dependent chart scale is the exponential of its node logarithm. -/
private lemma flagScales_eq_exp_nodeScaleLog_of_dependent (E : FlagChartExtension D)
    (x : ComplexSpace (n + k)) {u : Fin m} (hu : u ∉ Set.range F.freeNode) :
    flagScales E x u = Complex.exp (nodeScaleLog E u x) := by
  have hfix := congrFun (flagScaleVector_fixed_local (F := F)
    (E.background (complexOrdinaryPart x)) (complexFreePart x)) u
  have hdep := flagScaleStep_dependent_local (F := F) (E.background (complexOrdinaryPart x))
    (complexFreePart x) (flagScaleVector F (E.background (complexOrdinaryPart x))
      (complexFreePart x)) hu
  unfold nodeScaleLog flagScales
  exact hfix.symm.trans hdep

/-- For an ordinary inner clock, at the geometric point of every input the five analytic small arguments are the lifted
charge arguments of the inner clock and the lifted logarithm of the outer clock.

Proof sketch: the ordinary case of the proof of `additiveSmallArgs_geomPoint` (`Pending/PrefixLeadJets/SmallArgsPoint.lean`) without the
log identity of `Q`: `additiveSmallArgs` (`PrefixShiftsBase.lean:1520`, ordinary branch) with `qv := chartClock0Ord G (ord x) =
chartClock0Val G x` (`chartClock0Val_ordinary`); the slots by `additiveGeom_argument_formulas` (`GeomArguments.lean`): `y_{hQ} =
exp (−(1/d) outerLeadLog)`, `y_{block 1 u} = exp (−(1/d) outerLeadLog + nodeScaleLog u) = exp (−(1/d) outerLeadLog) Z_u`
(`flagScales_eq_exp_nodeScaleLog`, `polynomial_logs`), so `logQ_lin = exp (−(1/d) outerLeadLog) · Λ'` with
`Λ' = log A₀ + bg_i + log (1 + Θ_Q) + Σ_u F_{iu} Z_u = outerLiftedLog` (`nodeScaleLog`); `uQm = unitPower (−1/d) Θ_Q = exp (−(1/d) log (1 + Θ_Q))`.
Then each component is that of `chargeLiftedArguments d q Λ` (`ChargeLifted.lean`; `chargePower d (±1) q = exp (±(1/d) log q)`,
`Complex.cpow_def_of_ne_zero`, `q ≠ 0` not needed when written through `Complex.log`). Source: `06-additive.tex:1211–1252,1316–1320`. -/
theorem additiveSmallArgs_geomPoint_lifted_ordinary (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v) (x : ComplexSpace (n + k))
    (hq : chartClock0Val G x ≠ 0) :
    additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G x) =
      chargeLiftedArguments X.denominator (chartClock0Val G x) (outerLiftedLog hmodel X G x) := by
  have hqv : chartClock0Val G x = chartClock0Ord G (complexOrdinaryPart x) :=
    chartClock0Val_ordinary G hc x
  rw [hqv] at hq ⊢
  have hy1 : ∀ t : Fin (5 + 6 * m), (additiveGeomPoint hmodel X G x).1 t =
      (additiveGeomPresentation hmodel X G).argument t x := fun t => rfl
  have hy2 : (additiveGeomPoint hmodel X G x).2 = complexOrdinaryPart x := rfl
  obtain ⟨hHQ, -, -, hB1, -⟩ := additiveGeom_argument_formulas hmodel X G x
  have hU : unitPower (-1 / (X.denominator : ℝ))
      (additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)) =
      Complex.exp (-(1 / (X.denominator : ℂ)) *
        Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x))) := by
    unfold unitPower
    congr 1
    push_cast
    ring
  have hOL : outerLeadLog hmodel G x = (Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
      ((∑ v : Fin m, (F.coefficient (additiveOuterLeadNode hmodel G) v : ℂ) *
          flagScales (additiveChartExtension G) x v) +
        (additiveChartExtension G).background (complexOrdinaryPart x)
          (additiveOuterLeadNode hmodel G)) :=
    rfl
  have hsum : (∑ u : Fin m, if F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0 then
        (F.coefficient (additiveOuterLeadNode hmodel G) u : ℂ) *
          (additiveGeomPresentation hmodel X G).argument (slotBlock 1 u) x else 0) =
      (additiveGeomPresentation hmodel X G).argument (slotHQ m) x *
        ∑ u : Fin m, (F.coefficient (additiveOuterLeadNode hmodel G) u : ℂ) *
          flagScales (additiveChartExtension G) x u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : F.coefficient (additiveOuterLeadNode hmodel G) u = 0
    · simp [hu]
    · rw [if_pos hu, hB1 u hu, hHQ,
        flagScales_eq_exp_nodeScaleLog_of_dependent (additiveChartExtension G) x
          (primaryLead_dependent (G.primary (additiveOuterPrimaryIndex hmodel G)) hu),
        Complex.exp_add]
      ring
  have hL : (additiveGeomPresentation hmodel X G).argument (slotHQ m) x *
        ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          (additiveChartExtension G).background (complexOrdinaryPart x)
            (additiveOuterLeadNode hmodel G) +
          Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x))) +
      (∑ u : Fin m, if F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0 then
        (F.coefficient (additiveOuterLeadNode hmodel G) u : ℂ) *
          (additiveGeomPresentation hmodel X G).argument (slotBlock 1 u) x else 0) =
      (additiveGeomPresentation hmodel X G).argument (slotHQ m) x *
        (outerLeadLog hmodel G x +
          Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x))) := by
    rw [hsum, hOL]
    ring
  unfold additiveSmallArgs
  simp only [hc, hy1, hy2]
  exact ordinary_lifted_components X.denominator _ _ _ _ _ _ hq hHQ hU hL

end Hilbert16.AdditiveA
