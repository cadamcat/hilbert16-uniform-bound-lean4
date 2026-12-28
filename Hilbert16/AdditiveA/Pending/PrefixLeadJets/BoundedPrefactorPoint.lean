import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.LogChoicePower
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ScaleNodeLog
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # The prefactors of an ordinary inner clock at the geometric point -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A shift monomial with lower index `0` is the exponential of minus its pairing with the flag
scales. -/
private theorem flagShiftFrom_zero_eq_exp (E : FlagChartExtension D) (ν : Space m)
    (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 ν x = Complex.exp (-∑ l : Fin m, ((ν l : ℝ) : ℂ) * flagScales E x l) := by
  simp [flagShiftFrom]

private theorem flagShiftFrom_zero_add (E : FlagChartExtension D) (ν₁ ν₂ : Space m)
    (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 (ν₁ + ν₂) x = flagShiftFrom E 0 ν₁ x * flagShiftFrom E 0 ν₂ x := by
  rw [flagShiftFrom_zero_eq_exp, flagShiftFrom_zero_eq_exp, flagShiftFrom_zero_eq_exp,
    ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  ring

private theorem flagShiftFrom_zero_sum {p : ℕ} (E : FlagChartExtension D) (g : Fin p → Space m)
    (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 (∑ t, g t) x = ∏ t, flagShiftFrom E 0 (g t) x := by
  simp only [flagShiftFrom_zero_eq_exp]
  rw [← Complex.exp_sum]
  congr 1
  simp only [Finset.sum_apply, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

private theorem smul_sub_scale_sum (Z : Fin m → ℂ) (p q : ℝ) (f g : Space m) :
    ∑ l : Fin m, (((p • f - q • g) l : ℝ) : ℂ) * Z l =
      (p : ℂ) * ∑ l : Fin m, ((f l : ℝ) : ℂ) * Z l -
        (q : ℂ) * ∑ l : Fin m, ((g l : ℝ) : ℂ) * Z l := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

/-- The one-node expansion: the shift and ordinary factor of a logarithmic choice at the lead node
multiply to the unit or to the node term `F_{uv} Z_v`. -/
private theorem logChoice_shift_mul_ord (E : FlagChartExtension D) (uLead : Fin m)
    (x : ComplexSpace (n + k))
    (hdep : ∀ v : Fin m, F.coefficient uLead v ≠ 0 → v ∉ Set.range F.freeNode)
    (o : Option (Fin m)) :
    flagShiftFrom E 0 (logChoiceShift F uLead o) x *
        logChoiceOrd E uLead (complexOrdinaryPart x) o =
      o.elim 1 (fun v => ((F.coefficient uLead v : ℝ) : ℂ) * flagScales E x v) := by
  cases o with
  | none =>
    simp [logChoiceShift, logChoiceOrd, flagShiftFrom_zero_eq_exp, Option.elim]
  | some v =>
    by_cases hc : F.coefficient uLead v ≠ 0
    · have hZ := flagScales_eq_exp_nodeScaleLog E x (hdep v hc)
      unfold nodeScaleLog at hZ
      have h1 : logChoiceShift F uLead (some v) = -F.coefficient v := by
        simp [logChoiceShift, hc]
      have h2 : logChoiceOrd E uLead (complexOrdinaryPart x) (some v) =
          ((F.coefficient uLead v : ℝ) : ℂ) * Complex.exp (E.background (complexOrdinaryPart x) v) := by
        simp [logChoiceOrd, hc]
      have hneg : -∑ l : Fin m, ((((-F.coefficient v) l : ℝ)) : ℂ) * flagScales E x l =
          ∑ l : Fin m, ((F.coefficient v l : ℝ) : ℂ) * flagScales E x l := by
        simp [Finset.sum_neg_distrib]
      simp only [Option.elim]
      rw [h1, h2, flagShiftFrom_zero_eq_exp, hneg, hZ, Complex.exp_add]
      ring
    · have h0 : F.coefficient uLead v = 0 := by simpa using hc
      simp [logChoiceShift, logChoiceOrd, flagShiftFrom_zero_eq_exp, h0, Option.elim]

/-- For an ordinary inner clock, the sum over the logarithmic choices of the shift monomials, the
ordinary factors and the units of the prefactor `π` of charge `n'` (with the inner prefactor
`q^{α/d} (log q)^e` kept as an ordinary function) is `exp (-n'(Q - q))` times the prefactor of the
actual clocks, given the principal logarithm of the outer clock as `outerLeadLog + log (1 + Θ_Q)`.

Proof sketch: as `largePrefactor_sum_geomPoint` (`LargePrefactorPoint.lean`) with only the outer
choices `δ`: unfold `boundedPrefactorShift`, `boundedPrefactorOrd`, `boundedFringePrefactorUnit`
(`PrefixShifts.lean:2527–2546,2694–2705`); `chartClock0Ord G (complexOrdinaryPart x) =
chartClock0Val G x` (`chartClock0Val_ordinary` at `hv`); `clockDiff_eq_chargeBaseShift_sum_local`
for the charge power; `hQlog` with `Complex.cpow_def_of_ne_zero` for `Q^{β/d}`;
`pow_add_sum_eq_sum_logChoice` (`LogChoicePower.lean`) with `flagScales_eq_exp_nodeScaleLog`
(`ScaleNodeLog.lean`; the nodes of `F.coefficient i` are dependent by `polynomial_logs`) for
`(log Q)^f`. Source: `06-additive.tex:1173–1196,1420–1430`. -/
theorem boundedPrefactor_sum_geomPoint (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hv : G.clockExpression 0 = .ordinary v)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (x : ComplexSpace (n + k))
    (hQne : chartClock1Val G x ≠ 0)
    (hQlog : Complex.log (chartClock1Val G x) = outerLeadLog hmodel G x +
      Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x))) :
    ∑ δ : Fin π.2.2.2 → Option (Fin m),
        flagShiftFrom (additiveChartExtension G) 0 (boundedPrefactorShift hmodel X G n' π.2.1 δ) x *
          boundedPrefactorOrd hmodel X G n' π.2.1 δ (complexOrdinaryPart x) *
          boundedFringePrefactorUnit hmodel X G π (logChoiceUnitCount δ)
            (additiveGeomPoint hmodel X G x) =
      Complex.exp (-(n' : ℂ) * (chartClock1Val G x - chartClock0Val G x)) *
        chargePrefactor X.denominator π (chartClock0Val G x) (chartClock1Val G x) := by
  have hq : chartClock0Val G x = chartClock0Ord G (complexOrdinaryPart x) :=
    chartClock0Val_ordinary G hv x
  have hgeom : (additiveGeomPoint hmodel X G x).2 = complexOrdinaryPart x := rfl
  have hdep : ∀ u : Fin m, F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0 →
      u ∉ Set.range F.freeNode := fun u hu =>
    (G.primary (additiveOuterPrimaryIndex hmodel G)).polynomial_logs
      (additiveOuterLeadNode hmodel G) (additiveOuterLeadCoeff_pos hmodel G).ne' u hu
  have hdiff := clockDiff_eq_chargeBaseShift_sum_local hmodel G x
  have hlogQ : Complex.log (chartClock1Val G x) =
      (Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
        (additiveChartExtension G).background (complexOrdinaryPart x)
          (additiveOuterLeadNode hmodel G) +
        Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)) +
        ∑ u : Fin m, ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) *
          flagScales (additiveChartExtension G) x u := by
    rw [hQlog]
    unfold outerLeadLog nodeScaleLog
    ring
  have hopt : ∀ o : Option (Fin m),
      flagShiftFrom (additiveChartExtension G) 0
          (logChoiceShift F (additiveOuterLeadNode hmodel G) o) x *
        logChoiceOrd (additiveChartExtension G) (additiveOuterLeadNode hmodel G)
          (complexOrdinaryPart x) o =
      o.elim 1 (fun u => ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) *
        flagScales (additiveChartExtension G) x u) :=
    logChoice_shift_mul_ord (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x hdep
  -- The factor that does not depend on the logarithmic choices.
  have hH : flagShiftFrom (additiveChartExtension G) 0
        ((n' : ℝ) • chargeBaseShift hmodel G -
          (((π.2.1 : ℤ) : ℝ) / (X.denominator : ℝ)) •
            F.coefficient (additiveOuterLeadNode hmodel G)) x *
      Complex.exp (-(n' : ℂ) * (chartClock1Ord G (complexOrdinaryPart x) -
        chartClock0Ord G (complexOrdinaryPart x))) *
      Complex.exp (((π.2.1 : ℤ) : ℂ) / (X.denominator : ℂ) *
        ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          (additiveChartExtension G).background (complexOrdinaryPart x)
            (additiveOuterLeadNode hmodel G))) *
      unitPower (((π.2.1 : ℤ) : ℝ) / (X.denominator : ℝ))
        (additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)) =
      Complex.exp (-(n' : ℂ) * (chartClock1Val G x - chartClock0Val G x)) *
        chartClock1Val G x ^ (((π.2.1 : ℤ) : ℂ) / (X.denominator : ℂ)) := by
    rw [flagShiftFrom_zero_eq_exp, smul_sub_scale_sum, Complex.cpow_def_of_ne_zero hQne, hdiff,
      hlogQ]
    unfold unitPower
    push_cast
    simp only [← Complex.exp_add]
    congr 1
    ring
  have hterm : ∀ δ : Fin π.2.2.2 → Option (Fin m),
      flagShiftFrom (additiveChartExtension G) 0 (boundedPrefactorShift hmodel X G n' π.2.1 δ) x *
          boundedPrefactorOrd hmodel X G n' π.2.1 δ (complexOrdinaryPart x) *
          boundedFringePrefactorUnit hmodel X G π (logChoiceUnitCount δ)
            (additiveGeomPoint hmodel X G x) =
        Complex.exp (-(n' : ℂ) * (chartClock1Val G x - chartClock0Val G x)) *
          chartClock1Val G x ^ (((π.2.1 : ℤ) : ℂ) / (X.denominator : ℂ)) *
          (chargePower X.denominator π.1 (chartClock0Ord G (complexOrdinaryPart x)) *
            Complex.log (chartClock0Ord G (complexOrdinaryPart x)) ^ π.2.2.1) *
          ((∏ t, (δ t).elim 1 (fun u => ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) *
              flagScales (additiveChartExtension G) x u)) *
            ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
              (additiveChartExtension G).background (complexOrdinaryPart x)
                (additiveOuterLeadNode hmodel G) +
              Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x))) ^
              logChoiceUnitCount δ) := by
    intro δ
    have hprod : (∏ t, flagShiftFrom (additiveChartExtension G) 0
          (logChoiceShift F (additiveOuterLeadNode hmodel G) (δ t)) x) *
        ∏ t, logChoiceOrd (additiveChartExtension G) (additiveOuterLeadNode hmodel G)
          (complexOrdinaryPart x) (δ t) =
        ∏ t, (δ t).elim 1 (fun u => ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) *
          flagScales (additiveChartExtension G) x u) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun t _ => hopt (δ t))
    simp only [boundedPrefactorShift, boundedPrefactorOrd, boundedFringePrefactorUnit,
      unitLogFactorQ]
    rw [hgeom, flagShiftFrom_zero_add, flagShiftFrom_zero_sum, ← hprod, ← hH]
    ring
  have hsum : ∑ δ : Fin π.2.2.2 → Option (Fin m),
      (∏ t, (δ t).elim 1 (fun u => ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) *
          flagScales (additiveChartExtension G) x u)) *
        ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          (additiveChartExtension G).background (complexOrdinaryPart x)
            (additiveOuterLeadNode hmodel G) +
          Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x))) ^
            logChoiceUnitCount δ =
      ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          (additiveChartExtension G).background (complexOrdinaryPart x)
            (additiveOuterLeadNode hmodel G) +
          Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)) +
        ∑ u : Fin m, ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) *
          flagScales (additiveChartExtension G) x u) ^ π.2.2.2 := by
    rw [pow_add_sum_eq_sum_logChoice]
    exact Finset.sum_congr rfl (fun δ _ => mul_comm _ _)
  have hAQ : (Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          (additiveChartExtension G).background (complexOrdinaryPart x)
            (additiveOuterLeadNode hmodel G) +
          Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)) +
        ∑ u : Fin m, ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) *
          flagScales (additiveChartExtension G) x u = Complex.log (chartClock1Val G x) := by
    rw [hlogQ]
  rw [Finset.sum_congr rfl (fun δ _ => hterm δ), ← Finset.mul_sum, hsum, hAQ]
  unfold chargePrefactor chargePower
  rw [hq]
  ring

end Hilbert16.AdditiveA
