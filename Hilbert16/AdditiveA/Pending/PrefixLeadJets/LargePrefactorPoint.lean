import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.LogChoicePower
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ScaleNodeLog
import Hilbert16.AdditiveA.PrefixShifts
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
/-! # The large prefactors at the geometric point -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A flag shift monomial at the first node is the exponential of minus the weighted sum of the
complex flag scales. -/
private theorem flagShiftFrom_zero_eq_exp (E : FlagChartExtension D) (x : ComplexSpace (n + k))
    (ν : Space m) :
    flagShiftFrom E 0 ν x = Complex.exp (-∑ u : Fin m, ((ν u : ℝ) : ℂ) * flagScales E x u) := by
  simp [flagShiftFrom]

/-- The exponent of a flag shift is additive in the exponent vector. -/
private theorem flagExp_add (Z : Fin m → ℂ) (ν μ : Space m) :
    ∑ u : Fin m, (((ν + μ) u : ℝ) : ℂ) * Z u =
      ∑ u : Fin m, ((ν u : ℝ) : ℂ) * Z u + ∑ u : Fin m, ((μ u : ℝ) : ℂ) * Z u := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [add_mul]

/-- The exponent of a flag shift is subtractive in the exponent vector. -/
private theorem flagExp_sub (Z : Fin m → ℂ) (ν μ : Space m) :
    ∑ u : Fin m, (((ν - μ) u : ℝ) : ℂ) * Z u =
      ∑ u : Fin m, ((ν u : ℝ) : ℂ) * Z u - ∑ u : Fin m, ((μ u : ℝ) : ℂ) * Z u := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [sub_mul]

/-- The exponent of a flag shift is homogeneous in the exponent vector. -/
private theorem flagExp_smul (Z : Fin m → ℂ) (c : ℝ) (ν : Space m) :
    ∑ u : Fin m, (((c • ν) u : ℝ) : ℂ) * Z u =
      ((c : ℝ) : ℂ) * ∑ u : Fin m, ((ν u : ℝ) : ℂ) * Z u := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [mul_assoc]

/-- The exponent of a flag shift is additive over a finite family of exponent vectors. -/
private theorem flagExp_sum {ι : Type*} (s : Finset ι) (f : ι → Space m) (Z : Fin m → ℂ) :
    ∑ u : Fin m, (((∑ t ∈ s, f t) u : ℝ) : ℂ) * Z u =
      ∑ t ∈ s, ∑ u : Fin m, ((f t u : ℝ) : ℂ) * Z u := by
  simp only [Finset.sum_apply, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- A double sum of products with a common constant factor pulls out as a product of two sums. -/
private theorem sum_sum_factor {ι κ : Type*} [Fintype ι] [Fintype κ] (K : ℂ) (A : ι → ℂ)
    (B : κ → ℂ) :
    ∑ i, ∑ j, K * A i * B j = K * (∑ i, A i) * ∑ j, B j := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- One logarithmic choice contributes `1` when it chooses the unit factor and the coefficient
times the flag scale of the node when it chooses a node `v` with nonzero coefficient. -/
private theorem logChoice_factor (E : FlagChartExtension D) (x : ComplexSpace (n + k)) (u : Fin m)
    (hdep : ∀ v, F.coefficient u v ≠ 0 → v ∉ Set.range F.freeNode) (γt : Option (Fin m)) :
    flagShiftFrom E 0 (logChoiceShift F u γt) x * logChoiceOrd E u (complexOrdinaryPart x) γt =
      γt.elim 1 (fun v => (F.coefficient u v : ℂ) * flagScales E x v) := by
  cases γt with
  | none => simp [flagShiftFrom_zero_eq_exp, logChoiceShift, logChoiceOrd]
  | some v =>
    by_cases hv : F.coefficient u v ≠ 0
    · have hN := flagScales_eq_exp_nodeScaleLog E x (hdep v hv)
      simp only [logChoiceShift, logChoiceOrd, ne_eq, hv, not_false_eq_true, ↓reduceIte,
        Option.elim]
      rw [flagShiftFrom_zero_eq_exp, hN]
      unfold nodeScaleLog
      rw [Complex.exp_add]
      have hneg : -∑ j : Fin m, (((-F.coefficient v) j : ℝ) : ℂ) * flagScales E x j =
          ∑ j : Fin m, (F.coefficient v j : ℂ) * flagScales E x j := by
        simp [Finset.sum_neg_distrib]
      rw [hneg]
      ring
    · have hv' : F.coefficient u v = 0 := not_not.mp hv
      simp [flagShiftFrom_zero_eq_exp, logChoiceShift, logChoiceOrd, hv']

/-- For a primary inner clock, the sum over the logarithmic choices of the shift monomials, the
ordinary factors and the units of the large prefactor `π` of charge `n'` is the charge power
`exp (-n'(Q - q))` times the prefactor `q^{α/d} Q^{β/d} (log q)^e (log Q)^f` of the actual clocks,
given the principal logarithms of the clocks as lifted leading logarithms plus unit logarithms.

Proof sketch: `flagShiftFrom E 0` is multiplicative in the exponent (unfold, `Finset.sum_add_distrib`,
`Complex.exp_add`; `Finset.sum` over `t` gives a product). Unfold `largePrefactorShift`,
`largePrefactorOrd`, `largePrefactorUnit`, `unitPower`, `unitLogFactorInner`, `unitLogFactorQ`
(`PrefixShifts.lean:2497–2525,2654–2693`). Group:
(1) `exp (-n' Σ c_u Z_u) * exp (-n' (clock1Ord - clock0Ord)) = exp (-n' (Q - q))` by
`clockDiff_eq_chargeBaseShift_sum_local` (`PrefixValues.lean:897`);
(2) `exp ((α/d) Σ F_{l u} Z_u) exp ((α/d)(log A₁ + B_l)) unitPower (α/d) Θ_q =
exp ((α/d) log q) = chargePower d α q` (`hqlog`, `Complex.cpow_def_of_ne_zero`), likewise `Q^{β/d}`;
(3) for each `t`, `flagShiftFrom E 0 (logChoiceShift F l (γ t)) x * logChoiceOrd E l w (γ t)` is `1`
for `none` and `F_{l v} Z_v` for `some v` (`Z_v = exp (nodeScaleLog v)`, `flagScales_eq_exp_nodeScaleLog`,
`v` dependent by `polynomial_logs`; both sides `0` when `F_{l v} = 0`), so
`Σ_γ unitLogFactorInner^{#none} Π_t … = (log A₁ + B_l + log (1 + Θ_q) + Σ_v F_{l v} Z_v)^e = (log q)^e`
by `pow_add_sum_eq_sum_logChoice` (`LogChoicePower.lean`) and `hqlog`; likewise `(log Q)^f` over `δ`.
The double sum factors (`Finset.sum_mul_sum`). Source: `06-additive.tex:1173–1196,1420–1430`. -/
theorem largePrefactor_sum_geomPoint (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (x : ComplexSpace (n + k))
    (hQne : chartClock1Val G x ≠ 0)
    (hQlog : Complex.log (chartClock1Val G x) = outerLeadLog hmodel G x +
      Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)))
    (hqne : chartClock0Val G x ≠ 0)
    (hqlog : Complex.log (chartClock0Val G x) = innerLeadLog G r0 x +
      Complex.log (1 + additiveThetaInner G (additiveGeomPoint hmodel X G x))) :
    ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
        flagShiftFrom (additiveChartExtension G) 0 (largePrefactorShift hmodel X G r0 n' π γ δ) x *
          largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x) *
          largePrefactorUnit hmodel X G r0 π (logChoiceUnitCount γ) (logChoiceUnitCount δ)
            (additiveGeomPoint hmodel X G x) =
      Complex.exp (-(n' : ℂ) * (chartClock1Val G x - chartClock0Val G x)) *
        chargePrefactor X.denominator π (chartClock0Val G x) (chartClock1Val G x) := by
  have hP0 : (G.primary r0).coefficient (primaryLead (G.primary r0)) ≠ 0 :=
    (Classical.choose_spec (G.primary r0).positive_leading).1.ne'
  have hP1 : (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient
      (additiveOuterLeadNode hmodel G) ≠ 0 :=
    (additiveOuterLeadCoeff_pos hmodel G).ne'
  have hdepL : ∀ v, F.coefficient (primaryLead (G.primary r0)) v ≠ 0 →
      v ∉ Set.range F.freeNode :=
    fun v hv => (G.primary r0).polynomial_logs _ hP0 v hv
  have hdepI : ∀ v, F.coefficient (additiveOuterLeadNode hmodel G) v ≠ 0 →
      v ∉ Set.range F.freeNode :=
    fun v hv => (G.primary (additiveOuterPrimaryIndex hmodel G)).polynomial_logs _ hP1 v hv
  have hgeom2 : (additiveGeomPoint hmodel X G x).2 = complexOrdinaryPart x := rfl
  have hΔ := clockDiff_eq_chargeBaseShift_sum_local hmodel G x
  have hqlog' : Complex.log (chartClock0Val G x) =
      (Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) : ℂ) +
        (∑ v : Fin m, (F.coefficient (primaryLead (G.primary r0)) v : ℂ) *
            flagScales (additiveChartExtension G) x v +
          (additiveChartExtension G).background (complexOrdinaryPart x)
            (primaryLead (G.primary r0))) +
        Complex.log (1 + additiveThetaInner G (additiveGeomPoint hmodel X G x)) := by
    rw [hqlog]
    simp only [innerLeadLog, nodeScaleLog]

  have hQlog' : Complex.log (chartClock1Val G x) =
      (Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
        (∑ v : Fin m, (F.coefficient (additiveOuterLeadNode hmodel G) v : ℂ) *
            flagScales (additiveChartExtension G) x v +
          (additiveChartExtension G).background (complexOrdinaryPart x)
            (additiveOuterLeadNode hmodel G)) +
        Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)) := by
    rw [hQlog]
    simp only [outerLeadLog, nodeScaleLog]
  have hA_in : unitLogFactorInner G r0 (additiveGeomPoint hmodel X G x) +
      ∑ v : Fin m, (F.coefficient (primaryLead (G.primary r0)) v : ℂ) *
        flagScales (additiveChartExtension G) x v = Complex.log (chartClock0Val G x) := by
    rw [hqlog']
    simp only [unitLogFactorInner, hgeom2]
    ring
  have hA_out : unitLogFactorQ hmodel G (additiveGeomPoint hmodel X G x) +
      ∑ v : Fin m, (F.coefficient (additiveOuterLeadNode hmodel G) v : ℂ) *
        flagScales (additiveChartExtension G) x v = Complex.log (chartClock1Val G x) := by
    rw [hQlog']
    simp only [unitLogFactorQ, hgeom2]
    ring
  have hshift : ∀ (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)),
      flagShiftFrom (additiveChartExtension G) 0 (largePrefactorShift hmodel X G r0 n' π γ δ) x =
        Complex.exp (-(((n' : ℝ) : ℂ) * ∑ u : Fin m,
            ((chargeBaseShift hmodel G u : ℝ) : ℂ) * flagScales (additiveChartExtension G) x u)) *
        Complex.exp ((((π.1 : ℝ) / (X.denominator : ℝ) : ℝ) : ℂ) * ∑ u : Fin m,
            ((F.coefficient (primaryLead (G.primary r0)) u : ℝ) : ℂ) *
              flagScales (additiveChartExtension G) x u) *
        Complex.exp ((((π.2.1 : ℝ) / (X.denominator : ℝ) : ℝ) : ℂ) * ∑ u : Fin m,
            ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) *
              flagScales (additiveChartExtension G) x u) *
        ((∏ t, flagShiftFrom (additiveChartExtension G) 0
            (logChoiceShift F (primaryLead (G.primary r0)) (γ t)) x) *
          ∏ t, flagShiftFrom (additiveChartExtension G) 0
            (logChoiceShift F (additiveOuterLeadNode hmodel G) (δ t)) x) := by
    intro γ δ
    simp only [flagShiftFrom_zero_eq_exp]
    rw [← Complex.exp_sum, ← Complex.exp_sum]
    simp only [← Complex.exp_add]
    congr 1
    simp only [largePrefactorShift, flagExp_add, flagExp_sub, flagExp_smul, flagExp_sum,
      Finset.sum_neg_distrib]
    ring
  have hord_eq : ∀ (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)),
      largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x) =
        Complex.exp (-(n' : ℂ) * (chartClock1Ord G (complexOrdinaryPart x) -
            chartClock0Ord G (complexOrdinaryPart x))) *
        Complex.exp ((π.1 : ℂ) / (X.denominator : ℂ) *
            ((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) : ℂ) +
              (additiveChartExtension G).background (complexOrdinaryPart x)
                (primaryLead (G.primary r0)))) *
        Complex.exp ((π.2.1 : ℂ) / (X.denominator : ℂ) *
            ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
              (additiveChartExtension G).background (complexOrdinaryPart x)
                (additiveOuterLeadNode hmodel G))) *
        (∏ t, logChoiceOrd (additiveChartExtension G) (primaryLead (G.primary r0))
            (complexOrdinaryPart x) (γ t)) *
        (∏ t, logChoiceOrd (additiveChartExtension G) (additiveOuterLeadNode hmodel G)
            (complexOrdinaryPart x) (δ t)) := fun _ _ => rfl
  have hunit_eq : ∀ uE vE : ℕ,
      largePrefactorUnit hmodel X G r0 π uE vE (additiveGeomPoint hmodel X G x) =
        unitPower ((π.1 : ℝ) / (X.denominator : ℝ))
            (additiveThetaInner G (additiveGeomPoint hmodel X G x)) *
        unitPower ((π.2.1 : ℝ) / (X.denominator : ℝ))
            (additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)) *
        unitLogFactorInner G r0 (additiveGeomPoint hmodel X G x) ^ uE *
        unitLogFactorQ hmodel G (additiveGeomPoint hmodel X G x) ^ vE := fun _ _ => rfl
  have hC : Complex.exp (-(((n' : ℝ) : ℂ) * ∑ u : Fin m,
            ((chargeBaseShift hmodel G u : ℝ) : ℂ) * flagScales (additiveChartExtension G) x u)) *
        Complex.exp ((((π.1 : ℝ) / (X.denominator : ℝ) : ℝ) : ℂ) * ∑ u : Fin m,
            ((F.coefficient (primaryLead (G.primary r0)) u : ℝ) : ℂ) *
              flagScales (additiveChartExtension G) x u) *
        Complex.exp ((((π.2.1 : ℝ) / (X.denominator : ℝ) : ℝ) : ℂ) * ∑ u : Fin m,
            ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) *
              flagScales (additiveChartExtension G) x u) *
        Complex.exp (-(n' : ℂ) * (chartClock1Ord G (complexOrdinaryPart x) -
            chartClock0Ord G (complexOrdinaryPart x))) *
        Complex.exp ((π.1 : ℂ) / (X.denominator : ℂ) *
            ((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) : ℂ) +
              (additiveChartExtension G).background (complexOrdinaryPart x)
                (primaryLead (G.primary r0)))) *
        Complex.exp ((π.2.1 : ℂ) / (X.denominator : ℂ) *
            ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
              (additiveChartExtension G).background (complexOrdinaryPart x)
                (additiveOuterLeadNode hmodel G))) *
        unitPower ((π.1 : ℝ) / (X.denominator : ℝ))
            (additiveThetaInner G (additiveGeomPoint hmodel X G x)) *
        unitPower ((π.2.1 : ℝ) / (X.denominator : ℝ))
            (additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)) =
      Complex.exp (-(n' : ℂ) * (chartClock1Val G x - chartClock0Val G x)) *
        chargePower X.denominator π.1 (chartClock0Val G x) *
        chargePower X.denominator π.2.1 (chartClock1Val G x) := by
    unfold unitPower chargePower
    rw [Complex.cpow_def_of_ne_zero hqne, Complex.cpow_def_of_ne_zero hQne]
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (n' : ℂ) * hΔ +
      (-((π.1 : ℂ) / (X.denominator : ℂ))) * hqlog' +
      (-((π.2.1 : ℂ) / (X.denominator : ℂ))) * hQlog'
  have hterm : ∀ (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)),
      flagShiftFrom (additiveChartExtension G) 0 (largePrefactorShift hmodel X G r0 n' π γ δ) x *
        largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x) *
        largePrefactorUnit hmodel X G r0 π (logChoiceUnitCount γ) (logChoiceUnitCount δ)
          (additiveGeomPoint hmodel X G x) =
      Complex.exp (-(n' : ℂ) * (chartClock1Val G x - chartClock0Val G x)) *
        chargePower X.denominator π.1 (chartClock0Val G x) *
        chargePower X.denominator π.2.1 (chartClock1Val G x) *
        (((∏ t, flagShiftFrom (additiveChartExtension G) 0
              (logChoiceShift F (primaryLead (G.primary r0)) (γ t)) x *
            logChoiceOrd (additiveChartExtension G) (primaryLead (G.primary r0))
              (complexOrdinaryPart x) (γ t)) *
          unitLogFactorInner G r0 (additiveGeomPoint hmodel X G x) ^ logChoiceUnitCount γ)) *
        ((∏ t, flagShiftFrom (additiveChartExtension G) 0
              (logChoiceShift F (additiveOuterLeadNode hmodel G) (δ t)) x *
            logChoiceOrd (additiveChartExtension G) (additiveOuterLeadNode hmodel G)
              (complexOrdinaryPart x) (δ t)) *
          unitLogFactorQ hmodel G (additiveGeomPoint hmodel X G x) ^ logChoiceUnitCount δ) := by
    intro γ δ
    rw [hshift γ δ, hord_eq γ δ, hunit_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← hC]
    ring
  have hGam : ∑ γ : Fin π.2.2.1 → Option (Fin m),
      (∏ t, flagShiftFrom (additiveChartExtension G) 0
          (logChoiceShift F (primaryLead (G.primary r0)) (γ t)) x *
        logChoiceOrd (additiveChartExtension G) (primaryLead (G.primary r0))
          (complexOrdinaryPart x) (γ t)) *
        unitLogFactorInner G r0 (additiveGeomPoint hmodel X G x) ^ logChoiceUnitCount γ =
      Complex.log (chartClock0Val G x) ^ π.2.2.1 := by
    rw [← hA_in, pow_add_sum_eq_sum_logChoice]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [logChoice_factor (additiveChartExtension G) x (primaryLead (G.primary r0)) hdepL]
    ring
  have hDel : ∑ δ : Fin π.2.2.2 → Option (Fin m),
      (∏ t, flagShiftFrom (additiveChartExtension G) 0
          (logChoiceShift F (additiveOuterLeadNode hmodel G) (δ t)) x *
        logChoiceOrd (additiveChartExtension G) (additiveOuterLeadNode hmodel G)
          (complexOrdinaryPart x) (δ t)) *
        unitLogFactorQ hmodel G (additiveGeomPoint hmodel X G x) ^ logChoiceUnitCount δ =
      Complex.log (chartClock1Val G x) ^ π.2.2.2 := by
    rw [← hA_out, pow_add_sum_eq_sum_logChoice]
    refine Finset.sum_congr rfl fun δ _ => ?_
    simp only [logChoice_factor (additiveChartExtension G) x (additiveOuterLeadNode hmodel G) hdepI]
    ring
  simp only [hterm]
  rw [sum_sum_factor, hGam, hDel]
  simp only [chargePrefactor, chargePower]
  ring

end Hilbert16.AdditiveA
