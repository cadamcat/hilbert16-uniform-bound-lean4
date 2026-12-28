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
/-! # The five analytic small arguments at the geometric point -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem sum_real_smul (s : ℝ) (c : Fin m → ℝ) (Z : Fin m → ℂ) :
    ∑ l, ((s * c l : ℝ) : ℂ) * Z l = (s : ℂ) * ∑ l, ((c l : ℝ) : ℂ) * Z l := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

private theorem flagShiftFrom_zero_eq (E : FlagChartExtension D) (ν : Space m)
    (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 ν x = Complex.exp (-∑ l : Fin m, (ν l : ℂ) * flagScales E x l) := by
  unfold flagShiftFrom
  simp only [Nat.zero_le, ↓reduceIte]

private theorem primaryLead_dep (P : PrimaryCombination D) {u : Fin m}
    (hu : F.coefficient (primaryLead P) u ≠ 0) : u ∉ Set.range F.freeNode :=
  P.polynomial_logs _ (Classical.choose_spec P.positive_leading).1.ne' u hu

private theorem geomArg_scalar (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (t : Fin (5 + 6 * m)) (idx : ℕ) (ht : t.val = idx)
    (hidx : idx < 5) (x : ComplexSpace (n + k)) :
    (additiveGeomPresentation hmodel X G).argument t x =
      flagShiftFrom (additiveChartExtension G) 0 (additiveGeomScalarExp hmodel X G idx) x *
        additiveGeomScalarFactor hmodel X G idx (complexOrdinaryPart x) := by
  have h5 : t.val < 5 := by rw [ht]; exact hidx
  unfold FlagPresentation.argument
  simp only [additiveGeomExponent, additiveGeomFactor, h5, ↓reduceDIte]
  rw [ht]

private theorem geomArg_block (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (t : Fin (5 + 6 * m)) (blk : ℕ) (u : Fin m)
    (ht : t.val = 5 + blk * m + u.val) (x : ComplexSpace (n + k)) :
    (additiveGeomPresentation hmodel X G).argument t x =
      flagShiftFrom (additiveChartExtension G) 0 (additiveGeomBlockExp hmodel X G blk u) x *
        additiveGeomBlockFactor hmodel X G blk u (complexOrdinaryPart x) := by
  have hm : 0 < m := u.pos
  have h5 : ¬ t.val < 5 := by
    rw [ht]; omega
  have hsub : t.val - 5 = m * blk + u.val := by
    rw [ht, Nat.mul_comm blk m]; omega
  have hdiv : (t.val - 5) / m = blk := by
    rw [hsub, Nat.mul_add_div hm, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
  have hmod : (t.val - 5) % m = u.val := by
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
  have hfin : (⟨(t.val - 5) % m, Nat.mod_lt _ hm⟩ : Fin m) = u := Fin.ext hmod
  unfold FlagPresentation.argument
  simp only [additiveGeomExponent, additiveGeomFactor, h5, ↓reduceDIte]
  rw [hdiv, hfin]

private theorem scalarExp_zero (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    additiveGeomScalarExp hmodel X G 0 =
      (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) := rfl

private theorem scalarFactor_zero (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (w : ComplexSpace n) :
    additiveGeomScalarFactor hmodel X G 0 w =
      Complex.exp (-(1 / (X.denominator : ℂ)) *
        ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G))) := rfl

private theorem scalarExp_two (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) :
    additiveGeomScalarExp hmodel X G 2 =
      (1 / (X.denominator : ℝ)) • F.coefficient (primaryLead (G.primary r0)) := by
  simp only [additiveGeomScalarExp, hc]

private theorem scalarFactor_two (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) (w : ComplexSpace n) :
    additiveGeomScalarFactor hmodel X G 2 w =
      Complex.exp (-(1 / (X.denominator : ℂ)) *
        ((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) : ℂ) +
          (additiveChartExtension G).background w (primaryLead (G.primary r0)))) := by
  simp only [additiveGeomScalarFactor, hc]

private theorem scalarExp_four (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) :
    additiveGeomScalarExp hmodel X G 4 =
      (1 / (X.denominator : ℝ)) •
        (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) := by
  simp only [additiveGeomScalarExp, hc]

private theorem scalarFactor_four (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) (w : ComplexSpace n) :
    additiveGeomScalarFactor hmodel X G 4 w =
      Complex.exp ((1 / (X.denominator : ℂ)) *
        (((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) -
            Real.log (additiveOuterLeadCoeff hmodel G) : ℝ) : ℂ) +
          (additiveChartExtension G).background w (primaryLead (G.primary r0)) -
          (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G))) := by
  simp only [additiveGeomScalarFactor, hc]

private theorem geomArg_HQ (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) :
    (additiveGeomPresentation hmodel X G).argument (slotHQ m) x =
      Complex.exp (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G x) := by
  rw [geomArg_scalar hmodel X G (slotHQ m) 0 rfl (by norm_num) x, scalarExp_zero hmodel X G,
    scalarFactor_zero hmodel X G, flagShiftFrom_zero_eq, ← Complex.exp_add]
  congr 1
  simp only [outerLeadLog, nodeScaleLog, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

private theorem geomArg_Hq (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) (x : ComplexSpace (n + k)) :
    (additiveGeomPresentation hmodel X G).argument (slotHq m) x =
      Complex.exp (-(1 / (X.denominator : ℂ)) * innerLeadLog G r0 x) := by
  rw [geomArg_scalar hmodel X G (slotHq m) 2 rfl (by norm_num) x,
    scalarExp_two hmodel X G r0 hc, scalarFactor_two hmodel X G r0 hc,
    flagShiftFrom_zero_eq, ← Complex.exp_add]
  congr 1
  simp only [innerLeadLog, nodeScaleLog, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

private theorem geomArg_rho (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) (x : ComplexSpace (n + k)) :
    (additiveGeomPresentation hmodel X G).argument (slotRho m) x =
      Complex.exp ((1 / (X.denominator : ℂ)) *
        (innerLeadLog G r0 x - outerLeadLog hmodel G x)) := by
  rw [geomArg_scalar hmodel X G (slotRho m) 4 rfl (by norm_num) x,
    scalarExp_four hmodel X G r0 hc, scalarFactor_four hmodel X G r0 hc,
    flagShiftFrom_zero_eq, ← Complex.exp_add]
  congr 1
  simp only [innerLeadLog, outerLeadLog, nodeScaleLog, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  push_cast
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

private theorem blockExp_one (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (u : Fin m)
    (hu : F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0) :
    additiveGeomBlockExp hmodel X G 1 u =
      (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient u := by
  simp [additiveGeomBlockExp, hu]

private theorem blockFactor_one (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (u : Fin m)
    (hu : F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0) (w : ComplexSpace n) :
    additiveGeomBlockFactor hmodel X G 1 u w =
      Complex.exp (-(1 / (X.denominator : ℂ)) *
        ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G)) +
        (additiveChartExtension G).background w u) := by
  simp [additiveGeomBlockFactor, hu]

private theorem geomArg_blk1 (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) (u : Fin m)
    (hu : F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0) :
    (additiveGeomPresentation hmodel X G).argument (slotBlock 1 u) x =
      Complex.exp (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G x +
        nodeScaleLog (additiveChartExtension G) u x) := by
  rw [geomArg_block hmodel X G (slotBlock 1 u) 1 u rfl x, blockExp_one hmodel X G u hu,
    blockFactor_one hmodel X G u hu, flagShiftFrom_zero_eq, ← Complex.exp_add]
  congr 1
  simp only [outerLeadLog, nodeScaleLog, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

private theorem blockExp_three (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) (u : Fin m)
    (hu : F.coefficient (primaryLead (G.primary r0)) u ≠ 0) :
    additiveGeomBlockExp hmodel X G 3 u =
      (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient u := by
  simp [additiveGeomBlockExp, hc, hu]

private theorem blockFactor_three (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) (u : Fin m)
    (hu : F.coefficient (primaryLead (G.primary r0)) u ≠ 0) (w : ComplexSpace n) :
    additiveGeomBlockFactor hmodel X G 3 u w =
      Complex.exp (-(1 / (X.denominator : ℂ)) *
        ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G)) +
        (additiveChartExtension G).background w u) := by
  simp [additiveGeomBlockFactor, hc, hu]

private theorem geomArg_blk3 (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) (x : ComplexSpace (n + k)) (u : Fin m)
    (hu : F.coefficient (primaryLead (G.primary r0)) u ≠ 0) :
    (additiveGeomPresentation hmodel X G).argument (slotBlock 3 u) x =
      Complex.exp (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G x +
        nodeScaleLog (additiveChartExtension G) u x) := by
  rw [geomArg_block hmodel X G (slotBlock 3 u) 3 u rfl x, blockExp_three hmodel X G r0 hc u hu,
    blockFactor_three hmodel X G r0 hc u hu, flagShiftFrom_zero_eq, ← Complex.exp_add]
  congr 1
  simp only [outerLeadLog, nodeScaleLog, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

private theorem blockExp_four (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) (u : Fin m)
    (hu : F.coefficient (primaryLead (G.primary r0)) u ≠ 0) :
    additiveGeomBlockExp hmodel X G 4 u =
      (1 / (X.denominator : ℝ)) • F.coefficient (primaryLead (G.primary r0)) -
        F.coefficient u := by
  simp [additiveGeomBlockExp, hc, hu]

private theorem blockFactor_four (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) (u : Fin m)
    (hu : F.coefficient (primaryLead (G.primary r0)) u ≠ 0) (w : ComplexSpace n) :
    additiveGeomBlockFactor hmodel X G 4 u w =
      Complex.exp (-(1 / (X.denominator : ℂ)) *
        ((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) : ℂ) +
          (additiveChartExtension G).background w (primaryLead (G.primary r0))) +
        (additiveChartExtension G).background w u) := by
  simp [additiveGeomBlockFactor, hc, hu]

private theorem geomArg_blk4 (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) (x : ComplexSpace (n + k)) (u : Fin m)
    (hu : F.coefficient (primaryLead (G.primary r0)) u ≠ 0) :
    (additiveGeomPresentation hmodel X G).argument (slotBlock 4 u) x =
      Complex.exp (-(1 / (X.denominator : ℂ)) * innerLeadLog G r0 x +
        nodeScaleLog (additiveChartExtension G) u x) := by
  rw [geomArg_block hmodel X G (slotBlock 4 u) 4 u rfl x, blockExp_four hmodel X G r0 hc u hu,
    blockFactor_four hmodel X G r0 hc u hu, flagShiftFrom_zero_eq, ← Complex.exp_add]
  congr 1
  simp only [innerLeadLog, nodeScaleLog, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

private theorem blockExp_five (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) (u : Fin m)
    (hu : F.coefficient (additiveOuterLeadNode hmodel G) u -
      F.coefficient (primaryLead (G.primary r0)) u ≠ 0) :
    additiveGeomBlockExp hmodel X G 5 u =
      (1 / (X.denominator : ℝ)) •
        (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) -
        F.coefficient u := by
  simp [additiveGeomBlockExp, hc, hu]

private theorem blockFactor_five (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) (u : Fin m)
    (hu : F.coefficient (additiveOuterLeadNode hmodel G) u -
      F.coefficient (primaryLead (G.primary r0)) u ≠ 0) (w : ComplexSpace n) :
    additiveGeomBlockFactor hmodel X G 5 u w =
      Complex.exp ((1 / (X.denominator : ℂ)) *
        (((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) -
            Real.log (additiveOuterLeadCoeff hmodel G) : ℝ) : ℂ) +
          (additiveChartExtension G).background w (primaryLead (G.primary r0)) -
          (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G)) +
        (additiveChartExtension G).background w u) := by
  simp [additiveGeomBlockFactor, hc, hu]

private theorem geomArg_blk5 (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) (x : ComplexSpace (n + k)) (u : Fin m)
    (hu : F.coefficient (additiveOuterLeadNode hmodel G) u -
      F.coefficient (primaryLead (G.primary r0)) u ≠ 0) :
    (additiveGeomPresentation hmodel X G).argument (slotBlock 5 u) x =
      Complex.exp ((1 / (X.denominator : ℂ)) *
        (innerLeadLog G r0 x - outerLeadLog hmodel G x) +
        nodeScaleLog (additiveChartExtension G) u x) := by
  rw [geomArg_block hmodel X G (slotBlock 5 u) 5 u rfl x, blockExp_five hmodel X G r0 hc u hu,
    blockFactor_five hmodel X G r0 hc u hu, flagShiftFrom_zero_eq, ← Complex.exp_add]
  congr 1
  simp only [innerLeadLog, outerLeadLog, nodeScaleLog, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-! ### Block sums at the geometric point -/

private theorem sum_blk1 (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) :
    (∑ u : Fin m, if F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0 then
        ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) *
          (additiveGeomPresentation hmodel X G).argument (slotBlock 1 u) x else 0) =
      Complex.exp (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G x) *
        ∑ u : Fin m, ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) *
          flagScales (additiveChartExtension G) x u := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : F.coefficient (additiveOuterLeadNode hmodel G) u = 0
  · simp [hu]
  · rw [if_pos hu, geomArg_blk1 hmodel X G x u hu,
      flagScales_eq_exp_nodeScaleLog (additiveChartExtension G) x
        (primaryLead_dep (G.primary (additiveOuterPrimaryIndex hmodel G)) hu), Complex.exp_add]
    ring

private theorem sum_blk3 (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) (x : ComplexSpace (n + k)) :
    (∑ u : Fin m, if F.coefficient (primaryLead (G.primary r0)) u ≠ 0 then
        ((F.coefficient (primaryLead (G.primary r0)) u : ℝ) : ℂ) *
          (additiveGeomPresentation hmodel X G).argument (slotBlock 3 u) x else 0) =
      Complex.exp (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G x) *
        ∑ u : Fin m, ((F.coefficient (primaryLead (G.primary r0)) u : ℝ) : ℂ) *
          flagScales (additiveChartExtension G) x u := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : F.coefficient (primaryLead (G.primary r0)) u = 0
  · simp [hu]
  · rw [if_pos hu, geomArg_blk3 hmodel X G r0 hc x u hu,
      flagScales_eq_exp_nodeScaleLog (additiveChartExtension G) x (primaryLead_dep _ hu),
      Complex.exp_add]
    ring

private theorem sum_blk4 (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) (x : ComplexSpace (n + k)) :
    (∑ u : Fin m, if F.coefficient (primaryLead (G.primary r0)) u ≠ 0 then
        ((F.coefficient (primaryLead (G.primary r0)) u : ℝ) : ℂ) *
          (additiveGeomPresentation hmodel X G).argument (slotBlock 4 u) x else 0) =
      Complex.exp (-(1 / (X.denominator : ℂ)) * innerLeadLog G r0 x) *
        ∑ u : Fin m, ((F.coefficient (primaryLead (G.primary r0)) u : ℝ) : ℂ) *
          flagScales (additiveChartExtension G) x u := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : F.coefficient (primaryLead (G.primary r0)) u = 0
  · simp [hu]
  · rw [if_pos hu, geomArg_blk4 hmodel X G r0 hc x u hu,
      flagScales_eq_exp_nodeScaleLog (additiveChartExtension G) x (primaryLead_dep _ hu),
      Complex.exp_add]
    ring

private theorem sum_blk5 (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) (x : ComplexSpace (n + k)) :
    (∑ u : Fin m, if F.coefficient (additiveOuterLeadNode hmodel G) u -
          F.coefficient (primaryLead (G.primary r0)) u ≠ 0 then
        ((F.coefficient (additiveOuterLeadNode hmodel G) u -
            F.coefficient (primaryLead (G.primary r0)) u : ℝ) : ℂ) *
          (additiveGeomPresentation hmodel X G).argument (slotBlock 5 u) x else 0) =
      Complex.exp ((1 / (X.denominator : ℂ)) *
          (innerLeadLog G r0 x - outerLeadLog hmodel G x)) *
        (∑ u : Fin m, ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) *
          flagScales (additiveChartExtension G) x u) -
      Complex.exp ((1 / (X.denominator : ℂ)) *
          (innerLeadLog G r0 x - outerLeadLog hmodel G x)) *
        (∑ u : Fin m, ((F.coefficient (primaryLead (G.primary r0)) u : ℝ) : ℂ) *
          flagScales (additiveChartExtension G) x u) := by
  have key : ∀ u : Fin m,
      (if F.coefficient (additiveOuterLeadNode hmodel G) u -
            F.coefficient (primaryLead (G.primary r0)) u ≠ 0 then
          ((F.coefficient (additiveOuterLeadNode hmodel G) u -
              F.coefficient (primaryLead (G.primary r0)) u : ℝ) : ℂ) *
            (additiveGeomPresentation hmodel X G).argument (slotBlock 5 u) x else 0) =
        Complex.exp ((1 / (X.denominator : ℂ)) *
            (innerLeadLog G r0 x - outerLeadLog hmodel G x)) *
          (((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) *
            flagScales (additiveChartExtension G) x u) -
        Complex.exp ((1 / (X.denominator : ℂ)) *
            (innerLeadLog G r0 x - outerLeadLog hmodel G x)) *
          (((F.coefficient (primaryLead (G.primary r0)) u : ℝ) : ℂ) *
            flagScales (additiveChartExtension G) x u) := by
    intro u
    by_cases hu : F.coefficient (additiveOuterLeadNode hmodel G) u -
        F.coefficient (primaryLead (G.primary r0)) u = 0
    · have hil : F.coefficient (additiveOuterLeadNode hmodel G) u =
          F.coefficient (primaryLead (G.primary r0)) u := sub_eq_zero.mp hu
      rw [if_neg (fun h => h hu), hil]
      ring
    · have hdep : u ∉ Set.range F.freeNode := by
        by_cases h1 : F.coefficient (additiveOuterLeadNode hmodel G) u = 0
        · have h2 : F.coefficient (primaryLead (G.primary r0)) u ≠ 0 :=
            fun h2 => hu (by simp [h1, h2])
          exact primaryLead_dep (G.primary r0) h2
        · exact primaryLead_dep (G.primary (additiveOuterPrimaryIndex hmodel G)) h1
      rw [if_pos hu, geomArg_blk5 hmodel X G r0 hc x u hu,
        flagScales_eq_exp_nodeScaleLog (additiveChartExtension G) x hdep, Complex.exp_add]
      push_cast
      ring
  simp only [key]
  rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]

/-! ### Unit powers and the charge powers -/

private theorem charge_unit_neg (N : ℕ) (Lo θ Q : ℂ) (hQ : Q ≠ 0)
    (hlog : Complex.log Q = Lo + Complex.log (1 + θ)) :
    Complex.exp (-(1 / (N : ℂ)) * Lo) * unitPower (-1 / (N : ℝ)) θ =
      chargePower N (-1) Q := by
  unfold unitPower chargePower
  rw [Complex.cpow_def_of_ne_zero hQ, ← Complex.exp_add]
  congr 1
  rw [hlog]
  push_cast
  ring

private theorem charge_unit_pos (N : ℕ) (Lo Li θQ θq Q q : ℂ) (hQ : Q ≠ 0) (hq : q ≠ 0)
    (hlQ : Complex.log Q = Lo + Complex.log (1 + θQ))
    (hlq : Complex.log q = Li + Complex.log (1 + θq)) :
    Complex.exp ((1 / (N : ℂ)) * (Li - Lo)) * unitPower (1 / (N : ℝ)) θq *
        unitPower (-1 / (N : ℝ)) θQ =
      chargePower N 1 q * chargePower N (-1) Q := by
  unfold unitPower chargePower
  rw [Complex.cpow_def_of_ne_zero hq, Complex.cpow_def_of_ne_zero hQ]
  simp only [← Complex.exp_add]
  congr 1
  rw [hlq, hlQ]
  push_cast
  ring

/-! ### The statement -/

/-- At the geometric point of an input, the five analytic small arguments of the presentation are
the charge arguments `(q/Q)^{1/d}`, `(q/Q)^{1/d} log (Q/q)`, `Q^{-1/d} log Q`, `Q^{-1/d} log q`,
`q^{-1/d} log q` of the actual clocks, provided the principal logarithms of the clocks are the
lifted leading logarithms plus the principal logarithms of the units `1 + Θ`.

Proof sketch: `funext` over `Fin 5` and `fin_cases`; `cases hc : G.clockExpression 0` in
`additiveSmallArgs` (`PrefixShifts.lean:1520`). Rewrite every slot by
`additiveGeom_argument_formulas` (`GeomArguments.lean`). The rows `F.coefficient i`, `F.coefficient l`
reach only dependent nodes (`polynomial_logs` of the outer primary at `i`, of the inner primary at
`l`), so each block sum `∑ u, if c_u ≠ 0 then c_u * exp (-(1/d) L + nodeScaleLog u) else 0` equals
`exp (-(1/d) L) * ∑ u, c_u * flagScales E x u` (`flagScales_eq_exp_nodeScaleLog`,
`ScaleNodeLog.lean`; the zero-coefficient terms vanish on both sides), and
`log A + B + ∑ u, c_u Z_u = outerLeadLog` resp. `innerLeadLog` (`nodeScaleLog`). Then by `hQlog`,
`hq`: `exp (-(1/d) L) * unitPower (-1/d) Θ_Q = exp (-(1/d) * log Q) = Q ^ (-1/d)`
(`unitPower`, `Complex.cpow_def_of_ne_zero`, `chargePower`), the analogous identities for `q`, and
`ζ₁ = ζ₀ (log Q − log q)`. For an ordinary inner clock `chartClock0Val G x =
chartClock0Ord G (complexOrdinaryPart x)` (`chartClock0Val_ordinary`) and the `q` factors are the
principal powers already. Source: `06-additive.tex:1211–1252`. -/
theorem additiveSmallArgs_geomPoint (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k))
    (hQne : chartClock1Val G x ≠ 0)
    (hQlog : Complex.log (chartClock1Val G x) = outerLeadLog hmodel G x +
      Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)))
    (hq : ∀ r0, G.clockExpression 0 = .primary r0 → chartClock0Val G x ≠ 0 ∧
      Complex.log (chartClock0Val G x) = innerLeadLog G r0 x +
        Complex.log (1 + additiveThetaInner G (additiveGeomPoint hmodel X G x))) :
    additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G x) =
      chargeArguments X.denominator (chartClock0Val G x) (chartClock1Val G x) := by
  have hy1 : ∀ t : Fin (5 + 6 * m), (additiveGeomPoint hmodel X G x).1 t =
      (additiveGeomPresentation hmodel X G).argument t x := fun t => rfl
  have hy2 : (additiveGeomPoint hmodel X G x).2 = complexOrdinaryPart x := rfl
  unfold additiveSmallArgs
  cases hc : G.clockExpression 0 with
  | ordinary v =>
    rw [chartClock0Val_ordinary G hc x]
    unfold chargeArguments
    simp only [hy1, hy2]
    rw [geomArg_HQ hmodel X G x, sum_blk1 hmodel X G x]
    set Lo := outerLeadLog hmodel G x with hLo
    set h := Complex.exp (-(1 / (X.denominator : ℂ)) * Lo) with hh
    set θQ := additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x) with hθQ
    set uQm := unitPower (-1 / (X.denominator : ℝ)) θQ with huQm
    set lθ := Complex.log (1 + θQ) with hlθ
    set Q := chartClock1Val G x with hQdef
    set Q' := chargePower X.denominator (-1) Q with hQ'
    set lQ := Complex.log Q with hlQ
    set qv := chartClock0Ord G (complexOrdinaryPart x) with hqv
    set c1 := chargePower X.denominator 1 qv with hc1
    set lq := Complex.log qv with hlq
    set A0c := (Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) with hA0c
    set Bi := (additiveChartExtension G).background (complexOrdinaryPart x)
      (additiveOuterLeadNode hmodel G) with hBi
    set Si := ∑ u : Fin m, ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) *
      flagScales (additiveChartExtension G) x u with hSi
    have hA : h * uQm = Q' := charge_unit_neg X.denominator Lo θQ Q hQne hQlog
    have hOL : Lo = A0c + (Si + Bi) := rfl
    have hQl : lQ = Lo + lθ := hQlog
    ext idx
    fin_cases idx
    · show c1 * h * uQm = c1 * Q'
      linear_combination c1 * hA
    · show c1 * uQm * (h * (A0c + Bi + lθ) + h * Si - h * lq) = c1 * Q' * (lQ - lq)
      linear_combination (c1 * (lQ - lq)) * hA - (c1 * uQm * h) * hOL - (c1 * uQm * h) * hQl
    · show uQm * (h * (A0c + Bi + lθ) + h * Si) = Q' * lQ
      linear_combination lQ * hA - (uQm * h) * hOL - (uQm * h) * hQl
    · show h * uQm * lq = Q' * lq
      linear_combination lq * hA
    · rfl
  | primary r0 =>
    obtain ⟨hq0, hlq0⟩ := hq r0 hc
    unfold chargeArguments
    simp only [hy1, hy2]
    rw [geomArg_HQ hmodel X G x, geomArg_rho hmodel X G r0 hc x, geomArg_Hq hmodel X G r0 hc x,
      sum_blk1 hmodel X G x, sum_blk3 hmodel X G r0 hc x, sum_blk4 hmodel X G r0 hc x,
      sum_blk5 hmodel X G r0 hc x]
    push_cast
    set Lo := outerLeadLog hmodel G x with hLo
    set Li := innerLeadLog G r0 x with hLi
    set h := Complex.exp (-(1 / (X.denominator : ℂ)) * Lo) with hh
    set hq_ := Complex.exp (-(1 / (X.denominator : ℂ)) * Li) with hhq
    set ρ := Complex.exp ((1 / (X.denominator : ℂ)) * (Li - Lo)) with hρ
    set θQ := additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x) with hθQ
    set θq := additiveThetaInner G (additiveGeomPoint hmodel X G x) with hθq
    set uQm := unitPower (-1 / (X.denominator : ℝ)) θQ with huQm
    set uqp := unitPower (1 / (X.denominator : ℝ)) θq with huqp
    set uqm := unitPower (-1 / (X.denominator : ℝ)) θq with huqm
    set lθQ := Complex.log (1 + θQ) with hlθQ
    set lθq := Complex.log (1 + θq) with hlθq
    set Q := chartClock1Val G x with hQdef
    set q := chartClock0Val G x with hqdef
    set Q' := chargePower X.denominator (-1) Q with hQ'
    set c1 := chargePower X.denominator 1 q with hc1
    set Cq := chargePower X.denominator (-1) q with hCq
    set lQ := Complex.log Q with hlQ
    set lq := Complex.log q with hlq
    set A0c := (Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) with hA0c
    set A1c := (Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) : ℂ) with hA1c
    set Bi := (additiveChartExtension G).background (complexOrdinaryPart x)
      (additiveOuterLeadNode hmodel G) with hBi
    set Bl := (additiveChartExtension G).background (complexOrdinaryPart x)
      (primaryLead (G.primary r0)) with hBl
    set Si := ∑ u : Fin m, ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) *
      flagScales (additiveChartExtension G) x u with hSi
    set Sl := ∑ u : Fin m, ((F.coefficient (primaryLead (G.primary r0)) u : ℝ) : ℂ) *
      flagScales (additiveChartExtension G) x u with hSl
    have hA : h * uQm = Q' := charge_unit_neg X.denominator Lo θQ Q hQne hQlog
    have hAq : hq_ * uqm = Cq := charge_unit_neg X.denominator Li θq q hq0 hlq0
    have hid : ρ * uqp * uQm = c1 * Q' :=
      charge_unit_pos X.denominator Lo Li θQ θq Q q hQne hq0 hQlog hlq0
    have hOL : Lo = A0c + (Si + Bi) := rfl
    have hOLi : Li = A1c + (Sl + Bl) := rfl
    have hQl : lQ = Lo + lθQ := hQlog
    have hql : lq = Li + lθq := hlq0
    ext idx
    fin_cases idx
    · show ρ * uqp * uQm = c1 * Q'
      exact hid
    · show uqp * uQm * (ρ * (A0c - A1c + Bi - Bl + lθQ - lθq) + (ρ * Si - ρ * Sl)) =
        c1 * Q' * (lQ - lq)
      linear_combination (lQ - lq) * hid - (ρ * uqp * uQm) * hOL + (ρ * uqp * uQm) * hOLi -
        (ρ * uqp * uQm) * hQl + (ρ * uqp * uQm) * hql
    · show uQm * (h * (A0c + Bi + lθQ) + h * Si) = Q' * lQ
      linear_combination lQ * hA - (uQm * h) * hOL - (uQm * h) * hQl
    · show uQm * (h * (A1c + Bl + lθq) + h * Sl) = Q' * lq
      linear_combination lq * hA - (uQm * h) * hOLi - (uQm * h) * hql
    · show uqm * (hq_ * (A1c + Bl + lθq) + hq_ * Sl) = Cq * lq
      linear_combination lq * hAq - (uqm * hq_) * hOLi - (uqm * hq_) * hql

end Hilbert16.AdditiveA
