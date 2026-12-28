import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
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
/-! # The geometric small arguments at an input -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private lemma exp_neg_log_eq_inv {c : ℝ} (hc : 0 < c) :
    Complex.exp (-(Real.log c : ℂ)) = (c : ℂ)⁻¹ := by
  rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hc]

private lemma flagShiftFrom_zero_eq (E : FlagChartExtension D) (ν : Space m)
    (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 ν x = Complex.exp (-∑ l : Fin m, (ν l : ℂ) * flagScales E x l) := by
  simp [flagShiftFrom]

private lemma sum_smul_scale (c : ℝ) (ν : Space m) (s : Fin m → ℂ) :
    ∑ l, ((c • ν) l : ℂ) * s l = (c : ℂ) * ∑ l, (ν l : ℂ) * s l := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

private lemma sum_sub_scale (ν μ : Space m) (s : Fin m → ℂ) :
    ∑ l, ((ν - μ) l : ℂ) * s l = ∑ l, (ν l : ℂ) * s l - ∑ l, (μ l : ℂ) * s l := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.sub_apply]
  push_cast
  ring

private lemma argument_eq_flag (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (t : Fin (5 + 6 * m)) (x : ComplexSpace (n + k)) :
    (additiveGeomPresentation hmodel X G).argument t x =
      flagShiftFrom (additiveChartExtension G) 0 (additiveGeomExponent hmodel X G t) x *
        additiveGeomFactor hmodel X G t (complexOrdinaryPart x) := rfl

private lemma slotBlock_decode (blk : Fin 6) (u : Fin m) :
    ((slotBlock blk u).val - 5) / m = blk.val ∧ ((slotBlock blk u).val - 5) % m = u.val := by
  have hm : 0 < m := u.pos
  have h5 : (slotBlock blk u).val - 5 = u.val + m * blk.val := by
    show 5 + blk.val * m + u.val - 5 = u.val + m * blk.val
    rw [mul_comm]
    omega
  rw [h5]
  exact ⟨by rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt u.isLt, zero_add],
    by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]⟩

private lemma slotBlock_not_lt (blk : Fin 6) (u : Fin m) : ¬ (slotBlock blk u).val < 5 := by
  show ¬ (5 + blk.val * m + u.val < 5)
  omega

private lemma additiveGeomExponent_slotBlock (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (blk : Fin 6)
    (u : Fin m) :
    additiveGeomExponent hmodel X G (slotBlock blk u) =
      additiveGeomBlockExp hmodel X G blk.val u := by
  obtain ⟨h1, h2⟩ := slotBlock_decode blk u
  unfold additiveGeomExponent
  rw [dif_neg (slotBlock_not_lt blk u)]
  dsimp only
  rw [h1]
  congr 1
  exact Fin.ext h2

private lemma additiveGeomFactor_slotBlock (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (blk : Fin 6)
    (u : Fin m) :
    additiveGeomFactor hmodel X G (slotBlock blk u) =
      additiveGeomBlockFactor hmodel X G blk.val u := by
  obtain ⟨h1, h2⟩ := slotBlock_decode blk u
  unfold additiveGeomFactor
  rw [dif_neg (slotBlock_not_lt blk u)]
  dsimp only
  rw [h1]
  congr 1
  exact Fin.ext h2

private lemma additiveGeomExponent_slotScalar (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (t : Fin (5 + 6 * m))
    (ht : t.val < 5) :
    additiveGeomExponent hmodel X G t = additiveGeomScalarExp hmodel X G t.val := by
  unfold additiveGeomExponent
  rw [dif_pos ht]

private lemma additiveGeomFactor_slotScalar (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (t : Fin (5 + 6 * m))
    (ht : t.val < 5) :
    additiveGeomFactor hmodel X G t = additiveGeomScalarFactor hmodel X G t.val := by
  unfold additiveGeomFactor
  rw [dif_pos ht]

/-- The small arguments of the geometric presentation at an input `x` are exponentials of the
node logarithms: `h_Q = (A₀ Z_i)^{-1/d}`, `1/(A₀ Z_i)`, the ratios `Z_u / Z_i`, and `h_Q Z_u`; for
a primary inner clock also `h_q = (A₁ Z_l)^{-1/d}`, `1/(A₁ Z_l)`, `ρ = (A₁ Z_l / A₀ Z_i)^{1/d}`,
`Z_u / Z_l`, `h_Q Z_u`, `h_q Z_u`, `ρ Z_u`, each written with the lifted logarithms
`outerLeadLog`, `innerLeadLog`, `nodeScaleLog`.

Proof sketch: `P.argument t x = flagShiftFrom E 0 (P.exponent t) x * P.factor t (complexOrdinaryPart x)`
(`OneRateLayers/FlagPresentation.lean`), exponents and factors `additiveGeomExponent`,
`additiveGeomFactor` (`PrefixShifts.lean:1063–1130,1281–1380`). For `slotHQ m = ⟨0, _⟩` etc. the
`t.val < 5` branch applies (`dif_pos`); for `slotBlock blk u = ⟨5 + blk * m + u, _⟩`,
`(5 + blk * m + u - 5) / m = blk` and `… % m = u` (`Nat.add_mul_div_right`, `Nat.mod_eq_of_lt`),
then the `if` conditions of `additiveGeomBlockExp`/`additiveGeomBlockFactor` hold by hypothesis
(`if_pos`). In each case unfold `flagShiftFrom` (all conditions `0 ≤ l.val` true),
`outerLeadLog`, `innerLeadLog`, `nodeScaleLog` (`PrefixShifts.lean:2247–2262`), combine with
`← Complex.exp_add` / `Complex.exp_sub`, `Complex.exp_neg`, `Complex.exp_log` for `1 / A₀`
(`Complex.ofReal_log`, `A₀ > 0`: `additiveOuterLeadCoeff_pos`; `A₁ > 0` from `positive_leading`),
and close the exponent equality with `push_cast`, `Finset.sum_sub_distrib`, `Finset.mul_sum`,
`ring`. Source: `06-additive.tex:1211–1252`. -/
theorem additiveGeom_argument_formulas (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) :
    let P := additiveGeomPresentation hmodel X G
    let E := additiveChartExtension G
    let i := additiveOuterLeadNode hmodel G
    let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
    let dc : ℂ := (X.denominator : ℂ)
    P.argument (slotHQ m) x = Complex.exp (-(1 / dc) * outerLeadLog hmodel G x) ∧
    P.argument (slotZiInv m) x = Complex.exp (-outerLeadLog hmodel G x) ∧
    (∀ u, i < u → P1.coefficient u ≠ 0 →
      P.argument (slotBlock 0 u) x = Complex.exp (nodeScaleLog E u x - nodeScaleLog E i x)) ∧
    (∀ u, F.coefficient i u ≠ 0 →
      P.argument (slotBlock 1 u) x =
        Complex.exp (-(1 / dc) * outerLeadLog hmodel G x + nodeScaleLog E u x)) ∧
    ∀ r0, G.clockExpression 0 = .primary r0 →
      let l := primaryLead (G.primary r0)
      P.argument (slotHq m) x = Complex.exp (-(1 / dc) * innerLeadLog G r0 x) ∧
      P.argument (slotZlInv m) x = Complex.exp (-innerLeadLog G r0 x) ∧
      P.argument (slotRho m) x =
        Complex.exp ((1 / dc) * (innerLeadLog G r0 x - outerLeadLog hmodel G x)) ∧
      (∀ u, l < u → (G.primary r0).coefficient u ≠ 0 →
        P.argument (slotBlock 2 u) x = Complex.exp (nodeScaleLog E u x - nodeScaleLog E l x)) ∧
      (∀ u, F.coefficient l u ≠ 0 →
        P.argument (slotBlock 3 u) x =
          Complex.exp (-(1 / dc) * outerLeadLog hmodel G x + nodeScaleLog E u x)) ∧
      (∀ u, F.coefficient l u ≠ 0 →
        P.argument (slotBlock 4 u) x =
          Complex.exp (-(1 / dc) * innerLeadLog G r0 x + nodeScaleLog E u x)) ∧
      (∀ u, F.coefficient i u - F.coefficient l u ≠ 0 →
        P.argument (slotBlock 5 u) x =
          Complex.exp ((1 / dc) * (innerLeadLog G r0 x - outerLeadLog hmodel G x) +
            nodeScaleLog E u x)) := by
  dsimp only
  have hA0 : 0 < additiveOuterLeadCoeff hmodel G := additiveOuterLeadCoeff_pos hmodel G
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- slot HQ: scalar index 0
    have e : additiveGeomExponent hmodel X G (slotHQ m) =
        (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) := by
      rw [additiveGeomExponent_slotScalar hmodel X G (slotHQ m) (by simp [slotHQ])]
      rfl
    have f : ∀ w, additiveGeomFactor hmodel X G (slotHQ m) w = Complex.exp
        (-(1 / (X.denominator : ℂ)) * ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G))) := by
      intro w
      rw [additiveGeomFactor_slotScalar hmodel X G (slotHQ m) (by simp [slotHQ])]
      rfl
    rw [argument_eq_flag, e, f, flagShiftFrom_zero_eq, sum_smul_scale, ← Complex.exp_add]
    congr 1
    unfold outerLeadLog nodeScaleLog
    push_cast
    ring
  · -- slot ZiInv: scalar index 1
    have e : additiveGeomExponent hmodel X G (slotZiInv m) =
        F.coefficient (additiveOuterLeadNode hmodel G) := by
      rw [additiveGeomExponent_slotScalar hmodel X G (slotZiInv m) (by simp [slotZiInv])]
      rfl
    have f : ∀ w, additiveGeomFactor hmodel X G (slotZiInv m) w =
        Complex.exp (-(additiveChartExtension G).background w (additiveOuterLeadNode hmodel G)) /
          ((additiveOuterLeadCoeff hmodel G : ℝ) : ℂ) := by
      intro w
      rw [additiveGeomFactor_slotScalar hmodel X G (slotZiInv m) (by simp [slotZiInv])]
      rfl
    rw [argument_eq_flag, e, f, flagShiftFrom_zero_eq]
    unfold outerLeadLog nodeScaleLog
    rw [div_eq_mul_inv, ← exp_neg_log_eq_inv hA0]
    simp only [← Complex.exp_add]
    congr 1
    ring
  · -- slot Block 0: exponent `F_i - F_u`, factor `exp (E_u - E_i)`
    intro u hiu hP1u
    have e : additiveGeomExponent hmodel X G (slotBlock 0 u) =
        F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient u := by
      rw [additiveGeomExponent_slotBlock]
      show additiveGeomBlockExp hmodel X G 0 u = _
      unfold additiveGeomBlockExp
      simp only [↓reduceIte, if_pos (rfl : (0:ℕ) = 0), if_pos (And.intro hiu hP1u)]
    have f : ∀ w, additiveGeomFactor hmodel X G (slotBlock 0 u) w =
        Complex.exp ((additiveChartExtension G).background w u -
          (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G)) := by
      intro w
      rw [additiveGeomFactor_slotBlock]
      show additiveGeomBlockFactor hmodel X G 0 u w = _
      unfold additiveGeomBlockFactor
      simp only [↓reduceIte, if_pos (rfl : (0:ℕ) = 0), if_pos (And.intro hiu hP1u)]
    rw [argument_eq_flag, e, f, flagShiftFrom_zero_eq, sum_sub_scale, ← Complex.exp_add]
    congr 1
    unfold nodeScaleLog
    ring
  · -- slot Block 1: exponent `(1/d) F_i - F_u`
    intro u hu
    have e : additiveGeomExponent hmodel X G (slotBlock 1 u) =
        (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient u := by
      rw [additiveGeomExponent_slotBlock]
      show additiveGeomBlockExp hmodel X G 1 u = _
      unfold additiveGeomBlockExp
      simp only [↓reduceIte, if_neg (by norm_num : ¬ (1:ℕ) = 0), if_pos (rfl : (1:ℕ) = 1), if_pos hu]
    have f : ∀ w, additiveGeomFactor hmodel X G (slotBlock 1 u) w =
        Complex.exp (-(1 / (X.denominator : ℂ)) *
          ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
            (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G)) +
          (additiveChartExtension G).background w u) := by
      intro w
      rw [additiveGeomFactor_slotBlock]
      show additiveGeomBlockFactor hmodel X G 1 u w = _
      unfold additiveGeomBlockFactor
      simp only [↓reduceIte, if_neg (by norm_num : ¬ (1:ℕ) = 0), if_pos (rfl : (1:ℕ) = 1), if_pos hu]
    rw [argument_eq_flag, e, f, flagShiftFrom_zero_eq, sum_sub_scale, sum_smul_scale,
      ← Complex.exp_add]
    congr 1
    unfold outerLeadLog nodeScaleLog
    push_cast
    ring
  · -- the primary inner clock
    intro r0 hr
    have hP0 : 0 < (G.primary r0).coefficient (primaryLead (G.primary r0)) :=
      (Classical.choose_spec (G.primary r0).positive_leading).1
    have sE2 : additiveGeomScalarExp hmodel X G 2 =
        (1 / (X.denominator : ℝ)) • F.coefficient (primaryLead (G.primary r0)) := by
      unfold additiveGeomScalarExp
      simp only [hr]
    have sF2 : ∀ w, additiveGeomScalarFactor hmodel X G 2 w = Complex.exp
        (-(1 / (X.denominator : ℂ)) * ((Real.log ((G.primary r0).coefficient
          (primaryLead (G.primary r0))) : ℂ) +
          (additiveChartExtension G).background w (primaryLead (G.primary r0)))) := by
      intro w
      unfold additiveGeomScalarFactor
      simp only [hr]
    have sE3 : additiveGeomScalarExp hmodel X G 3 =
        F.coefficient (primaryLead (G.primary r0)) := by
      unfold additiveGeomScalarExp
      simp only [hr]
    have sF3 : ∀ w, additiveGeomScalarFactor hmodel X G 3 w =
        Complex.exp (-(additiveChartExtension G).background w
          (primaryLead (G.primary r0))) /
          ((G.primary r0).coefficient (primaryLead (G.primary r0)) : ℂ) := by
      intro w
      unfold additiveGeomScalarFactor
      simp only [hr]
    have sE4 : additiveGeomScalarExp hmodel X G 4 =
        (1 / (X.denominator : ℝ)) •
          (F.coefficient (additiveOuterLeadNode hmodel G) -
            F.coefficient (primaryLead (G.primary r0))) := by
      unfold additiveGeomScalarExp
      simp only [hr]
    have sF4 : ∀ w, additiveGeomScalarFactor hmodel X G 4 w = Complex.exp
        ((1 / (X.denominator : ℂ)) * ((((Real.log ((G.primary r0).coefficient
          (primaryLead (G.primary r0))) - Real.log (additiveOuterLeadCoeff hmodel G) : ℝ)) : ℂ) +
          (additiveChartExtension G).background w (primaryLead (G.primary r0)) -
          (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G))) := by
      intro w
      unfold additiveGeomScalarFactor
      simp only [hr]
    have eHq : additiveGeomExponent hmodel X G (slotHq m) =
        (1 / (X.denominator : ℝ)) • F.coefficient (primaryLead (G.primary r0)) := by
      rw [additiveGeomExponent_slotScalar hmodel X G (slotHq m) (by simp [slotHq])]
      exact sE2
    have fHq : ∀ w, additiveGeomFactor hmodel X G (slotHq m) w = Complex.exp
        (-(1 / (X.denominator : ℂ)) * ((Real.log ((G.primary r0).coefficient
          (primaryLead (G.primary r0))) : ℂ) +
          (additiveChartExtension G).background w (primaryLead (G.primary r0)))) := by
      intro w
      rw [additiveGeomFactor_slotScalar hmodel X G (slotHq m) (by simp [slotHq])]
      exact sF2 w
    have eZl : additiveGeomExponent hmodel X G (slotZlInv m) =
        F.coefficient (primaryLead (G.primary r0)) := by
      rw [additiveGeomExponent_slotScalar hmodel X G (slotZlInv m) (by simp [slotZlInv])]
      exact sE3
    have fZl : ∀ w, additiveGeomFactor hmodel X G (slotZlInv m) w =
        Complex.exp (-(additiveChartExtension G).background w
          (primaryLead (G.primary r0))) /
          ((G.primary r0).coefficient (primaryLead (G.primary r0)) : ℂ) := by
      intro w
      rw [additiveGeomFactor_slotScalar hmodel X G (slotZlInv m) (by simp [slotZlInv])]
      exact sF3 w
    have eRho : additiveGeomExponent hmodel X G (slotRho m) =
        (1 / (X.denominator : ℝ)) •
          (F.coefficient (additiveOuterLeadNode hmodel G) -
            F.coefficient (primaryLead (G.primary r0))) := by
      rw [additiveGeomExponent_slotScalar hmodel X G (slotRho m) (by simp [slotRho])]
      exact sE4
    have fRho : ∀ w, additiveGeomFactor hmodel X G (slotRho m) w = Complex.exp
        ((1 / (X.denominator : ℂ)) * ((((Real.log ((G.primary r0).coefficient
          (primaryLead (G.primary r0))) - Real.log (additiveOuterLeadCoeff hmodel G) : ℝ)) : ℂ) +
          (additiveChartExtension G).background w (primaryLead (G.primary r0)) -
          (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G))) := by
      intro w
      rw [additiveGeomFactor_slotScalar hmodel X G (slotRho m) (by simp [slotRho])]
      exact sF4 w
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [argument_eq_flag, eHq, fHq, flagShiftFrom_zero_eq, sum_smul_scale, ← Complex.exp_add]
      congr 1
      simp only [innerLeadLog, nodeScaleLog]
      push_cast
      ring
    · rw [argument_eq_flag, eZl, fZl, flagShiftFrom_zero_eq]
      simp only [innerLeadLog, nodeScaleLog]
      rw [div_eq_mul_inv, ← exp_neg_log_eq_inv hP0]
      simp only [← Complex.exp_add]
      congr 1
      ring
    · rw [argument_eq_flag, eRho, fRho, flagShiftFrom_zero_eq, sum_smul_scale, sum_sub_scale,
        ← Complex.exp_add]
      congr 1
      simp only [innerLeadLog, outerLeadLog, nodeScaleLog]
      push_cast
      ring
    · -- slot Block 2: exponent `F_l - F_u`
      intro u hlu hPu
      have e : additiveGeomExponent hmodel X G (slotBlock 2 u) =
          F.coefficient (primaryLead (G.primary r0)) - F.coefficient u := by
        rw [additiveGeomExponent_slotBlock]
        show additiveGeomBlockExp hmodel X G 2 u = _
        unfold additiveGeomBlockExp
        simp only [↓reduceIte, if_neg (by norm_num : ¬ (2:ℕ) = 0), if_neg (by norm_num : ¬ (2:ℕ) = 1),
          if_pos (rfl : (2:ℕ) = 2), hr, if_pos (And.intro hlu hPu)]
      have f : ∀ w, additiveGeomFactor hmodel X G (slotBlock 2 u) w =
          Complex.exp ((additiveChartExtension G).background w u -
            (additiveChartExtension G).background w (primaryLead (G.primary r0))) := by
        intro w
        rw [additiveGeomFactor_slotBlock]
        show additiveGeomBlockFactor hmodel X G 2 u w = _
        unfold additiveGeomBlockFactor
        simp only [↓reduceIte, if_neg (by norm_num : ¬ (2:ℕ) = 0), if_neg (by norm_num : ¬ (2:ℕ) = 1),
          if_pos (rfl : (2:ℕ) = 2), hr, if_pos (And.intro hlu hPu)]
      rw [argument_eq_flag, e, f, flagShiftFrom_zero_eq, sum_sub_scale, ← Complex.exp_add]
      congr 1
      unfold nodeScaleLog
      ring
    · -- slot Block 3: exponent `(1/d) F_i - F_u`
      intro u hu
      have e : additiveGeomExponent hmodel X G (slotBlock 3 u) =
          (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) -
            F.coefficient u := by
        rw [additiveGeomExponent_slotBlock]
        show additiveGeomBlockExp hmodel X G 3 u = _
        unfold additiveGeomBlockExp
        simp only [↓reduceIte, if_neg (by norm_num : ¬ (3:ℕ) = 0), if_neg (by norm_num : ¬ (3:ℕ) = 1),
          if_neg (by norm_num : ¬ (3:ℕ) = 2), if_pos (rfl : (3:ℕ) = 3), hr, if_pos hu]
      have f : ∀ w, additiveGeomFactor hmodel X G (slotBlock 3 u) w = Complex.exp
          (-(1 / (X.denominator : ℂ)) * ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
            (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G)) +
            (additiveChartExtension G).background w u) := by
        intro w
        rw [additiveGeomFactor_slotBlock]
        show additiveGeomBlockFactor hmodel X G 3 u w = _
        unfold additiveGeomBlockFactor
        simp only [↓reduceIte, if_neg (by norm_num : ¬ (3:ℕ) = 0), if_neg (by norm_num : ¬ (3:ℕ) = 1),
          if_neg (by norm_num : ¬ (3:ℕ) = 2), if_pos (rfl : (3:ℕ) = 3), hr, if_pos hu]
      rw [argument_eq_flag, e, f, flagShiftFrom_zero_eq, sum_sub_scale, sum_smul_scale,
        ← Complex.exp_add]
      congr 1
      unfold outerLeadLog nodeScaleLog
      push_cast
      ring
    · -- slot Block 4: exponent `(1/d) F_l - F_u`
      intro u hu
      have e : additiveGeomExponent hmodel X G (slotBlock 4 u) =
          (1 / (X.denominator : ℝ)) • F.coefficient (primaryLead (G.primary r0)) -
            F.coefficient u := by
        rw [additiveGeomExponent_slotBlock]
        show additiveGeomBlockExp hmodel X G 4 u = _
        unfold additiveGeomBlockExp
        simp only [↓reduceIte, if_neg (by norm_num : ¬ (4:ℕ) = 0), if_neg (by norm_num : ¬ (4:ℕ) = 1),
          if_neg (by norm_num : ¬ (4:ℕ) = 2), if_neg (by norm_num : ¬ (4:ℕ) = 3),
          if_pos (rfl : (4:ℕ) = 4), hr, if_pos hu]
      have f : ∀ w, additiveGeomFactor hmodel X G (slotBlock 4 u) w = Complex.exp
          (-(1 / (X.denominator : ℂ)) * ((Real.log ((G.primary r0).coefficient
            (primaryLead (G.primary r0))) : ℂ) +
            (additiveChartExtension G).background w (primaryLead (G.primary r0))) +
            (additiveChartExtension G).background w u) := by
        intro w
        rw [additiveGeomFactor_slotBlock]
        show additiveGeomBlockFactor hmodel X G 4 u w = _
        unfold additiveGeomBlockFactor
        simp only [↓reduceIte, if_neg (by norm_num : ¬ (4:ℕ) = 0), if_neg (by norm_num : ¬ (4:ℕ) = 1),
          if_neg (by norm_num : ¬ (4:ℕ) = 2), if_neg (by norm_num : ¬ (4:ℕ) = 3),
          if_pos (rfl : (4:ℕ) = 4), hr, if_pos hu]
      rw [argument_eq_flag, e, f, flagShiftFrom_zero_eq, sum_sub_scale, sum_smul_scale,
        ← Complex.exp_add]
      congr 1
      simp only [innerLeadLog, nodeScaleLog]
      push_cast
      ring
    · -- slot Block 5: exponent `(1/d) (F_i - F_l) - F_u`
      intro u hu
      have e : additiveGeomExponent hmodel X G (slotBlock 5 u) =
          (1 / (X.denominator : ℝ)) •
            (F.coefficient (additiveOuterLeadNode hmodel G) -
              F.coefficient (primaryLead (G.primary r0))) - F.coefficient u := by
        rw [additiveGeomExponent_slotBlock]
        show additiveGeomBlockExp hmodel X G 5 u = _
        unfold additiveGeomBlockExp
        simp only [↓reduceIte, if_neg (by norm_num : ¬ (5:ℕ) = 0), if_neg (by norm_num : ¬ (5:ℕ) = 1),
          if_neg (by norm_num : ¬ (5:ℕ) = 2), if_neg (by norm_num : ¬ (5:ℕ) = 3),
          if_neg (by norm_num : ¬ (5:ℕ) = 4), hr, if_pos hu]
      have f : ∀ w, additiveGeomFactor hmodel X G (slotBlock 5 u) w = Complex.exp
          ((1 / (X.denominator : ℂ)) * ((((Real.log ((G.primary r0).coefficient
            (primaryLead (G.primary r0))) - Real.log (additiveOuterLeadCoeff hmodel G) : ℝ)) : ℂ) +
            (additiveChartExtension G).background w (primaryLead (G.primary r0)) -
            (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G)) +
            (additiveChartExtension G).background w u) := by
        intro w
        rw [additiveGeomFactor_slotBlock]
        show additiveGeomBlockFactor hmodel X G 5 u w = _
        unfold additiveGeomBlockFactor
        simp only [↓reduceIte, if_neg (by norm_num : ¬ (5:ℕ) = 0), if_neg (by norm_num : ¬ (5:ℕ) = 1),
          if_neg (by norm_num : ¬ (5:ℕ) = 2), if_neg (by norm_num : ¬ (5:ℕ) = 3),
          if_neg (by norm_num : ¬ (5:ℕ) = 4), hr, if_pos hu]
      rw [argument_eq_flag, e, f, flagShiftFrom_zero_eq, sum_sub_scale, sum_smul_scale,
        sum_sub_scale, ← Complex.exp_add]
      congr 1
      simp only [innerLeadLog, outerLeadLog, nodeScaleLog]
      push_cast
      ring

end Hilbert16.AdditiveA
