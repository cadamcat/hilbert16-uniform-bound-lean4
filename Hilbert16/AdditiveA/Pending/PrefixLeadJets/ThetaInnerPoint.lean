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
/-! # The inner correction at the geometric point -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Index arithmetic of the geometric slots: `slotBlock blk u` lies after the five scalar slots,
with block `blk` and coordinate `u`. -/
private theorem geomSlotBlockCoords (blk : Fin 6) (u : Fin m) :
    ¬ (slotBlock blk u).val < 5 ∧ ((slotBlock blk u).val - 5) / m = blk.val ∧
      ((slotBlock blk u).val - 5) % m = u.val := by
  have hm : 0 < m := u.pos
  have hval : (slotBlock blk u).val = 5 + (u.val + m * blk.val) := by
    show 5 + blk.val * m + u.val = 5 + (u.val + m * blk.val)
    ring
  have hsub : (slotBlock blk u).val - 5 = u.val + m * blk.val := by
    rw [hval, Nat.add_sub_cancel_left]
  refine ⟨?_, ?_, ?_⟩
  · rw [hval]
    exact Nat.not_lt.mpr (Nat.le_add_right 5 _)
  · rw [hsub, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt u.isLt, zero_add]
  · rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]

/-- A small argument at a complex input: `exp (-∑_v ν_v Z_v)` times its factor at the ordinary
part. -/
private theorem geomArgumentApply (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (t : Fin (5 + 6 * m))
    (x : ComplexSpace (n + k)) :
    (additiveGeomPresentation hmodel X G).argument t x =
      Complex.exp (-∑ v : Fin m, (additiveGeomExponent hmodel X G t v : ℂ) *
        flagScales (additiveChartExtension G) x v) *
        additiveGeomFactor hmodel X G t (complexOrdinaryPart x) := by
  unfold FlagPresentation.argument flagShiftFrom
  simp only [Nat.zero_le, ↓reduceIte]

/-- The exponent of a block slot is the block exponent at the coordinate. -/
private theorem geomExponentBlock (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (blk : Fin 6) (u : Fin m) :
    additiveGeomExponent hmodel X G (slotBlock blk u) =
      additiveGeomBlockExp hmodel X G blk.val u := by
  obtain ⟨hnot, hdiv, hmod⟩ := geomSlotBlockCoords blk u
  unfold additiveGeomExponent
  dsimp only
  rw [dif_neg hnot, hdiv]
  exact congrArg (additiveGeomBlockExp hmodel X G blk.val) (Fin.ext hmod)

/-- The factor of a block slot is the block factor at the coordinate. -/
private theorem geomFactorBlock (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (blk : Fin 6) (u : Fin m) :
    additiveGeomFactor hmodel X G (slotBlock blk u) =
      additiveGeomBlockFactor hmodel X G blk.val u := by
  obtain ⟨hnot, hdiv, hmod⟩ := geomSlotBlockCoords blk u
  unfold additiveGeomFactor
  dsimp only
  rw [dif_neg hnot, hdiv]
  exact congrArg (additiveGeomBlockFactor hmodel X G blk.val) (Fin.ext hmod)

private theorem geomExponentSlot2 (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (u : Fin m) :
    additiveGeomExponent hmodel X G (slotBlock 2 u) = additiveGeomBlockExp hmodel X G 2 u :=
  geomExponentBlock hmodel X G 2 u

private theorem geomFactorSlot2 (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (u : Fin m) :
    additiveGeomFactor hmodel X G (slotBlock 2 u) = additiveGeomBlockFactor hmodel X G 2 u :=
  geomFactorBlock hmodel X G 2 u

private theorem geomExponentSlotZlInv (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    additiveGeomExponent hmodel X G (slotZlInv m) = additiveGeomScalarExp hmodel X G 3 := by
  have hlt : (slotZlInv m).val < 5 := by
    show (3 : ℕ) < 5
    norm_num
  unfold additiveGeomExponent
  exact dif_pos hlt

private theorem geomFactorSlotZlInv (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    additiveGeomFactor hmodel X G (slotZlInv m) = additiveGeomScalarFactor hmodel X G 3 := by
  have hlt : (slotZlInv m).val < 5 := by
    show (3 : ℕ) < 5
    norm_num
  unfold additiveGeomFactor
  exact dif_pos hlt

/-- On the primary inner branch, the block exponent at a coordinate beyond the leading node. -/
private theorem geomBlockExpTwo (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) (u : Fin m)
    (h : primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0) :
    additiveGeomBlockExp hmodel X G 2 u =
      F.coefficient (primaryLead (G.primary r0)) - F.coefficient u := by
  unfold additiveGeomBlockExp
  simp [hc, h.1, h.2]

/-- On the primary inner branch, the block factor at a coordinate beyond the leading node. -/
private theorem geomBlockFactorTwo (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) (u : Fin m)
    (h : primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0) :
    additiveGeomBlockFactor hmodel X G 2 u = fun w =>
      Complex.exp ((additiveChartExtension G).background w u -
        (additiveChartExtension G).background w (primaryLead (G.primary r0))) := by
  unfold additiveGeomBlockFactor
  simp [hc, h.1, h.2]

private theorem geomScalarExpThree (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) :
    additiveGeomScalarExp hmodel X G 3 = F.coefficient (primaryLead (G.primary r0)) := by
  unfold additiveGeomScalarExp
  simp [hc]

private theorem geomScalarFactorThree (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) :
    additiveGeomScalarFactor hmodel X G 3 = fun w =>
      Complex.exp (-(additiveChartExtension G).background w (primaryLead (G.primary r0))) /
        ((G.primary r0).coefficient (primaryLead (G.primary r0)) : ℂ) := by
  unfold additiveGeomScalarFactor
  simp [hc]

/-- `exp (-log A) = A⁻¹` for positive `A`. -/
private theorem geomExpNegLogReal {A : ℝ} (hA : 0 < A) :
    Complex.exp (-(Real.log A : ℂ)) = (A : ℂ)⁻¹ := by
  rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hA]

/-- Division cancellation for a product of reciprocal exponentials. -/
private theorem geomExpDivCancel {A : ℂ} (hA : A ≠ 0) (e f : ℂ) (h : e * f = 1) :
    A * e * (f / A) = 1 := by
  calc A * e * (f / A) = (e * f) * (A * A⁻¹) := by ring
    _ = 1 := by rw [h, mul_inv_cancel₀ hA, mul_one]

/-- The slot `slotZlInv m` at the geometric point is `exp (-innerLeadLog)`. -/
private theorem geomArgumentSlotZlInv (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) :
    (additiveGeomPresentation hmodel X G).argument (slotZlInv m) x =
      Complex.exp (-innerLeadLog G r0 x) := by
  have hA1 : 0 < (G.primary r0).coefficient (primaryLead (G.primary r0)) :=
    (Classical.choose_spec (G.primary r0).positive_leading).1
  rw [geomArgumentApply, geomExponentSlotZlInv, geomFactorSlotZlInv, geomScalarExpThree hmodel X G hc,
    geomScalarFactorThree hmodel X G hc]
  simp only [innerLeadLog, nodeScaleLog, neg_add, Complex.exp_add]
  rw [geomExpNegLogReal hA1]
  ring

/-- The slot `slotBlock 2 u` at the geometric point, for `u` beyond the leading node. -/
private theorem geomArgumentSlotBlock2 (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) (u : Fin m)
    (hlu : primaryLead (G.primary r0) < u) (hcu : (G.primary r0).coefficient u ≠ 0) :
    (additiveGeomPresentation hmodel X G).argument (slotBlock 2 u) x =
      Complex.exp (nodeScaleLog (additiveChartExtension G) u x -
        nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x) := by
  have h : primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 := ⟨hlu, hcu⟩
  rw [geomArgumentApply, geomExponentSlot2, geomFactorSlot2, geomBlockExpTwo hmodel X G hc u h,
    geomBlockFactorTwo hmodel X G hc u h]
  simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  rw [← Complex.exp_add]
  congr 1
  simp only [nodeScaleLog]
  ring

/-- At the geometric point of an input, for a primary inner clock, `1 + Θ_q` is the inner clock
divided by its leading term `exp (innerLeadLog) = A₁ Z_l`.

Proof sketch: as `one_add_additiveThetaQ_geomPoint` (`ThetaQPoint.lean`): unfold
`additiveThetaInner` (`PrefixShifts.lean:1502`) at `hc`, rewrite the slots `slotBlock 2 u` and
`slotZlInv m` by `additiveGeom_argument_formulas` (`GeomArguments.lean`, primary clause at `r0`),
expand `chartClock0Val_eq_sum` (`PrefixShifts.lean:812`) with `clockCoefficients_local
(G.clockExpression 0) = (G.primary r0).coefficient` (rewrite `hc`), use `primary_logs` and
`flagScales_eq_exp_nodeScaleLog` for the nodes with nonzero coefficient, and compare term by term
(`u = l` gives `1`, `u < l` vanish by `positive_leading`). Source: `06-additive.tex:1211–1252`. -/
theorem one_add_additiveThetaInner_geomPoint (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) :
    1 + additiveThetaInner G (additiveGeomPoint hmodel X G x) =
      chartClock0Val G x * Complex.exp (-innerLeadLog G r0 x) := by
  have hA1 : 0 < (G.primary r0).coefficient (primaryLead (G.primary r0)) :=
    (Classical.choose_spec (G.primary r0).positive_leading).1
  have hbelow : ∀ j, j < primaryLead (G.primary r0) → (G.primary r0).coefficient j = 0 :=
    (Classical.choose_spec (G.primary r0).positive_leading).2
  have hA1c : ((G.primary r0).coefficient (primaryLead (G.primary r0)) : ℂ) ≠ 0 := by
    exact_mod_cast hA1.ne'
  have hILL : Complex.exp (-innerLeadLog G r0 x) =
      Complex.exp (-nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x) /
        ((G.primary r0).coefficient (primaryLead (G.primary r0)) : ℂ) := by
    simp only [innerLeadLog, neg_add, Complex.exp_add]
    rw [geomExpNegLogReal hA1]
    ring
  have hscale : ∀ u : Fin m, (G.primary r0).coefficient u ≠ 0 →
      flagScales (additiveChartExtension G) x u =
        Complex.exp (nodeScaleLog (additiveChartExtension G) u x) := fun u hu =>
    flagScales_eq_exp_nodeScaleLog (additiveChartExtension G) x ((G.primary r0).primary_logs u hu)
  have hterm : ∀ u : Fin m,
      ((G.primary r0).coefficient u : ℂ) * flagScales (additiveChartExtension G) x u *
          Complex.exp (-innerLeadLog G r0 x) =
        (if u = primaryLead (G.primary r0) then 1 else 0) +
          (if primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 then
            (((G.primary r0).coefficient u /
              (G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ) *
              Complex.exp (nodeScaleLog (additiveChartExtension G) u x -
                nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x)
          else 0) := by
    intro u
    rw [hILL]
    by_cases hcu : (G.primary r0).coefficient u = 0
    · have hne : u ≠ primaryLead (G.primary r0) := by
        intro h
        rw [h] at hcu
        exact hA1.ne' hcu
      rw [if_neg hne,
        if_neg (show ¬ (primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0) from
          fun h => h.2 hcu), hcu]
      simp
    · rcases lt_trichotomy u (primaryLead (G.primary r0)) with hlt | heq | hgt
      · exact absurd (hbelow u hlt) hcu
      · subst heq
        simp only [lt_irrefl, false_and, ↓reduceIte, add_zero]
        rw [hscale _ hcu]
        have hN : Complex.exp (nodeScaleLog (additiveChartExtension G)
              (primaryLead (G.primary r0)) x) *
            Complex.exp (-nodeScaleLog (additiveChartExtension G)
              (primaryLead (G.primary r0)) x) = 1 := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        exact geomExpDivCancel hA1c _ _ hN
      · rw [if_neg (show u ≠ primaryLead (G.primary r0) from hgt.ne'),
          if_pos (show primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 from
            ⟨hgt, hcu⟩),
          zero_add, hscale u hcu, Complex.exp_sub, Complex.exp_neg]
        push_cast
        ring
  have hLHS : additiveThetaInner G (additiveGeomPoint hmodel X G x) =
      (∑ u : Fin m, if primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 then
          (((G.primary r0).coefficient u /
            (G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ) *
            (additiveGeomPresentation hmodel X G).argument (slotBlock 2 u) x
        else 0) +
        chartClock0Ord G (complexOrdinaryPart x) *
          (additiveGeomPresentation hmodel X G).argument (slotZlInv m) x := by
    unfold additiveThetaInner additiveGeomPoint
    rw [hc]
  have hRHS : chartClock0Val G x =
      (∑ u : Fin m, (((G.primary r0).coefficient u : ℝ) : ℂ) *
        flagScales (additiveChartExtension G) x u) +
        chartClock0Ord G (complexOrdinaryPart x) := by
    rw [chartClock0Val_eq_sum]
    simp only [hc, clockCoefficients_local]
  have hL2 : (∑ u : Fin m, if primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 then
          (((G.primary r0).coefficient u /
            (G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ) *
            (additiveGeomPresentation hmodel X G).argument (slotBlock 2 u) x
        else 0) =
      ∑ u : Fin m, if primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 then
          (((G.primary r0).coefficient u /
            (G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ) *
            Complex.exp (nodeScaleLog (additiveChartExtension G) u x -
              nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x)
        else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0
    · rw [if_pos h, if_pos h, geomArgumentSlotBlock2 hmodel X G x hc u h.1 h.2]
    · rw [if_neg h, if_neg h]
  have hsumR : (∑ u : Fin m, (((G.primary r0).coefficient u : ℝ) : ℂ) *
        flagScales (additiveChartExtension G) x u) * Complex.exp (-innerLeadLog G r0 x) =
      1 + ∑ u : Fin m, if primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 then
          (((G.primary r0).coefficient u /
            (G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ) *
            Complex.exp (nodeScaleLog (additiveChartExtension G) u x -
              nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x)
        else 0 := by
    rw [Finset.sum_mul]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  rw [hLHS, hRHS, geomArgumentSlotZlInv hmodel X G x hc, hL2]
  linear_combination -hsumR

end Hilbert16.AdditiveA
