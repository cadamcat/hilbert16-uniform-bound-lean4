import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3rDefs
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.GeomArguments
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ThetaInnerPoint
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
/-! # The inverse inner clock on the slices of the bands up to `l + 1` -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A function on the coordinates that vanishes below `L ≤ m` has first index at least `L`. -/
private theorem invClockInner_late_le_flagFirstIndex {ν : Space m} {L : ℕ} (hL : L ≤ m)
    (hz : ∀ i : Fin m, i.val < L → ν i = 0) : L ≤ flagFirstIndex ν := by
  classical
  unfold flagFirstIndex
  by_cases h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0
  · rw [dif_pos h]
    obtain ⟨hl, hne⟩ := Nat.find_spec h
    by_contra hlt
    push_neg at hlt
    exact hne (hz ⟨Nat.find h, hl⟩ hlt)
  · rw [dif_neg h]
    exact hL

/-- The exponent of the inverse inner clock slot is the exponent of the primary lead node. -/
private theorem invClockInner_late_exponent_zlInv (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) :
    additiveGeomExponent hmodel X G (slotZlInv m) =
      F.coefficient (primaryLead (G.primary r0)) := by
  unfold additiveGeomExponent
  rw [dif_pos (show (slotZlInv m).val < 5 from by simp [slotZlInv])]
  simp [slotZlInv, additiveGeomScalarExp, hc]

/-- The exponent of the inner square-root slot is `(1/d)` times the exponent of the primary lead. -/
private theorem invClockInner_late_exponent_hq (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) :
    additiveGeomExponent hmodel X G (slotHq m) =
      (1 / (X.denominator : ℝ)) • F.coefficient (primaryLead (G.primary r0)) := by
  unfold additiveGeomExponent
  rw [dif_pos (show (slotHq m).val < 5 from by simp [slotHq])]
  simp [slotHq, additiveGeomScalarExp, hc]

private theorem invClockInner_late_slotBlock_decode (blk : Fin 6) (u : Fin m) :
    ((slotBlock blk u).val - 5) / m = blk.val ∧ ((slotBlock blk u).val - 5) % m = u.val := by
  have hm : 0 < m := u.pos
  have h5 : (slotBlock blk u).val - 5 = u.val + m * blk.val := by
    show 5 + blk.val * m + u.val - 5 = u.val + m * blk.val
    rw [mul_comm]
    omega
  rw [h5]
  exact ⟨by rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt u.isLt, zero_add],
    by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]⟩

private theorem invClockInner_late_exponent_slotBlock (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (blk : Fin 6) (u : Fin m) :
    additiveGeomExponent hmodel X G (slotBlock blk u) =
      additiveGeomBlockExp hmodel X G blk.val u := by
  obtain ⟨h1, h2⟩ := invClockInner_late_slotBlock_decode blk u
  have hlt : ¬ (slotBlock blk u).val < 5 := by
    show ¬ (5 + blk.val * m + u.val < 5)
    omega
  unfold additiveGeomExponent
  rw [dif_neg hlt]
  dsimp only
  rw [h1]
  congr 1
  exact Fin.ext h2

/-- The exponent of the block-two slot at an index after the primary lead is the difference of the
exponents of the lead and of that index. -/
private theorem invClockInner_late_exponent_block (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) (u : Fin m)
    (hu : primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0) :
    additiveGeomExponent hmodel X G (slotBlock 2 u) =
      F.coefficient (primaryLead (G.primary r0)) - F.coefficient u := by
  rw [invClockInner_late_exponent_slotBlock hmodel X G 2 u]
  show additiveGeomBlockExp hmodel X G 2 u = _
  unfold additiveGeomBlockExp
  simp [hc, hu]

/-- For a primary inner clock and a band `j' ≤ l + 1`, at every slot vector that agrees with the actual arguments
on the slots that are not early at `j'`, the inner unit perturbation is its value at the geometric point, and (when
it is small) the inverse inner clock of the slots is the inverse of the inner clock.

Proof sketch: `additiveThetaInner` (`PrefixShiftsBase.lean:1502`, primary case) reads only `slotZlInv m` (exponent
`F_l`, first index `σ(l)`) and the slots `slotBlock 2 u` with `l < u`, `P0.coefficient u ≠ 0` (exponent `F_l − F_u`,
`additiveGeomBlockExp`, `blk = 2`; decode the index as in `additiveGeom_argument_formulas`,
`Pending/PrefixLeadJets/GeomArguments.lean`), and `slotHq m` has exponent `(1/d) F_l` (`flagFirstIndex_slotHq`,
`P4Case.lean`). All these exponents vanish at the coordinates `≤ l` (`F.triangular`: `F_l`, `F_u` vanish at the
indices `≤ l` resp. `≤ u`), so their first indices are `≥ l + 1 ≥ j'` and the slots are not early at `j'`
(`FlagPresentation.Early`): by `hv` they are the actual arguments, which are the slots of
`additiveGeomPoint hmodel X G x` (`OuterBins.lean:101`). This gives the first conjunct. For the second,
`invClockInner X G (v, w) = v_{hq}^d (1 + Θ_q(v, w))⁻¹` (`PrefixShifts.lean`), `v_{hq} = exp (-(1/d) innerLeadLog G r0 x)`
(`additiveGeom_argument_formulas`), so `v_{hq}^d = exp (-innerLeadLog G r0 x)` (`← Complex.exp_nat_mul`); with
`1 + Θ_q(geomPoint x) = chartClock0Val G x · exp (-innerLeadLog G r0 x)` (`one_add_additiveThetaInner_geomPoint`,
`Pending/PrefixLeadJets/ThetaInnerPoint.lean`), nonzero since `‖Θ_q‖ < 1`, this is `(chartClock0Val G x)⁻¹`.
Source: `06-additive.tex:1385–1420`. -/
theorem invClockInner_eq_inv_of_late (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (j' : ℕ) (hj' : j' ≤ (primaryLead (G.primary r0)).val + 1) (x : ComplexSpace (n + k))
    (v : Fin (5 + 6 * m) → ℂ)
    (hv : ∀ u, ¬ (additiveGeomPresentation hmodel X G).Early j' u →
      v u = (additiveGeomPresentation hmodel X G).argument u x) :
    additiveThetaInner G (v, complexOrdinaryPart x) =
        additiveThetaInner G (additiveGeomPoint hmodel X G x) ∧
      (‖additiveThetaInner G (v, complexOrdinaryPart x)‖ < 1 →
        invClockInner X G (v, complexOrdinaryPart x) = (chartClock0Val G x)⁻¹) := by
  -- every exponent used below vanishes at the coordinates up to the primary lead
  have hzero : ∀ i : Fin m, i.val < (primaryLead (G.primary r0)).val + 1 →
      F.coefficient (primaryLead (G.primary r0)) i = 0 := fun i hi =>
    F.triangular (primaryLead (G.primary r0)) i (Fin.le_iff_val_le_val.mpr (by omega))
  have hzeroU : ∀ u : Fin m, primaryLead (G.primary r0) < u → ∀ i : Fin m,
      i.val < (primaryLead (G.primary r0)).val + 1 → F.coefficient u i = 0 := by
    intro u hlu i hi
    have hlu' := Fin.lt_iff_val_lt_val.mp hlu
    exact F.triangular u i (Fin.le_iff_val_le_val.mpr (by omega))
  -- a slot whose exponent vanishes up to the primary lead is not early at band `j'`
  have hnot : ∀ s : Fin (5 + 6 * m),
      (∀ i : Fin m, i.val < (primaryLead (G.primary r0)).val + 1 →
        additiveGeomExponent hmodel X G s i = 0) →
      ¬ (additiveGeomPresentation hmodel X G).Early j' s := by
    intro s hs
    unfold FlagPresentation.Early
    change ¬ flagFirstIndex (additiveGeomExponent hmodel X G s) < j'
    refine not_lt.mpr (hj'.trans ?_)
    exact invClockInner_late_le_flagFirstIndex
      (L := (primaryLead (G.primary r0)).val + 1)
      (by have := (primaryLead (G.primary r0)).isLt; omega) hs
  -- first conjunct: the inner theta sum only reads slots that are not early
  have hθ1 : additiveThetaInner G (v, complexOrdinaryPart x) =
      additiveThetaInner G (additiveGeomPoint hmodel X G x) := by
    simp only [additiveThetaInner, hc, additiveGeomPoint]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0
      · rw [if_pos hu, if_pos hu, hv (slotBlock 2 u) (hnot (slotBlock 2 u) fun i hi => by
          rw [invClockInner_late_exponent_block hmodel X G hc u hu]
          simp [hzero i hi, hzeroU u hu.1 i hi])]
      · rw [if_neg hu, if_neg hu]
    · rw [hv (slotZlInv m) (hnot (slotZlInv m) fun i hi => by
        rw [invClockInner_late_exponent_zlInv hmodel X G hc]
        exact hzero i hi)]
  -- second conjunct
  refine ⟨hθ1, fun _ => ?_⟩
  have hd : (X.denominator : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt X.denominator_pos
  have hqv : v (slotHq m) = (additiveGeomPresentation hmodel X G).argument (slotHq m) x :=
    hv (slotHq m) (hnot (slotHq m) fun i hi => by
      rw [invClockInner_late_exponent_hq hmodel X G hc]
      simp [hzero i hi])
  have harg : (additiveGeomPresentation hmodel X G).argument (slotHq m) x =
      Complex.exp (-(1 / (X.denominator : ℂ)) * innerLeadLog G r0 x) :=
    ((additiveGeom_argument_formulas hmodel X G x).2.2.2.2 r0 hc).1
  have hpow : ((additiveGeomPresentation hmodel X G).argument (slotHq m) x) ^ X.denominator =
      Complex.exp (-innerLeadLog G r0 x) := by
    rw [harg, ← Complex.exp_nat_mul]
    congr 1
    rw [show (X.denominator : ℂ) * (-(1 / (X.denominator : ℂ)) * innerLeadLog G r0 x) =
        -((X.denominator : ℂ) * (1 / (X.denominator : ℂ))) * innerLeadLog G r0 x by ring,
      mul_one_div_cancel hd, neg_one_mul]
  have hθ2 : 1 + additiveThetaInner G (v, complexOrdinaryPart x) =
      chartClock0Val G x * Complex.exp (-innerLeadLog G r0 x) := by
    rw [hθ1]
    exact one_add_additiveThetaInner_geomPoint hmodel X G x hc
  show v (slotHq m) ^ X.denominator *
      (1 + additiveThetaInner G (v, complexOrdinaryPart x))⁻¹ = (chartClock0Val G x)⁻¹
  rw [hqv, hpow, hθ2, mul_inv]
  have he : Complex.exp (-innerLeadLog G r0 x) ≠ 0 := Complex.exp_ne_zero _
  rw [← mul_assoc, mul_comm (Complex.exp _) (chartClock0Val G x)⁻¹, mul_assoc,
    mul_inv_cancel₀ he, mul_one]

end Hilbert16.AdditiveA
