import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LaterBall
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4Case
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-! # The inner lead logarithm at its own fringe -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Weighted sum of real exponents `ν` at a band `j`, against real numbers `R` that are at least `r - 1`
at `j` and at most `r / sw + 1` in modulus after `j`, under the dominance `4 Σ_{l ≠ j} |ν_l| ≤ sw ν_j`:
the weighted sum is at least `ν_j (r - 1) - ν_j r / 4 - Σ_l |ν_l|`. -/
private theorem innerLead_weighted_sum_lower (ν R : Fin m → ℝ) (j : Fin m) (r sw : ℝ)
    (hsw : 0 < sw) (hr : 0 ≤ r)
    (hlow : ∀ l, l < j → ν l = 0) (hνj : 0 < ν j) (hRj : r - 1 ≤ R j)
    (hR : ∀ l, j < l → |R l| ≤ r / sw + 1)
    (hdom : 4 * ∑ l, |if l = j then 0 else ν l| ≤ sw * ν j) :
    ν j * (r - 1) - ν j * r / 4 - ∑ l, |ν l| ≤ ∑ l, ν l * R l := by
  classical
  have hterm : ∀ l, (if l = j then ν j * (r - 1) else 0) -
      |if l = j then 0 else ν l| * (r / sw) - |ν l| ≤ ν l * R l := by
    intro l
    rcases lt_trichotomy l j with h | h | h
    · rw [if_neg (ne_of_lt h), if_neg (ne_of_lt h), hlow l h]
      have : 0 ≤ r / sw := div_nonneg hr hsw.le
      simp only [zero_mul, abs_zero, sub_zero]
      linarith
    · subst h
      simp only [if_true, abs_zero, zero_mul, sub_zero]
      have := mul_le_mul_of_nonneg_left hRj hνj.le
      have := abs_nonneg (ν l)
      linarith
    · rw [if_neg (ne_of_gt h), if_neg (ne_of_gt h)]
      have h1 := hR l h
      have h2 : -(|ν l| * |R l|) ≤ ν l * R l := by
        rw [← abs_mul]; exact neg_abs_le _
      have h3 : |ν l| * |R l| ≤ |ν l| * (r / sw + 1) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      linarith
  have hsum := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hterm l)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j,
    if_pos (Finset.mem_univ j), ← Finset.sum_mul] at hsum
  have h4 : (∑ l, |if l = j then 0 else ν l|) * (r / sw) ≤ ν j * r / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hsw]
    nlinarith
  linarith

/-- If `dominanceSideWeight (t • c) j ≤ w` for a scale `t > 0` and a vector `c` with `c_j > 0`, then
`4 Σ_{l ≠ j} |c_l| ≤ w c_j`. The dominance side weight is invariant under positive rescaling. -/
private theorem innerLead_dominance_le (c : Fin m → ℝ) (j : Fin m) (t w : ℝ) (ht : 0 < t)
    (hcj : 0 < c j) (hw : dominanceSideWeight (t • c) j ≤ w) :
    4 * ∑ l, |if l = j then 0 else c l| ≤ w * c j := by
  have hcj0 : c j ≠ 0 := hcj.ne'
  have hratio : ∀ l : Fin m, |if l = j then 0 else (t • c) l / (t • c) j| =
      |if l = j then 0 else c l / c j| := by
    intro l
    by_cases hl : l = j
    · simp [hl]
    · simp only [if_neg hl, Pi.smul_apply, smul_eq_mul]
      rw [mul_div_mul_left _ _ ht.ne']
  unfold dominanceSideWeight at hw
  simp only [hratio] at hw
  have h2 : ∑ l, |if l = j then 0 else c l| = c j * ∑ l, |if l = j then 0 else c l / c j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l = j
    · simp [hl]
    · simp only [if_neg hl]
      rw [abs_div, abs_of_pos hcj]
      field_simp
  have h3 : 4 * ∑ l, |if l = j then 0 else c l / c j| ≤ w := by linarith
  rw [h2]
  calc 4 * (c j * ∑ l, |if l = j then 0 else c l / c j|)
      = c j * (4 * ∑ l, |if l = j then 0 else c l / c j|) := by ring
    _ ≤ c j * w := mul_le_mul_of_nonneg_left h3 hcj.le
    _ = w * c j := by ring

/-- At the band `j = σ(l)` of the inner leading row, at a point of the ordinary ball whose own real part is at least
`r - 1` and whose later real parts are at most `r / sw + 1` in modulus, for a side weight `sw` above the plan's,
`Re innerLeadLog ≥ (3/4) c_{l,j} r - C₀` with `c_{l,j} = F.coefficient l j > 0`.

Proof sketch: `innerLeadLog G r₀ y = log A₁ + Σ_v c_{l,v} Z_v(y) + background(ord y) l` (`innerLeadLog`,
`nodeScaleLog`, `PrefixShifts.lean:2247`); `c_{l,v} = 0` for `v < j` and `c_{l,j} > 0` (`flagFirstIndex`,
`dependent_coeff_pos_local` and `primaryLead_not_free_local`, `PrefixShifts.lean:577`). The slot `h_q` has exponent
`(1/d) c_l` with first index `j` (`flagFirstIndex_slotHq`, `P4Case.lean`), so the dominance part of the plan side weight
gives `4 Σ_{v ≠ j} |c_{l,v}| ≤ sw c_{l,j}` (as `hdomsw`/`hdom` in `additive_laterFringe_ball`, `LaterBall.lean:437–460`:
`additivePrefixSideWeight_bounds … .2.1 (slotHq m)`, then scale by `d`). Then `current_weighted_sum_lower`
(`LaterBall.lean:54`, private) gives `Σ_v c_{l,v} Re Z_v ≥ c_{l,j}(r-1) - c_{l,j} r/4 - Σ|c_l|`. The
background is bounded on the closed ball of radius `3/2` times the ordinary radius (compact, inside the chart domain;
`isCompact_closedBall … exists_bound_of_continuousOn`); take
`C₀ := c_{l,j} + Σ_v |c_{l,v}| + |log A₁| + sup ‖background‖`. Source: `02-flags.tex:581–634`; `06-additive.tex:1389–1398`. -/
theorem innerLeadLog_re_lower (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b)
    {r₀ : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r₀)
    (j : Fin m) (hj : j.val = flagFirstIndex (F.coefficient (primaryLead (G.primary r₀)))) :
    0 < F.coefficient (primaryLead (G.primary r₀)) j ∧
    ∃ C₀ : ℝ, ∀ (r sw : ℝ) (y : ComplexSpace (n + k)), 0 < sw →
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight ≤ sw →
      0 ≤ r →
      complexOrdinaryPart y ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      (∀ l : Fin m, j < l → |(flagScales (additiveChartExtension G) y l).re| ≤ r / sw + 1) →
      r - 1 ≤ (flagScales (additiveChartExtension G) y j).re →
      3 / 4 * F.coefficient (primaryLead (G.primary r₀)) j * r - C₀ ≤ (innerLeadLog G r₀ y).re := by
  -- the leading row has a positive first nonzero entry, at the band `j`
  have hlpos : 0 < exponentOfCoordinates m (F.coefficient (primaryLead (G.primary r₀))) :=
    (dependent_coeff_pos_local (primaryLead_not_free_local (G.primary r₀))).1
  have hjeq : j = ⟨flagFirstIndex (F.coefficient (primaryLead (G.primary r₀))),
      flagFirstIndex_lt_of_pos_local hlpos⟩ := Fin.ext hj
  have hcj : 0 < F.coefficient (primaryLead (G.primary r₀)) j := by
    rw [hjeq]
    exact flagFirstIndex_pos_local hlpos
  have hlow : ∀ v : Fin m, v < j → F.coefficient (primaryLead (G.primary r₀)) v = 0 := by
    intro v hv
    have hvj : v.val < flagFirstIndex (F.coefficient (primaryLead (G.primary r₀))) := by
      rw [← hj]
      exact hv
    exact flagFirstIndex_zero_of_lt_local v.isLt hvj
  -- the slot exponent `h_q` is `(1/d)` times the leading row, and its first index is `j`
  have hexp : (additiveGeomPresentation hmodel X G).exponent (slotHq m) =
      (1 / (X.denominator : ℝ)) • F.coefficient (primaryLead (G.primary r₀)) := by
    show additiveGeomExponent hmodel X G (slotHq m) = _
    unfold additiveGeomExponent
    rw [dif_pos (show (slotHq m).val < 5 by simp [slotHq])]
    simp only [slotHq, additiveGeomScalarExp, hc]
  have hd : 0 < (1 / (X.denominator : ℝ)) :=
    one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos)
  have hidx : j = ⟨flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent (slotHq m)),
      flagFirstIndex_lt_of_pos_local
        ((additiveGeomPresentation hmodel X G).exponent_positive (slotHq m))⟩ :=
    Fin.ext (hj.trans (flagFirstIndex_slotHq hmodel X G hc).symm)
  refine ⟨hcj, F.coefficient (primaryLead (G.primary r₀)) j +
      ∑ v, |F.coefficient (primaryLead (G.primary r₀)) v| +
      |Real.log ((G.primary r₀).coefficient (primaryLead (G.primary r₀)))| +
      (D.backgroundBound + 1), ?_⟩
  intro r sw y hsw hmin hr hy hlarge hRj
  -- the dominance of the slot exponent in the plan side weight
  let Pinit := buildInitialPlan_local
    ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
      (additiveMap_nodes_pos hmodel G)) R'
  have hwplan : additivePrefixSideWeight hmodel X G word Pinit.working ≤
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight :=
    le_max_right _ _
  have hbounds := additivePrefixSideWeight_bounds hmodel X G word Pinit.working (hwplan.trans hmin)
  have hdomj : dominanceSideWeight ((additiveGeomPresentation hmodel X G).exponent (slotHq m)) j ≤ sw := by
    rw [hidx]
    exact hbounds.2.1 (slotHq m)
  rw [hexp] at hdomj
  have hdom := innerLead_dominance_le (F.coefficient (primaryLead (G.primary r₀))) j
    (1 / (X.denominator : ℝ)) sw hd hcj hdomj
  have hsum := innerLead_weighted_sum_lower (F.coefficient (primaryLead (G.primary r₀)))
    (fun v => (flagScales (additiveChartExtension G) y v).re) j r sw hsw hr hlow hcj hRj hlarge hdom
  beta_reduce at hsum
  -- the background is bounded on the ordinary target, which contains the ball of radius `3/2`
  have hR0 := additiveOrdRadius_pos X G
  have hyT : complexOrdinaryPart y ∈ additiveOrdTarget X G :=
    ball_four_additiveOrdRadius_subset X G (Metric.ball_subset_ball (by linarith) hy)
  have hbgn : ‖(additiveChartExtension G).background (complexOrdinaryPart y)
      (primaryLead (G.primary r₀))‖ < D.backgroundBound + 1 :=
    hyT.2.1 (primaryLead (G.primary r₀))
  have hbg : |((additiveChartExtension G).background (complexOrdinaryPart y)
      (primaryLead (G.primary r₀))).re| ≤ D.backgroundBound + 1 :=
    (Complex.abs_re_le_norm _).trans hbgn.le
  -- the real part of the inner lead logarithm is a sum of the three pieces
  have hre : (innerLeadLog G r₀ y).re =
      Real.log ((G.primary r₀).coefficient (primaryLead (G.primary r₀))) +
        ∑ v, F.coefficient (primaryLead (G.primary r₀)) v *
          (flagScales (additiveChartExtension G) y v).re +
        ((additiveChartExtension G).background (complexOrdinaryPart y)
          (primaryLead (G.primary r₀))).re := by
    simp only [innerLeadLog, nodeScaleLog, Complex.add_re, Complex.ofReal_re, Complex.re_sum,
      Complex.re_ofReal_mul]
    ring
  have hcancel : F.coefficient (primaryLead (G.primary r₀)) j * (r - 1) -
      F.coefficient (primaryLead (G.primary r₀)) j * r / 4 =
      3 / 4 * F.coefficient (primaryLead (G.primary r₀)) j * r -
        F.coefficient (primaryLead (G.primary r₀)) j := by ring
  have hlog := neg_abs_le (Real.log ((G.primary r₀).coefficient (primaryLead (G.primary r₀))))
  have hbg_lo := (abs_le.mp hbg).1
  rw [hre]
  linarith [hsum, hcancel, hlog, hbg_lo]

end Hilbert16.AdditiveA
