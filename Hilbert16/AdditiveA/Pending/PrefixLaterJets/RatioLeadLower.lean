import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.OuterLeadLower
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
/-! # A lower bound of the ratio logarithm at its first index -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Dominance: a positive multiple of a vector, whose dominance weight at a positive entry `j` is at most
`sw`, has `4 Σ_{l ≠ j} |c_l| ≤ sw c_j`. -/
private theorem ratio_dominance_hdom (c : Fin m → ℝ) (j : Fin m) (hcj : 0 < c j)
    (μ : ℝ) (hμ : 0 < μ) (sw : ℝ) (h : dominanceSideWeight (μ • c) j ≤ sw) :
    4 * ∑ l, |if l = j then 0 else c l| ≤ sw * c j := by
  unfold dominanceSideWeight at h
  have hratio : ∀ l : Fin m, (μ • c) l / (μ • c) j = c l / c j := by
    intro l
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hμ.ne'
  simp only [hratio] at h
  have hsplit : ∀ l : Fin m, |if l = j then 0 else c l| =
      c j * |if l = j then 0 else c l / c j| := by
    intro l
    split_ifs with hlj
    · simp
    · rw [abs_div, abs_of_pos hcj]
      field_simp
  have hS : ∑ l, |if l = j then 0 else c l| =
      c j * ∑ l, |if l = j then 0 else c l / c j| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => hsplit l
  have hT : 0 ≤ ∑ l, |if l = j then 0 else c l / c j| :=
    Finset.sum_nonneg fun l _ => abs_nonneg _
  have h4 : 4 * ∑ l, |if l = j then 0 else c l / c j| ≤ sw := by linarith
  rw [hS]
  linarith [mul_le_mul_of_nonneg_left h4 hcj.le]

/-- The weighted sum of a current exponent at band `j` against real parts at least `r - 1` at `j` and
at most `r / sw + 1` in modulus after `j`, under the dominance `4 Σ_{l ≠ j} |ν_l| ≤ sw ν_j`. -/
private theorem ratio_current_weighted_sum_lower (ν R : Fin m → ℝ) (j : Fin m) (r sw : ℝ)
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

/-- Transport of a dominance weight along an equality of the first index. -/
private theorem ratio_dominance_index (ν : Fin m → ℝ) (a : ℕ) (ha : a < m) (j : Fin m)
    (hj : a = j.val) (w : ℝ) (h : dominanceSideWeight ν ⟨a, ha⟩ ≤ w) :
    dominanceSideWeight ν j ≤ w := by
  obtain ⟨jv, hjv⟩ := j
  subst hj
  exact h

/-- For a primary inner clock, at the band `j = σ(F_i − F_l)` with later real parts at most `r/sw + 1` and own real part at
least `r − 1`, the real part of the ratio logarithm `L_Q − L_q = log(A₀ Z_i) − log(A₁ Z_l)` is at least
`(3/4)(F_i − F_l)_j r − C₀`.

Proof sketch: as `outerLeadLog_re_lower` (`OuterLeadLower.lean`) with the row `F_i − F_l` in place of `F_i`:
`outerLeadLog − innerLeadLog = log A₀ − log A₁ + bg_i − bg_l + Σ_v (F_i − F_l)_v Z_v` (`nodeScaleLog`); the row vanishes
before `j` (`flagFirstIndex_zero_of_lt_local`) and is positive at `j` (`flagFirstIndex_pos_local`,
`inner_retirement_order_local`.2.1); the backgrounds are bounded on the closed `3/2` ordinary ball; the later terms are at
most `Σ_{v > j} |(F_i − F_l)_v| (r/sw + 1)`, and the dominance clause of the side weight
(`additivePrefixSideWeight_bounds`, `hw_inner`.2: `dominanceSideWeight (F_i − F_l) j ≤ minimumSideWeight`) gives
`Σ_{v > j} |(F_i − F_l)_v| / sw ≤ (1/4)(F_i − F_l)_j` as in the proof of `outerLeadLog_re_lower`.
Source: `02-flags.tex:581–634`; `06-additive.tex:1316–1335`. -/
theorem ratioLeadLog_re_lower (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (j : Fin m) (hj : j.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0)))) :
    0 < (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0))) j ∧
    ∃ C₀ : ℝ, ∀ (r sw : ℝ) (y : ComplexSpace (n + k)), 0 < sw →
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight ≤ sw →
      0 ≤ r →
      complexOrdinaryPart y ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      (∀ l : Fin m, j < l → |(flagScales (additiveChartExtension G) y l).re| ≤ r / sw + 1) →
      r - 1 ≤ (flagScales (additiveChartExtension G) y j).re →
      3 / 4 * (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0))) j * r - C₀ ≤
        (outerLeadLog hmodel G y - innerLeadLog G r0 y).re := by
  have hpos : 0 < exponentOfCoordinates m (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) :=
    (inner_retirement_order_local hmodel G hc).2.1
  have hfin : (⟨flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))), flagFirstIndex_lt_of_pos_local hpos⟩ : Fin m) = j :=
    Fin.ext hj.symm
  have hcj : 0 < (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) j := by
    have h := flagFirstIndex_pos_local hpos
    rw [hfin] at h
    exact h
  refine ⟨hcj, ?_⟩
  refine ⟨|Real.log (additiveOuterLeadCoeff hmodel G)| +
    |Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0)))| +
    (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) j +
    ∑ l : Fin m, |(F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) l| + 2 * (D.backgroundBound + 1), ?_⟩
  intro r sw y hsw0 hsw_min hr hy hR hRj
  let Pinit := buildInitialPlan_local
    ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
      (additiveMap_nodes_pos hmodel G)) R'
  have hwplan : additivePrefixSideWeight hmodel X G word Pinit.working ≤
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight :=
    le_max_right _ _
  have hbd : dominanceSideWeight (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0)))
      ⟨flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))), flagFirstIndex_lt_of_pos_local hpos⟩ ≤ sw :=
    ((additivePrefixSideWeight_bounds hmodel X G word Pinit.working (hwplan.trans hsw_min)).2.2.2.2.2
      r0 hc).2
  have hdomsw : dominanceSideWeight (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) j ≤ sw :=
    ratio_dominance_index (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) _ (flagFirstIndex_lt_of_pos_local hpos) j hj.symm sw hbd
  have hdom := ratio_dominance_hdom (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) j hcj 1 one_pos sw
      (by rw [one_smul]; exact hdomsw)
  have hlow : ∀ l : Fin m, l < j → (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) l = 0 := by
    intro l hl
    have hl' : l.val < flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) := by
      rw [← hj]
      exact hl
    exact flagFirstIndex_zero_of_lt_local l.isLt hl'
  have hsum : (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) j * (r - 1) -
      (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) j * r / 4 -
      ∑ l, |(F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) l| ≤
      ∑ l, (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) l *
        (flagScales (additiveChartExtension G) y l).re :=
    ratio_current_weighted_sum_lower (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0)))
      (fun l => (flagScales (additiveChartExtension G) y l).re) j r sw hsw0 hr hlow hcj hRj hR hdom
  have hre : (outerLeadLog hmodel G y - innerLeadLog G r0 y).re =
      (Real.log (additiveOuterLeadCoeff hmodel G) -
        Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0)))) +
      ∑ v : Fin m, (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) v *
        (flagScales (additiveChartExtension G) y v).re +
      ((additiveChartExtension G).background (complexOrdinaryPart y)
        (additiveOuterLeadNode hmodel G)).re -
      ((additiveChartExtension G).background (complexOrdinaryPart y)
        (primaryLead (G.primary r0))).re := by
    unfold outerLeadLog innerLeadLog nodeScaleLog
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_sum,
      Complex.re_ofReal_mul, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  have hy4 : complexOrdinaryPart y ∈ Metric.ball (complexify b) (4 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hy
  have hyT : complexOrdinaryPart y ∈ additiveOrdTarget X G :=
    ball_four_additiveOrdRadius_subset X G hy4
  have hbgI : |((additiveChartExtension G).background (complexOrdinaryPart y)
      (additiveOuterLeadNode hmodel G)).re| ≤ D.backgroundBound + 1 :=
    (Complex.abs_re_le_norm _).trans (hyT.2.1 (additiveOuterLeadNode hmodel G)).le
  have hbgL : |((additiveChartExtension G).background (complexOrdinaryPart y)
      (primaryLead (G.primary r0))).re| ≤ D.backgroundBound + 1 :=
    (Complex.abs_re_le_norm _).trans (hyT.2.1 (primaryLead (G.primary r0))).le
  rw [hre]
  linarith [hsum, (abs_le.mp hbgI).1, (abs_le.mp hbgL).2,
    neg_abs_le (Real.log (additiveOuterLeadCoeff hmodel G)),
    le_abs_self (Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))))]

end Hilbert16.AdditiveA
