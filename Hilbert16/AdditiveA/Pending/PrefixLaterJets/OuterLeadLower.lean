import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LaterBall
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P2Case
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
/-! # The outer lead logarithm at its own fringe -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Dominance: a positive multiple of a vector, whose dominance weight at a positive entry `j` is at most
`sw`, has `4 Σ_{l ≠ j} |c_l| ≤ sw c_j`. -/
private theorem outer_dominance_hdom (c : Fin m → ℝ) (j : Fin m) (hcj : 0 < c j)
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
private theorem outer_current_weighted_sum_lower (ν R : Fin m → ℝ) (j : Fin m) (r sw : ℝ)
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
private theorem outer_dominance_index (ν : Fin m → ℝ) (a : ℕ) (ha : a < m) (j : Fin m)
    (hj : a = j.val) (w : ℝ) (h : dominanceSideWeight ν ⟨a, ha⟩ ≤ w) :
    dominanceSideWeight ν j ≤ w := by
  obtain ⟨jv, hjv⟩ := j
  subst hj
  exact h

/-- At the band `j = σ(i)` of the outer leading row, at a point of the ordinary ball whose own real part is at least
`r - 1` and whose later real parts are at most `r / sw + 1` in modulus, for a side weight `sw` above the plan's,
`Re outerLeadLog ≥ (3/4) c_{i,j} r - C₀` with `c_{i,j} = F.coefficient i j > 0`.

Proof sketch: as `innerLeadLog_re_lower` (`InnerLeadLower.lean`) with the outer leading row `i = additiveOuterLeadNode`,
`outerLeadLog` (`PrefixShifts.lean:2252`) and the slot `h_Q` (exponent `(1/d) c_i`, first index `σ(i)`:
`flagFirstIndex_slotHQ`, `P2Case.lean`); the dominance from `additivePrefixSideWeight_bounds … .2.1 (slotHQ m)`
(`PrefixValues.lean:98`), then `current_weighted_sum_lower` (`LaterBall.lean:54`, private) and the bounded
background on the closed ball of radius `3/2` times the ordinary radius. Source: `02-flags.tex:581–634`;
`06-additive.tex:1400–1420`. -/
theorem outerLeadLog_re_lower (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b)
    (j : Fin m) (hj : j.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :
    0 < F.coefficient (additiveOuterLeadNode hmodel G) j ∧
    ∃ C₀ : ℝ, ∀ (r sw : ℝ) (y : ComplexSpace (n + k)), 0 < sw →
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight ≤ sw →
      0 ≤ r →
      complexOrdinaryPart y ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      (∀ l : Fin m, j < l → |(flagScales (additiveChartExtension G) y l).re| ≤ r / sw + 1) →
      r - 1 ≤ (flagScales (additiveChartExtension G) y j).re →
      3 / 4 * F.coefficient (additiveOuterLeadNode hmodel G) j * r - C₀ ≤ (outerLeadLog hmodel G y).re := by
  have hpos := (outerLead_coeff_pos_local hmodel G).1
  have hfin : (⟨flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)),
      flagFirstIndex_lt_of_pos_local hpos⟩ : Fin m) = j :=
    Fin.ext hj.symm
  have hcj : 0 < F.coefficient (additiveOuterLeadNode hmodel G) j := by
    have h := flagFirstIndex_pos_local hpos
    rw [hfin] at h
    exact h
  have hlow : ∀ l : Fin m, l < j → F.coefficient (additiveOuterLeadNode hmodel G) l = 0 := by
    intro l hl
    have hl' : l.val < flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
      rw [← hj]
      exact hl
    exact flagFirstIndex_zero_of_lt_local l.isLt hl'
  have hexp : (additiveGeomPresentation hmodel X G).exponent (slotHQ m) =
      (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) := by
    show additiveGeomExponent hmodel X G (slotHQ m) = _
    unfold additiveGeomExponent
    rw [dif_pos (show (slotHQ m).val < 5 by simp [slotHQ])]
    simp only [slotHQ, additiveGeomScalarExp]
  have hdenom : 0 < (1 / (X.denominator : ℝ)) :=
    one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos)
  have hfinidx : flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent (slotHQ m)) =
      j.val :=
    (flagFirstIndex_slotHQ hmodel X G).trans hj.symm
  refine ⟨hcj, F.coefficient (additiveOuterLeadNode hmodel G) j +
    ∑ l, |F.coefficient (additiveOuterLeadNode hmodel G) l| +
    |Real.log (additiveOuterLeadCoeff hmodel G)| + (D.backgroundBound + 1), ?_⟩
  intro r sw y hsw0 hsw_min hr hy hR hRj
  let Pinit := buildInitialPlan_local
    ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
      (additiveMap_nodes_pos hmodel G)) R'
  have hwplan : additivePrefixSideWeight hmodel X G word Pinit.working ≤
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight :=
    le_max_right _ _
  have hbd : dominanceSideWeight ((additiveGeomPresentation hmodel X G).exponent (slotHQ m))
      ⟨flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent (slotHQ m)),
        flagFirstIndex_lt_of_pos_local ((additiveGeomPresentation hmodel X G).exponent_positive (slotHQ m))⟩
      ≤ sw :=
    (additivePrefixSideWeight_bounds hmodel X G word Pinit.working (hwplan.trans hsw_min)).2.1 (slotHQ m)
  have hdomsw : dominanceSideWeight ((additiveGeomPresentation hmodel X G).exponent (slotHQ m)) j ≤ sw :=
    outer_dominance_index _ _ _ j hfinidx sw hbd
  rw [hexp] at hdomsw
  have hdom := outer_dominance_hdom (F.coefficient (additiveOuterLeadNode hmodel G)) j hcj
    (1 / (X.denominator : ℝ)) hdenom sw hdomsw
  have hsum : F.coefficient (additiveOuterLeadNode hmodel G) j * (r - 1) -
      F.coefficient (additiveOuterLeadNode hmodel G) j * r / 4 -
      ∑ l, |F.coefficient (additiveOuterLeadNode hmodel G) l| ≤
      ∑ l, F.coefficient (additiveOuterLeadNode hmodel G) l *
        (flagScales (additiveChartExtension G) y l).re :=
    outer_current_weighted_sum_lower (F.coefficient (additiveOuterLeadNode hmodel G))
      (fun l => (flagScales (additiveChartExtension G) y l).re) j r sw hsw0 hr hlow hcj hRj hR hdom
  have hy4 : complexOrdinaryPart y ∈ Metric.ball (complexify b) (4 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hy
  have hyT : complexOrdinaryPart y ∈ additiveOrdTarget X G :=
    ball_four_additiveOrdRadius_subset X G hy4
  have hbgb : |((additiveChartExtension G).background (complexOrdinaryPart y)
      (additiveOuterLeadNode hmodel G)).re| ≤ D.backgroundBound + 1 :=
    (Complex.abs_re_le_norm _).trans (hyT.2.1 (additiveOuterLeadNode hmodel G)).le
  have hre : (outerLeadLog hmodel G y).re = Real.log (additiveOuterLeadCoeff hmodel G) +
      ∑ v : Fin m, F.coefficient (additiveOuterLeadNode hmodel G) v *
        (flagScales (additiveChartExtension G) y v).re +
      ((additiveChartExtension G).background (complexOrdinaryPart y)
        (additiveOuterLeadNode hmodel G)).re := by
    unfold outerLeadLog nodeScaleLog
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul, add_assoc]
  rw [hre]
  linarith [hsum, (abs_le.mp hbgb).1, neg_abs_le (Real.log (additiveOuterLeadCoeff hmodel G))]

end Hilbert16.AdditiveA
