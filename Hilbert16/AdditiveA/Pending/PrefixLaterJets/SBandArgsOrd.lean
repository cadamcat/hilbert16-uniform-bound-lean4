import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeLifted
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.InnerArgSmall
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LiftedArgs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.OrdLiftedArgs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.OuterLeadLower
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixBallDefs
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
/-! # The small arguments of an ordinary inner clock on the fringe of the band `s` -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private lemma norm_one_div_one_add_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) : ‖1 / (1 + z)‖ ≤ 2 := by
  have h2 : (1 : ℝ) - ‖z‖ ≤ ‖1 + z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-z)
    rw [norm_neg, sub_neg_eq_add, norm_one] at h
    exact h
  have hpos : 0 < ‖1 + z‖ := by linarith
  rw [norm_div, norm_one, div_le_iff₀ hpos]
  linarith

private lemma norm_log_one_add_sub_le {θ θ' : ℂ} (hθ : ‖θ‖ ≤ 1 / 8) (hθ' : ‖θ'‖ ≤ 1 / 8) :
    ‖Complex.log (1 + θ) - Complex.log (1 + θ')‖ ≤ 2 * ‖θ - θ'‖ := by
  have hs : Convex ℝ (Metric.closedBall (0 : ℂ) (1 / 8)) := convex_closedBall _ _
  have hd : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 8),
      HasDerivWithinAt (fun z : ℂ => Complex.log (1 + z)) (1 / (1 + z))
        (Metric.closedBall (0 : ℂ) (1 / 8)) z := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 / 8 := mem_closedBall_zero_iff.mp hz
    have hslit : (1 + z) ∈ Complex.slitPlane := slitPlane_one_add_of_norm_lt_half (by linarith)
    have h1 : HasDerivAt (fun z : ℂ => 1 + z) 1 z := (hasDerivAt_id' z).const_add 1
    exact (h1.clog hslit).hasDerivWithinAt
  have hb : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 8), ‖1 / (1 + z)‖ ≤ 2 := fun z hz =>
    norm_one_div_one_add_le (mem_closedBall_zero_iff.mp hz)
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hs
    (mem_closedBall_zero_iff.mpr hθ') (mem_closedBall_zero_iff.mpr hθ)

private lemma sBand_norm_log_one_add_le {z : ℂ} (hz : ‖z‖ ≤ 3 / 32) :
    ‖Complex.log (1 + z)‖ ≤ 5 := by
  have hz8 : ‖z‖ ≤ 1 / 8 := hz.trans (by norm_num)
  have h := norm_log_one_add_sub_le hz8 (θ' := 0) (by norm_num)
  rw [add_zero, Complex.log_one, sub_zero, sub_zero] at h
  have : 2 * ‖z‖ ≤ 5 := by linarith
  exact h.trans this

private lemma complex_div_nat_re (z : ℂ) (d : ℕ) :
    (z / (d : ℂ)).re = z.re / (d : ℝ) := by
  rw [← Complex.ofReal_natCast d, Complex.div_ofReal_re]

private lemma poly_exp_neg_decay (α r : ℝ) (hα : 0 < α) (hr : 2 ≤ r) :
    (2 + r) ^ 2 * Real.exp (-(α * r)) ≤ 108 / (α ^ 3 * r) := by
  have hr0 : 0 ≤ r := by linarith
  have hαr0 : 0 ≤ α * r := mul_nonneg hα.le hr0
  have hfact := Real.pow_div_factorial_le_exp (α * r) hαr0 3
  have h3fact : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [h3fact] at hfact
  have h1 : (α * r) ^ 3 * Real.exp (-(α * r)) ≤ 6 := by
    have h2 := mul_le_mul_of_nonneg_right hfact (Real.exp_pos (-(α * r))).le
    rw [← Real.exp_add, add_neg_cancel (α * r), Real.exp_zero] at h2
    have h3 : (α * r) ^ 3 * Real.exp (-(α * r)) = ((α * r) ^ 3 / 6) * Real.exp (-(α * r)) * 6 := by ring
    rw [h3]
    linarith
  rw [mul_pow, mul_assoc] at h1
  have hα3_pos : 0 < α ^ 3 := pow_pos hα 3
  have h3 : r ^ 3 * Real.exp (-(α * r)) ≤ 6 / α ^ 3 := by
    rw [mul_comm] at h1
    exact (le_div_iff₀ hα3_pos).mpr h1
  have hr_pos : 0 < r := by linarith
  have hr3_pos : 0 < r ^ 3 := pow_pos hr_pos 3
  have h4 : Real.exp (-(α * r)) ≤ 6 / (α ^ 3 * r ^ 3) := by
    have hdiv : Real.exp (-(α * r)) ≤ (6 / α ^ 3) / r ^ 3 := by
      rw [mul_comm] at h3
      exact (le_div_iff₀ hr3_pos).mpr h3
    have heq : (6 / α ^ 3) / r ^ 3 = 6 / (α ^ 3 * r ^ 3) := by ring
    rwa [heq] at hdiv
  have h6 : (2 + r) ^ 2 ≤ 4 * r ^ 2 := by
    have : 2 + r ≤ 2 * r := by linarith
    have hpos : 0 ≤ 2 + r := by linarith
    nlinarith
  have h7 : (2 + r) ^ 2 * Real.exp (-(α * r)) ≤ (4 * r ^ 2) * (6 / (α ^ 3 * r ^ 3)) :=
    mul_le_mul h6 h4 (Real.exp_pos _).le (mul_nonneg (by norm_num) (sq_nonneg r))
  have h8 : (4 * r ^ 2) * (6 / (α ^ 3 * r ^ 3)) = 24 / (α ^ 3 * r) := by
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    field_simp
    ring
  rw [h8] at h7
  have h24_108 : (24 : ℝ) / (α ^ 3 * r) ≤ 108 / (α ^ 3 * r) := by
    have : 0 < α ^ 3 * r := mul_pos hα3_pos hr_pos
    exact div_le_div_of_nonneg_right (by norm_num) this.le
  exact h7.trans h24_108

private lemma chargePower_neg_one_eq (d : ℕ) {q : ℂ} (hq : q ≠ 0) :
    chargePower d (-1) q = Complex.exp (-Complex.log q / (d : ℂ)) := by
  unfold chargePower
  rw [Complex.cpow_def_of_ne_zero hq]
  congr 1
  push_cast
  ring

/-- For an ordinary inner clock, at the band `j = s = σ(i)`: at inputs with the fringe estimates of the band (later real parts at
most `r/sw + 1`, own real part within `1` of `r`, scales from `j` on of modulus at most `(2 + r)²`) and geometric point in the middle
room, the lifted logarithm `Λ` of the outer clock has real part at least `(3/4) F_{ij} r − C`, at most `C (2 + r)` and modulus at most
`C (2 + r)²`, and beyond a threshold `Mz` of `r` the small arguments at the geometric point lie in the ball of radius `X.radius / 2`.

Proof sketch: `Λ = outerLeadLog + log (1 + Θ_Q)` with `‖Θ_Q‖ ≤ 3/32` on the middle room, so `‖log (1 + Θ_Q)‖ ≤ 1/8`;
`outerLeadLog = log A₀ + bg_i + Σ_{v ≥ j} F_{iv} Z_v` (`F_i` vanishes before `s = j`), backgrounds bounded on the closed `3/2` ball:
the modulus bound from `‖Z_v‖ ≤ (2 + r)²`, the upper real bound from `|Re Z_l| ≤ r + 1` for `l ≥ j` (`r/sw ≤ r`: the side weight is
at least `16`, `additivePrefixSideWeight_bounds`); the lower bound by `outerLeadLog_re_lower` (`OuterLeadLower.lean`). Small arguments:
`additiveSmallArgs_geomPoint_lifted_ordinary` (`OrdLiftedArgs.lean`) gives `chargeLiftedArguments d q Λ` with `q = q_ord` in the inner
room and bounded on the closed ball (`ordinary_clock0_mem_innerRoom_on_geomOrd`, compactness), so `|log q| ≤ C`; components `0`–`3` are
at most `C (2 + r)² e^{-Re Λ/d}`, below `X.radius / 2` for `r ≥ Mz`; component `4` by `norm_chargePower_neg_log_lt`
(`InnerArgSmall.lean`). Source: `06-additive.tex:1316–1335,1385–1400`. -/
theorem additive_sBand_smallArgs_ordinary (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v) (sign : Bool)
    (j : Fin m) (hj : j.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :
    ∃ Mz CΛ : ℝ, 0 ≤ CΛ ∧ ∀ (r sw : ℝ) (y : ComplexSpace (n + k)), 0 < sw →
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight ≤ sw →
      0 ≤ r →
      complexOrdinaryPart y ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      additiveGeomPoint hmodel X G y ∈ additiveGeomMidRoom hmodel X G →
      (∀ l : Fin m, j < l → |(flagScales (additiveChartExtension G) y l).re| ≤ r / sw + 1) →
      r - 1 ≤ (flagScales (additiveChartExtension G) y j).re →
      (flagScales (additiveChartExtension G) y j).re ≤ r + 1 →
      (∀ u : Fin m, j ≤ u → ‖flagScales (additiveChartExtension G) y u‖ ≤ (2 + r) ^ 2) →
      3 / 4 * F.coefficient (additiveOuterLeadNode hmodel G) j * r - CΛ ≤ (outerLiftedLog hmodel X G y).re ∧
      (outerLiftedLog hmodel X G y).re ≤ CΛ * (2 + r) ∧
      ‖outerLiftedLog hmodel X G y‖ ≤ CΛ * (2 + r) ^ 2 ∧
      (Mz ≤ r → ‖additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G y)‖ < X.radius / 2) := by
  obtain ⟨hcj, C₀, hlower⟩ := outerLeadLog_re_lower hmodel X G word R' j hj
  set i := additiveOuterLeadNode hmodel G
  let Sc : ℝ := ∑ v : Fin m, |F.coefficient i v|
  let C_up : ℝ := |Real.log (additiveOuterLeadCoeff hmodel G)| + D.backgroundBound + 6 + Sc
  let CΛ : ℝ := max (C₀ + 5) (max C_up 0)
  have hCΛ0 : 0 ≤ CΛ := le_trans (le_max_right C_up 0) (le_max_right (C₀ + 5) _)
  have hd : 0 < X.denominator := X.denominator_pos
  have hd_real : 0 < (X.denominator : ℝ) := Nat.cast_pos.mpr hd
  let α := 3 / (4 * (X.denominator : ℝ)) * F.coefficient i j
  have hα : 0 < α := by
    have : 0 < 3 / (4 * (X.denominator : ℝ)) := div_pos (by norm_num) (mul_pos (by norm_num) hd_real)
    exact mul_pos this hcj
  let Mq : ℝ := |(clockOrdinaryPart_local (G.clockExpression 0)) b| + 1
  let Cq : ℝ := Real.log (max Mq 1) + 4
  have hCq0 : 0 ≤ Cq := by
    have : 0 ≤ Real.log (max Mq 1) := Real.log_nonneg (le_max_right Mq 1)
    linarith
  let K₀ : ℝ := Real.exp ((Cq + CΛ) / (X.denominator : ℝ))
  have hK0_pos : 0 < K₀ := Real.exp_pos _
  let K₁ : ℝ := K₀ * (CΛ + Cq + 1)
  have hK1_pos : 0 < K₁ := mul_pos hK0_pos (by linarith [hCΛ0, hCq0])
  have hrad0 : 0 < X.radius / 2 := half_pos X.radius_positive
  let Mz : ℝ := max 2 ((108 * K₁ / α ^ 3) / (X.radius / 2) + 1)
  refine ⟨Mz, CΛ, hCΛ0, ?_⟩
  intro r sw y hsw0 hsw_min hr0 hy_ball hy_room hR_later hR_j_low hR_j_up hR_scales
  have houter_re := hlower r sw y hsw0 hsw_min hr0 hy_ball hR_later hR_j_low
  have hθQ : ‖additiveThetaQ hmodel G (additiveGeomPoint hmodel X G y)‖ ≤ 3 / 32 := hy_room.2.1
  have hlogθQ : ‖Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G y))‖ ≤ 5 :=
    sBand_norm_log_one_add_le hθQ
  have hlog_re_ge : -5 ≤ (Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G y))).re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm _).trans hlogθQ)).1
    linarith
  have hLift_re : (outerLiftedLog hmodel X G y).re =
      (outerLeadLog hmodel G y).re +
        (Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G y))).re := by
    unfold outerLiftedLog
    exact Complex.add_re _ _
  have hgoal1 : 3 / 4 * F.coefficient i j * r - CΛ ≤ (outerLiftedLog hmodel X G y).re := by
    rw [hLift_re]
    have hCΛ_ge : C₀ + 5 ≤ CΛ := le_max_left _ _
    linarith
  have hy4 : complexOrdinaryPart y ∈ Metric.ball (complexify b) (4 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hy_ball
  have hyT : complexOrdinaryPart y ∈ additiveOrdTarget X G :=
    ball_four_additiveOrdRadius_subset X G hy4
  have hbg : ‖(additiveChartExtension G).background (complexOrdinaryPart y) i‖ <
      D.backgroundBound + 1 := hyT.2.1 i
  have hbg_re : ((additiveChartExtension G).background (complexOrdinaryPart y) i).re ≤
      D.backgroundBound + 1 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hbg.le)
  let Pinit := buildInitialPlan_local
    ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
      (additiveMap_nodes_pos hmodel G)) R'
  have hwplan : additivePrefixSideWeight hmodel X G word Pinit.working ≤
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight :=
    le_max_right _ _
  have hsw16 : 16 ≤ sw :=
    (additivePrefixSideWeight_bounds hmodel X G word Pinit.working (hwplan.trans hsw_min)).1
  have hr_sw : r / sw ≤ r := by
    have : 1 ≤ sw := by linarith
    exact div_le_self hr0 this
  have hlow : ∀ l : Fin m, l < j → F.coefficient i l = 0 := by
    intro l hl
    have hl' : l.val < flagFirstIndex (F.coefficient i) := by
      rw [← hj]
      exact hl
    exact flagFirstIndex_zero_of_lt_local l.isLt hl'
  have hsum_re : ∑ v : Fin m, F.coefficient i v * (flagScales (additiveChartExtension G) y v).re ≤
      Sc * (2 + r) := by
    have hterm : ∀ v : Fin m, F.coefficient i v * (flagScales (additiveChartExtension G) y v).re ≤
        |F.coefficient i v| * (2 + r) := by
      intro v
      rcases lt_trichotomy v j with hlt | heq | hgt
      · rw [hlow v hlt]
        simp only [zero_mul, abs_zero]
        linarith
      · subst heq
        have h1 : (flagScales (additiveChartExtension G) y v).re ≤ 2 + r := by linarith
        rw [abs_of_nonneg hcj.le]
        exact mul_le_mul_of_nonneg_left h1 hcj.le
      · have h1 := hR_later v hgt
        have h2 : |(flagScales (additiveChartExtension G) y v).re| ≤ 2 + r := by linarith
        have h3 : (flagScales (additiveChartExtension G) y v).re ≤ |(flagScales (additiveChartExtension G) y v).re| :=
          le_abs_self _
        have h4 : (flagScales (additiveChartExtension G) y v).re ≤ 2 + r := h3.trans h2
        rcases le_or_gt 0 (F.coefficient i v) with hpos | hneg
        · rw [abs_of_nonneg hpos]
          exact mul_le_mul_of_nonneg_left h4 hpos
        · have : F.coefficient i v * (flagScales (additiveChartExtension G) y v).re ≤
              |F.coefficient i v| * (2 + r) := by
            have h5 : -(2 + r) ≤ (flagScales (additiveChartExtension G) y v).re := by linarith [(abs_le.mp h2).1]
            have h6 : 0 ≤ -F.coefficient i v := by linarith
            have h7 := mul_le_mul_of_nonneg_left h5 h6
            have h8 : |F.coefficient i v| = -F.coefficient i v := abs_of_nonpos hneg.le
            rw [h8]
            linarith
          exact this
    have htri : ∑ v : Fin m, F.coefficient i v * (flagScales (additiveChartExtension G) y v).re ≤
        ∑ v : Fin m, |F.coefficient i v| * (2 + r) := Finset.sum_le_sum (fun v _ => hterm v)
    rw [← Finset.sum_mul] at htri
    exact htri
  have hre_OL : (outerLeadLog hmodel G y).re =
      Real.log (additiveOuterLeadCoeff hmodel G) +
        ∑ v : Fin m, F.coefficient i v * (flagScales (additiveChartExtension G) y v).re +
        ((additiveChartExtension G).background (complexOrdinaryPart y) i).re := by
    unfold outerLeadLog nodeScaleLog
    simp only [Complex.add_re, Complex.ofReal_re]
    have hsum_re_eq : (∑ v : Fin m, (F.coefficient i v : ℂ) * flagScales (additiveChartExtension G) y v).re =
        ∑ v : Fin m, F.coefficient i v * (flagScales (additiveChartExtension G) y v).re := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro v _
      exact Complex.re_ofReal_mul (F.coefficient i v) _
    rw [hsum_re_eq]
    ring
  have hB0 : 0 ≤ |Real.log (additiveOuterLeadCoeff hmodel G)| + D.backgroundBound + 6 := by
    linarith [abs_nonneg (Real.log (additiveOuterLeadCoeff hmodel G)), D.backgroundBound_positive]
  have hB_le : |Real.log (additiveOuterLeadCoeff hmodel G)| + D.backgroundBound + 6 ≤
      (|Real.log (additiveOuterLeadCoeff hmodel G)| + D.backgroundBound + 6) * (2 + r) := by
    calc |Real.log (additiveOuterLeadCoeff hmodel G)| + D.backgroundBound + 6
      _ = (|Real.log (additiveOuterLeadCoeff hmodel G)| + D.backgroundBound + 6) * 1 := by ring
      _ ≤ (|Real.log (additiveOuterLeadCoeff hmodel G)| + D.backgroundBound + 6) * (2 + r) :=
        mul_le_mul_of_nonneg_left (by linarith) hB0
  have hgoal2 : (outerLiftedLog hmodel X G y).re ≤ CΛ * (2 + r) := by
    rw [hLift_re]
    have h1 : (outerLeadLog hmodel G y).re +
        (Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G y))).re ≤
        C_up * (2 + r) := by
      rw [hre_OL]
      have h2 : Real.log (additiveOuterLeadCoeff hmodel G) +
          ((additiveChartExtension G).background (complexOrdinaryPart y) i).re +
          (Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G y))).re ≤
          |Real.log (additiveOuterLeadCoeff hmodel G)| + (D.backgroundBound + 1) + 5 := by
        have hlog_re : (Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G y))).re ≤ 5 :=
          (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hlogθQ)
        linarith [le_abs_self (Real.log (additiveOuterLeadCoeff hmodel G))]
      have h3 : |Real.log (additiveOuterLeadCoeff hmodel G)| + (D.backgroundBound + 1) + 5 ≤
          (|Real.log (additiveOuterLeadCoeff hmodel G)| + D.backgroundBound + 6) * (2 + r) := by
        linarith [hB_le]
      have h4 : C_up * (2 + r) =
          (|Real.log (additiveOuterLeadCoeff hmodel G)| + D.backgroundBound + 6) * (2 + r) + Sc * (2 + r) := by
        dsimp [C_up]; ring
      rw [h4]
      linarith [hsum_re]
    have hC_up_le : C_up * (2 + r) ≤ CΛ * (2 + r) := by
      have : C_up ≤ CΛ := le_trans (le_max_left C_up 0) (le_max_right (C₀ + 5) (max C_up 0))
      exact mul_le_mul_of_nonneg_right this (by linarith)
    exact h1.trans hC_up_le
  have hsum_norm : ‖∑ v : Fin m, (F.coefficient i v : ℂ) * flagScales (additiveChartExtension G) y v‖ ≤
      Sc * (2 + r) ^ 2 := by
    have hterm : ∀ v : Fin m, ‖(F.coefficient i v : ℂ) * flagScales (additiveChartExtension G) y v‖ ≤
        |F.coefficient i v| * (2 + r) ^ 2 := by
      intro v
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rcases lt_or_ge v j with hlt | hge
      · rw [hlow v hlt]
        simp only [abs_zero, zero_mul, le_rfl]
      · exact mul_le_mul_of_nonneg_left (hR_scales v hge) (abs_nonneg _)
    have htri := norm_sum_le Finset.univ (fun v => (F.coefficient i v : ℂ) * flagScales (additiveChartExtension G) y v)
    have hle : ∑ v : Fin m, ‖(F.coefficient i v : ℂ) * flagScales (additiveChartExtension G) y v‖ ≤
        ∑ v : Fin m, |F.coefficient i v| * (2 + r) ^ 2 := Finset.sum_le_sum (fun v _ => hterm v)
    rw [← Finset.sum_mul] at hle
    exact htri.trans hle
  have hLift_eq : outerLiftedLog hmodel X G y =
      (Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
        (additiveChartExtension G).background (complexOrdinaryPart y) i +
        (∑ v : Fin m, (F.coefficient i v : ℂ) * flagScales (additiveChartExtension G) y v) +
        Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G y)) := by
    unfold outerLiftedLog outerLeadLog nodeScaleLog
    ring
  have hr1_sq : 1 ≤ (2 + r) ^ 2 := by
    have : 2 ≤ 2 + r := by linarith
    have : (2 : ℝ) ^ 2 ≤ (2 + r) ^ 2 := by nlinarith
    linarith
  have hB_le_sq : |Real.log (additiveOuterLeadCoeff hmodel G)| + D.backgroundBound + 6 ≤
      (|Real.log (additiveOuterLeadCoeff hmodel G)| + D.backgroundBound + 6) * (2 + r) ^ 2 := by
    calc |Real.log (additiveOuterLeadCoeff hmodel G)| + D.backgroundBound + 6
      _ = (|Real.log (additiveOuterLeadCoeff hmodel G)| + D.backgroundBound + 6) * 1 := by ring
      _ ≤ (|Real.log (additiveOuterLeadCoeff hmodel G)| + D.backgroundBound + 6) * (2 + r) ^ 2 :=
        mul_le_mul_of_nonneg_left hr1_sq hB0
  have hgoal3 : ‖outerLiftedLog hmodel X G y‖ ≤ CΛ * (2 + r) ^ 2 := by
    have h1 : ‖outerLiftedLog hmodel X G y‖ ≤
        |Real.log (additiveOuterLeadCoeff hmodel G)| +
        ‖(additiveChartExtension G).background (complexOrdinaryPart y) i‖ +
        ‖∑ v : Fin m, (F.coefficient i v : ℂ) * flagScales (additiveChartExtension G) y v‖ +
        ‖Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G y))‖ := by
      rw [hLift_eq]
      have ht1 := norm_add_le ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
        (additiveChartExtension G).background (complexOrdinaryPart y) i +
        (∑ v : Fin m, (F.coefficient i v : ℂ) * flagScales (additiveChartExtension G) y v))
        (Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G y)))
      have ht2 := norm_add_le ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
        (additiveChartExtension G).background (complexOrdinaryPart y) i)
        (∑ v : Fin m, (F.coefficient i v : ℂ) * flagScales (additiveChartExtension G) y v)
      have ht3 := norm_add_le (Real.log (additiveOuterLeadCoeff hmodel G) : ℂ)
        ((additiveChartExtension G).background (complexOrdinaryPart y) i)
      rw [Complex.norm_real, Real.norm_eq_abs] at ht3
      linarith
    have htot : ‖outerLiftedLog hmodel X G y‖ ≤ C_up * (2 + r) ^ 2 := by
      have : ‖outerLiftedLog hmodel X G y‖ ≤
          (|Real.log (additiveOuterLeadCoeff hmodel G)| + D.backgroundBound + 6) + Sc * (2 + r) ^ 2 := by
        linarith [h1, hbg.le, hsum_norm, hlogθQ]
      have hup : (|Real.log (additiveOuterLeadCoeff hmodel G)| + D.backgroundBound + 6) + Sc * (2 + r) ^ 2 ≤
          C_up * (2 + r) ^ 2 := by
        dsimp [C_up]
        linarith [hB_le_sq]
      exact this.trans hup
    have hC_up_le : C_up * (2 + r) ^ 2 ≤ CΛ * (2 + r) ^ 2 := by
      have : C_up ≤ CΛ := le_trans (le_max_left C_up 0) (le_max_right (C₀ + 5) (max C_up 0))
      exact mul_le_mul_of_nonneg_right this (sq_nonneg (2 + r))
    exact htot.trans hC_up_le
  have hgoal4 : Mz ≤ r → ‖additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G y)‖ < X.radius / 2 := by
    intro hr_Mz
    have hr2 : 2 ≤ r := le_trans (le_max_left 2 _) hr_Mz
    have hqv : chartClock0Val G y = chartClock0Ord G (complexOrdinaryPart y) :=
      chartClock0Val_ordinary G hc y
    have hygeom : complexOrdinaryPart y ∈ additiveGeomOrdDomain X G := by
      unfold additiveGeomOrdDomain
      rw [Metric.mem_ball] at hy_ball ⊢
      linarith [additiveOrdRadius_pos X G]
    have hq_in := ordinary_clock0_mem_innerRoom_on_geomOrd X G hc sign hygeom
    have hq_ne : chartClock0Val G y ≠ 0 := by
      intro hzero
      rw [hqv] at hzero
      have hre : X.threshold < (chartClock0Ord G (complexOrdinaryPart y)).re := hq_in.1.1
      rw [hzero] at hre
      simp only [Complex.zero_re] at hre
      linarith [X.threshold_large]
    have hargs_eq := additiveSmallArgs_geomPoint_lifted_ordinary hmodel X G hc y hq_ne
    have hq_norm_lt : ‖chartClock0Val G y‖ < Mq := by
      rw [hqv]
      exact hyT.2.2.1
    have hq_re_gt : 1 < (chartClock0Val G y).re := by
      rw [hqv]
      linarith [X.threshold_large, hq_in.1.1]
    have hq_norm_gt : 1 < ‖chartClock0Val G y‖ :=
      lt_of_lt_of_le hq_re_gt ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have hlog_q_re : (Complex.log (chartClock0Val G y)).re ≤ Cq := by
      rw [Complex.log_re]
      have : Real.log ‖chartClock0Val G y‖ ≤ Real.log (max Mq 1) :=
        Real.log_le_log (by linarith [hq_norm_gt]) (hq_norm_lt.le.trans (le_max_left Mq 1))
      dsimp [Cq]
      linarith
    have hlog_q_norm : ‖Complex.log (chartClock0Val G y)‖ ≤ Cq := by
      have ht := Complex.norm_le_abs_re_add_abs_im (Complex.log (chartClock0Val G y))
      rw [Complex.log_re, Complex.log_im] at ht
      have h1 : |Real.log ‖chartClock0Val G y‖| ≤ Real.log (max Mq 1) := by
        rw [abs_le]
        have hpos : 0 < Real.log ‖chartClock0Val G y‖ := Real.log_pos hq_norm_gt
        have hup : Real.log ‖chartClock0Val G y‖ ≤ Real.log (max Mq 1) :=
          Real.log_le_log (by linarith [hq_norm_gt]) (hq_norm_lt.le.trans (le_max_left Mq 1))
        constructor <;> linarith
      have h2 : |Complex.arg (chartClock0Val G y)| ≤ 4 :=
        (Complex.abs_arg_le_pi _).trans Real.pi_le_four
      dsimp [Cq]
      linarith
    have hdecay := poly_exp_neg_decay α r hα hr2
    have hdecay_mul : K₁ * ((2 + r) ^ 2 * Real.exp (-(α * r))) ≤ (108 * K₁ / α ^ 3) / r := by
      have := mul_le_mul_of_nonneg_left hdecay hK1_pos.le
      have hfield : K₁ * (108 / (α ^ 3 * r)) = (108 * K₁ / α ^ 3) / r := by ring
      rwa [hfield] at this
    have hr_gt_const : (108 * K₁ / α ^ 3) / (X.radius / 2) < r := by
      have : ((108 * K₁ / α ^ 3) / (X.radius / 2) + 1) ≤ r := le_trans (le_max_right 2 _) hr_Mz
      linarith
    have hfinal_lt : (108 * K₁ / α ^ 3) / r < X.radius / 2 := by
      have hr_pos : 0 < r := by linarith
      rwa [div_lt_iff₀ hr_pos, ← div_lt_iff₀' hrad0]
    rw [hargs_eq]
    rw [pi_norm_lt_iff hrad0]
    intro idx
    fin_cases idx
    · -- idx = 0
      change ‖Complex.exp ((Complex.log (chartClock0Val G y) - outerLiftedLog hmodel X G y) / (X.denominator : ℂ))‖ < X.radius / 2
      rw [Complex.norm_exp]
      rw [complex_div_nat_re]
      have hre_sub : ((Complex.log (chartClock0Val G y) - outerLiftedLog hmodel X G y).re) =
          (Complex.log (chartClock0Val G y)).re - (outerLiftedLog hmodel X G y).re := Complex.sub_re _ _
      rw [hre_sub]
      have hdiff_le : ((Complex.log (chartClock0Val G y)).re - (outerLiftedLog hmodel X G y).re) / (X.denominator : ℝ) ≤
          (Cq + CΛ) / (X.denominator : ℝ) - α * r := by
        have h1 : - (outerLiftedLog hmodel X G y).re ≤ CΛ - 3 / 4 * F.coefficient i j * r := by linarith [hgoal1]
        have h2 : (Complex.log (chartClock0Val G y)).re - (outerLiftedLog hmodel X G y).re ≤
            Cq + CΛ - 3 / 4 * F.coefficient i j * r := by linarith [hlog_q_re]
        have h3 : (Cq + CΛ - 3 / 4 * F.coefficient i j * r) / (X.denominator : ℝ) =
            (Cq + CΛ) / (X.denominator : ℝ) - α * r := by
          dsimp [α]
          ring
        rw [← h3]
        exact div_le_div_of_nonneg_right h2 hd_real.le
      have hexp_le : Real.exp (((Complex.log (chartClock0Val G y)).re - (outerLiftedLog hmodel X G y).re) / (X.denominator : ℝ)) ≤
          K₀ * Real.exp (-(α * r)) := by
        have h1 : Real.exp (((Complex.log (chartClock0Val G y)).re - (outerLiftedLog hmodel X G y).re) / (X.denominator : ℝ)) ≤
            Real.exp ((Cq + CΛ) / (X.denominator : ℝ) - α * r) := Real.exp_le_exp.mpr hdiff_le
        have h2 : Real.exp ((Cq + CΛ) / (X.denominator : ℝ) - α * r) = K₀ * Real.exp (-(α * r)) := by
          dsimp [K₀]
          rw [sub_eq_add_neg, Real.exp_add]
        rwa [h2] at h1
      have hfactor : K₀ ≤ K₁ := by
        dsimp [K₁]
        calc K₀ = K₀ * 1 := (mul_one _).symm
          _ ≤ K₀ * (CΛ + Cq + 1) := mul_le_mul_of_nonneg_left (by linarith [hCΛ0, hCq0]) hK0_pos.le
      have hbound_k : K₀ * Real.exp (-(α * r)) ≤ K₁ * ((2 + r) ^ 2 * Real.exp (-(α * r))) := by
        have : K₀ * Real.exp (-(α * r)) ≤ K₁ * Real.exp (-(α * r)) :=
          mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le
        have h1 : Real.exp (-(α * r)) ≤ (2 + r) ^ 2 * Real.exp (-(α * r)) := by
          calc Real.exp (-(α * r)) = 1 * Real.exp (-(α * r)) := (one_mul _).symm
            _ ≤ (2 + r) ^ 2 * Real.exp (-(α * r)) := mul_le_mul_of_nonneg_right hr1_sq (Real.exp_pos _).le
        have h2 : K₁ * Real.exp (-(α * r)) ≤ K₁ * ((2 + r) ^ 2 * Real.exp (-(α * r))) :=
          mul_le_mul_of_nonneg_left h1 hK1_pos.le
        linarith
      exact hexp_le.trans_lt (hbound_k.trans_lt (hdecay_mul.trans_lt hfinal_lt))
    · -- idx = 1
      change ‖Complex.exp ((Complex.log (chartClock0Val G y) - outerLiftedLog hmodel X G y) / (X.denominator : ℂ)) *
          (outerLiftedLog hmodel X G y - Complex.log (chartClock0Val G y))‖ < X.radius / 2
      rw [norm_mul, Complex.norm_exp]
      rw [complex_div_nat_re]
      have hre_sub : ((Complex.log (chartClock0Val G y) - outerLiftedLog hmodel X G y).re) =
          (Complex.log (chartClock0Val G y)).re - (outerLiftedLog hmodel X G y).re := Complex.sub_re _ _
      rw [hre_sub]
      have hdiff_le : ((Complex.log (chartClock0Val G y)).re - (outerLiftedLog hmodel X G y).re) / (X.denominator : ℝ) ≤
          (Cq + CΛ) / (X.denominator : ℝ) - α * r := by
        have h1 : - (outerLiftedLog hmodel X G y).re ≤ CΛ - 3 / 4 * F.coefficient i j * r := by linarith [hgoal1]
        have h2 : (Complex.log (chartClock0Val G y)).re - (outerLiftedLog hmodel X G y).re ≤
            Cq + CΛ - 3 / 4 * F.coefficient i j * r := by linarith [hlog_q_re]
        have h3 : (Cq + CΛ - 3 / 4 * F.coefficient i j * r) / (X.denominator : ℝ) =
            (Cq + CΛ) / (X.denominator : ℝ) - α * r := by dsimp [α]; ring
        rw [← h3]
        exact div_le_div_of_nonneg_right h2 hd_real.le
      have hexp_le : Real.exp (((Complex.log (chartClock0Val G y)).re - (outerLiftedLog hmodel X G y).re) / (X.denominator : ℝ)) ≤
          K₀ * Real.exp (-(α * r)) := by
        have h1 : Real.exp (((Complex.log (chartClock0Val G y)).re - (outerLiftedLog hmodel X G y).re) / (X.denominator : ℝ)) ≤
            Real.exp ((Cq + CΛ) / (X.denominator : ℝ) - α * r) := Real.exp_le_exp.mpr hdiff_le
        have h2 : Real.exp ((Cq + CΛ) / (X.denominator : ℝ) - α * r) = K₀ * Real.exp (-(α * r)) := by
          dsimp [K₀]
          rw [sub_eq_add_neg, Real.exp_add]
        rwa [h2] at h1
      have hsub_norm : ‖outerLiftedLog hmodel X G y - Complex.log (chartClock0Val G y)‖ ≤
          (CΛ + Cq) * (2 + r) ^ 2 := by
        have := norm_sub_le (outerLiftedLog hmodel X G y) (Complex.log (chartClock0Val G y))
        have : Cq ≤ Cq * (2 + r) ^ 2 := by
          calc Cq = Cq * 1 := (mul_one _).symm
            _ ≤ Cq * (2 + r) ^ 2 := mul_le_mul_of_nonneg_left hr1_sq hCq0
        have : CΛ * (2 + r) ^ 2 + Cq * (2 + r) ^ 2 = (CΛ + Cq) * (2 + r) ^ 2 := by ring
        linarith [hgoal3, hlog_q_norm]
      have hprod_le : Real.exp (((Complex.log (chartClock0Val G y) - outerLiftedLog hmodel X G y).re) / (X.denominator : ℝ)) *
          ‖outerLiftedLog hmodel X G y - Complex.log (chartClock0Val G y)‖ ≤
          K₁ * ((2 + r) ^ 2 * Real.exp (-(α * r))) := by
        have hmul := mul_le_mul hexp_le hsub_norm (norm_nonneg _) (mul_nonneg hK0_pos.le (Real.exp_pos _).le)
        have heq : (K₀ * Real.exp (-(α * r))) * ((CΛ + Cq) * (2 + r) ^ 2) =
            (K₀ * (CΛ + Cq)) * ((2 + r) ^ 2 * Real.exp (-(α * r))) := by ring
        rw [heq] at hmul
        have hleK1 : K₀ * (CΛ + Cq) ≤ K₁ := by
          dsimp [K₁]
          exact mul_le_mul_of_nonneg_left (by linarith) hK0_pos.le
        have hnonneg : 0 ≤ (2 + r) ^ 2 * Real.exp (-(α * r)) := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
        exact hmul.trans (mul_le_mul_of_nonneg_right hleK1 hnonneg)
      exact hprod_le.trans_lt (hdecay_mul.trans_lt hfinal_lt)
    · -- idx = 2
      change ‖Complex.exp (-outerLiftedLog hmodel X G y / (X.denominator : ℂ)) * outerLiftedLog hmodel X G y‖ < X.radius / 2
      rw [norm_mul, Complex.norm_exp]
      rw [complex_div_nat_re]
      have hre_neg : (-outerLiftedLog hmodel X G y).re = - (outerLiftedLog hmodel X G y).re := Complex.neg_re _
      rw [hre_neg]
      have hdiff_le : - (outerLiftedLog hmodel X G y).re / (X.denominator : ℝ) ≤
          (Cq + CΛ) / (X.denominator : ℝ) - α * r := by
        have h1 : - (outerLiftedLog hmodel X G y).re ≤ CΛ - 3 / 4 * F.coefficient i j * r := by linarith [hgoal1]
        have h2 : - (outerLiftedLog hmodel X G y).re ≤ Cq + CΛ - 3 / 4 * F.coefficient i j * r := by linarith [hCq0]
        have h3 : (Cq + CΛ - 3 / 4 * F.coefficient i j * r) / (X.denominator : ℝ) =
            (Cq + CΛ) / (X.denominator : ℝ) - α * r := by dsimp [α]; ring
        rw [← h3]
        exact div_le_div_of_nonneg_right h2 hd_real.le
      have hexp_le : Real.exp (- (outerLiftedLog hmodel X G y).re / (X.denominator : ℝ)) ≤
          K₀ * Real.exp (-(α * r)) := by
        have h1 : Real.exp (- (outerLiftedLog hmodel X G y).re / (X.denominator : ℝ)) ≤
            Real.exp ((Cq + CΛ) / (X.denominator : ℝ) - α * r) := Real.exp_le_exp.mpr hdiff_le
        have h2 : Real.exp ((Cq + CΛ) / (X.denominator : ℝ) - α * r) = K₀ * Real.exp (-(α * r)) := by
          dsimp [K₀]
          rw [sub_eq_add_neg, Real.exp_add]
        rwa [h2] at h1
      have hprod_le : Real.exp (- (outerLiftedLog hmodel X G y).re / (X.denominator : ℝ)) *
          ‖outerLiftedLog hmodel X G y‖ ≤ K₁ * ((2 + r) ^ 2 * Real.exp (-(α * r))) := by
        have hmul := mul_le_mul hexp_le hgoal3 (norm_nonneg _) (mul_nonneg hK0_pos.le (Real.exp_pos _).le)
        have heq : (K₀ * Real.exp (-(α * r))) * (CΛ * (2 + r) ^ 2) =
            (K₀ * CΛ) * ((2 + r) ^ 2 * Real.exp (-(α * r))) := by ring
        rw [heq] at hmul
        have hleK1 : K₀ * CΛ ≤ K₁ := by
          dsimp [K₁]
          exact mul_le_mul_of_nonneg_left (by linarith [hCq0]) hK0_pos.le
        have hnonneg : 0 ≤ (2 + r) ^ 2 * Real.exp (-(α * r)) := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
        exact hmul.trans (mul_le_mul_of_nonneg_right hleK1 hnonneg)
      exact hprod_le.trans_lt (hdecay_mul.trans_lt hfinal_lt)
    · -- idx = 3
      change ‖Complex.exp (-outerLiftedLog hmodel X G y / (X.denominator : ℂ)) * Complex.log (chartClock0Val G y)‖ < X.radius / 2
      rw [norm_mul, Complex.norm_exp]
      rw [complex_div_nat_re]
      have hre_neg : (-outerLiftedLog hmodel X G y).re = - (outerLiftedLog hmodel X G y).re := Complex.neg_re _
      rw [hre_neg]
      have hdiff_le : - (outerLiftedLog hmodel X G y).re / (X.denominator : ℝ) ≤
          (Cq + CΛ) / (X.denominator : ℝ) - α * r := by
        have h1 : - (outerLiftedLog hmodel X G y).re ≤ CΛ - 3 / 4 * F.coefficient i j * r := by linarith [hgoal1]
        have h2 : - (outerLiftedLog hmodel X G y).re ≤ Cq + CΛ - 3 / 4 * F.coefficient i j * r := by linarith [hCq0]
        have h3 : (Cq + CΛ - 3 / 4 * F.coefficient i j * r) / (X.denominator : ℝ) =
            (Cq + CΛ) / (X.denominator : ℝ) - α * r := by dsimp [α]; ring
        rw [← h3]
        exact div_le_div_of_nonneg_right h2 hd_real.le
      have hexp_le : Real.exp (- (outerLiftedLog hmodel X G y).re / (X.denominator : ℝ)) ≤
          K₀ * Real.exp (-(α * r)) := by
        have h1 : Real.exp (- (outerLiftedLog hmodel X G y).re / (X.denominator : ℝ)) ≤
            Real.exp ((Cq + CΛ) / (X.denominator : ℝ) - α * r) := Real.exp_le_exp.mpr hdiff_le
        have h2 : Real.exp ((Cq + CΛ) / (X.denominator : ℝ) - α * r) = K₀ * Real.exp (-(α * r)) := by
          dsimp [K₀]
          rw [sub_eq_add_neg, Real.exp_add]
        rwa [h2] at h1
      have hprod_le : Real.exp (- (outerLiftedLog hmodel X G y).re / (X.denominator : ℝ)) *
          ‖Complex.log (chartClock0Val G y)‖ ≤ K₁ * ((2 + r) ^ 2 * Real.exp (-(α * r))) := by
        have hlog_scale : ‖Complex.log (chartClock0Val G y)‖ ≤ Cq * (2 + r) ^ 2 := by
          calc ‖Complex.log (chartClock0Val G y)‖ ≤ Cq := hlog_q_norm
            _ = Cq * 1 := (mul_one _).symm
            _ ≤ Cq * (2 + r) ^ 2 := mul_le_mul_of_nonneg_left hr1_sq hCq0
        have hmul := mul_le_mul hexp_le hlog_scale (norm_nonneg _) (mul_nonneg hK0_pos.le (Real.exp_pos _).le)
        have heq : (K₀ * Real.exp (-(α * r))) * (Cq * (2 + r) ^ 2) =
            (K₀ * Cq) * ((2 + r) ^ 2 * Real.exp (-(α * r))) := by ring
        rw [heq] at hmul
        have hleK1 : K₀ * Cq ≤ K₁ := by
          dsimp [K₁]
          exact mul_le_mul_of_nonneg_left (by linarith [hCΛ0]) hK0_pos.le
        have hnonneg : 0 ≤ (2 + r) ^ 2 * Real.exp (-(α * r)) := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
        exact hmul.trans (mul_le_mul_of_nonneg_right hleK1 hnonneg)
      exact hprod_le.trans_lt (hdecay_mul.trans_lt hfinal_lt)
    · -- idx = 4
      change ‖Complex.exp (-Complex.log (chartClock0Val G y) / (X.denominator : ℂ)) * Complex.log (chartClock0Val G y)‖ < X.radius / 2
      rw [← chargePower_neg_one_eq X.denominator hq_ne]
      rw [hqv]
      exact norm_chargePower_neg_log_lt X sign hq_in.1
  exact ⟨hgoal1, hgoal2, hgoal3, hgoal4⟩

end Hilbert16.AdditiveA
