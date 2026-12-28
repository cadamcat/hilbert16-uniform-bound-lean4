import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.ChargeAbsentRoomGrowth
import Hilbert16.AdditiveA.Pending.ChargePlanBackground
import Hilbert16.AdditiveA.Pending.ChargeRootRoomGrowth
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.AnalyticBallRealDerivatives
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BinWindowAnalyticGrowth
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BinWindowJetBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BinWindowProductGrowth
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BoundedFringeUnitBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BoundedPrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.ChargeSeriesNorm
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.CoefficientIdentity
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.CoefficientSubring
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.DoubleBinAnalyticGrowth
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FiniteBinGrowth
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenDoubleFormalBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenInnerFormalBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenOuterFringeBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.GermSumSubring
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.HolomorphicScaleBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.InnerClockMotion
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.InnerInverseAnchor
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.InnerRoomMargin
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorUnitBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.NormalizationJet
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.OptimalGevreySum
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.OrdinaryLiftJetBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.OrdinaryRepresentatives
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.OverlayPlan
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.PlanInputOrdinaryRoom
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RawBoundsWithThreshold
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RestrictRawRooms
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RetainedLogMotion
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.ShiftedOrdinaryAnalyticGrowth
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.SourcesAtPlan
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.TerminalBoundedRepresentative
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.TerminalLargeRepresentative
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.TerminalSubring
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.TransitionsAtPlan
import Hilbert16.AdditiveA.Pending.PrefixCoverage
import Hilbert16.AdditiveA.Pending.PrefixRawRetag
import Hilbert16.AdditiveA.Pending.PrefixRoomGrowth
import Hilbert16.AdditiveA.Pending.PrefixSources
import Hilbert16.AdditiveA.Pending.PrefixTransitionAfter
import Hilbert16.AdditiveA.Pending.PrefixTransitionLead
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.Pending.PrefixWeightedScaleBase
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NumericalEnteringCostsOfCutoff
import Hilbert16.Blueprint.Pending.NumericalScaleDominationOwnBand
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.NumericalRestriction
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventualGrowthOfRoom
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.RoomGrowthCover
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.RawPlanning
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.LogNormAlgebra
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# Column certificates of the additive prefix jet on the frame overlays
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Independent jets of a central additive raw value on its full domain have logarithmic size
bounded by an affine function of a common logarithmic bound for the retained scales.
The bound uses polynomial charge growth and Cauchy balls supplied by retained-scale motion.
Source: `06-additive.tex:1209–1230,1534–1550`; `04-calculus.tex:280–313`. -/
private theorem additivePrefix_centralScaleBound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (N : ℕ) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
      ∀ (j : Fin m), j ≤ additiveOuterLeadNode hmodel G →
      ∀ x₀ ∈ additiveCentralDomain X (additiveChartData G),
      ∀ t : ℝ, 0 ≤ t →
      (∀ l : Fin m, j ≤ l →
        ‖flagScales (additiveBaseExtension D) x₀ l‖ ≤ Real.exp t) →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        logPlusNorm (complexIndependentJet w
          (fun x => X.jet word ((additiveBaseChartData G).clock0Val x)
            ((additiveBaseChartData G).clock1Val x)
            ((additiveBaseChartData G).boundedOrd (complexOrdinaryPart x))) x₀) ≤ A + C * t := by
  classical
  have hm_pos : 0 < m := additiveMap_nodes_pos hmodel G
  obtain ⟨C_jet, hC_jet_pos, hC_jet_bd⟩ := X.jet_growth word
  let δb : ℝ := X.jetMargin / 2
  have hδb : 0 < δb := half_pos X.jetMargin_positive
  let motionC (j : Fin m) : ℝ :=
    if hj : j ≤ additiveOuterLeadNode hmodel G then
      Classical.choose (additivePoint_motion_from_band hmodel G hj hδb)
    else 1
  let zeroFin : Fin m := ⟨0, hm_pos⟩
  let C₀ : ℝ := Finset.univ.sup' ⟨zeroFin, Finset.mem_univ zeroFin⟩ motionC
  have hC₀_ge : ∀ j : Fin m, motionC j ≤ C₀ := fun j =>
    Finset.le_sup' motionC (Finset.mem_univ j)
  have hC₀1 : 1 ≤ C₀ := by
    have h0 : 1 ≤ motionC zeroFin := by
      dsimp [motionC]
      split_ifs with hj
      · exact (Classical.choose_spec (additivePoint_motion_from_band hmodel G hj hδb)).1
      · exact le_rfl
    exact h0.trans (hC₀_ge zeroFin)
  have hC₀_pos : 0 < C₀ := by linarith
  let M_jet : ℝ := max 1 C_jet
  have hM_jet1 : 1 ≤ M_jet := le_max_left _ _
  let B_jet : ℝ := 1 + X.jetMargin + C₀
  have hB_jet1 : 1 ≤ B_jet := by
    have := X.jetMargin_positive
    dsimp [B_jet]; linarith
  let A : ℝ := Real.log M_jet + C_jet * Real.log B_jet +
    (N : ℝ) * (Real.log ((N : ℝ) + 1) + ((m : ℝ) + 1) * Real.log C₀)
  let C : ℝ := C_jet + (N : ℝ) * ((m : ℝ) + 1)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg
      (add_nonneg (Real.log_nonneg hM_jet1)
        (mul_nonneg hC_jet_pos.le (Real.log_nonneg hB_jet1)))
      (mul_nonneg (Nat.cast_nonneg N)
        (add_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N]))
          (mul_nonneg (by positivity) (Real.log_nonneg hC₀1))))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨A, C, hA, hC, ?_⟩
  intro j hji x₀ hx₀_cent t ht hscales_W w hw_len
  have hord_ball : complexOrdinaryPart x₀ ∈
      Metric.ball (complexify b) (additiveChartRadius G) :=
    (restrictAdditiveChartData_ordinaryDomain (additiveBaseChartData G)
      (additiveChartRadius G) (additiveChartRadius_pos G) hx₀_cent.1).2
  have hpass : (additiveBaseChartData G).point x₀ ∈ additivePassageDomain X := hx₀_cent.2
  let W : ℝ := Real.exp t
  have hW1 : 1 ≤ W := Real.one_le_exp ht
  let C_j := Classical.choose (additivePoint_motion_from_band hmodel G hji hδb)
  have hC_j_spec := Classical.choose_spec (additivePoint_motion_from_band hmodel G hji hδb)
  have hC_j_le_C₀ : C_j ≤ C₀ := by
    have heq : motionC j = C_j := dite_eq_left hji
    rw [← heq]
    exact hC₀_ge j
  have hmotion : ∀ x, ‖x - x₀‖ < 1 / (C₀ * W) ^ (m + 1) →
      complexOrdinaryPart x ∈ (additiveBaseChartData G).ordinaryDomain ∧
      ‖((additiveBaseChartData G).point x).1 - ((additiveBaseChartData G).point x₀).1‖ < δb ∧
      ‖((additiveBaseChartData G).point x).2.1 - ((additiveBaseChartData G).point x₀).2.1‖ < δb ∧
      ‖((additiveBaseChartData G).point x).2.2 - ((additiveBaseChartData G).point x₀).2.2‖ < δb ∧
      ‖((additiveBaseChartData G).point x₀).2.1‖ ≤ C₀ * W := by
    intro x hx
    have hr : 1 / (C₀ * W) ^ (m + 1) ≤ 1 / (C_j * W) ^ (m + 1) := by
      apply one_div_le_one_div_of_le
      · have := hC_j_spec.1; positivity
      · exact pow_le_pow_left₀ (by have := hC_j_spec.1; positivity)
          (mul_le_mul_of_nonneg_right hC_j_le_C₀ (by positivity)) (m + 1)
    obtain ⟨hord, hq, hQ, hb, hsize⟩ :=
      hC_j_spec.2 W hW1 x₀ x hord_ball hscales_W (hx.trans_le hr)
    exact ⟨hord, hq, hQ, hb, hsize.trans
      (mul_le_mul_of_nonneg_right hC_j_le_C₀ (by positivity))⟩
  let R_ball : ℝ := 1 / (C₀ * W) ^ (m + 1)
  have hR_pos : 0 < R_ball := by dsimp [R_ball]; positivity
  let Y₀ := additiveBaseChartData G
  let f_cent : ComplexSpace (n + k) → ℂ := fun x =>
    X.jet word (Y₀.clock0Val x) (Y₀.clock1Val x) (Y₀.boundedOrd (complexOrdinaryPart x))
  -- Choose upper : Bool from hpass
  obtain ⟨upper, hclock_x₀⟩ : ∃ upper : Bool,
      ((Y₀.point x₀).1, (Y₀.point x₀).2.1) ∈
        additiveAClockRoom X.threshold X.slope X.angle upper := by
    rcases hpass.1 with ht | hf
    · exact ⟨true, ht⟩
    · exact ⟨false, hf⟩
  have hroom_x₀ : (Y₀.point x₀).2.2 ∈ X.room := hpass.2
  have hball_in_jet : ∀ x ∈ Metric.ball x₀ R_ball,
      complexOrdinaryPart x ∈ Y₀.ordinaryDomain ∧
      Y₀.point x ∈ additiveJetRoom X.jetMargin X.threshold X.slope X.angle X.room upper ∧
      ‖(Y₀.point x).2.1‖ ≤ X.jetMargin + C₀ * W := by
    intro x hx
    have hx_norm : ‖x - x₀‖ < 1 / (C₀ * W) ^ (m + 1) := by
      simpa only [R_ball, dist_eq_norm] using Metric.mem_ball.mp hx
    obtain ⟨hord_x, hd0, hd1, hd2, hQ₀_bd⟩ :=
      hmotion x hx_norm
    change ‖(Y₀.point x).1 - (Y₀.point x₀).1‖ < X.jetMargin / 2 at hd0
    change ‖(Y₀.point x).2.1 - (Y₀.point x₀).2.1‖ < X.jetMargin / 2 at hd1
    change ‖(Y₀.point x).2.2 - (Y₀.point x₀).2.2‖ < X.jetMargin / 2 at hd2
    change ‖(Y₀.point x₀).2.1‖ ≤ C₀ * W at hQ₀_bd
    refine ⟨hord_x, ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_thickening_iff]
      refine ⟨((Y₀.point x₀).1, (Y₀.point x₀).2.1), hclock_x₀, ?_⟩
      rw [Prod.dist_eq]
      have h0 : dist (Y₀.point x).1 (Y₀.point x₀).1 < X.jetMargin := by
        rw [dist_eq_norm]; linarith [X.jetMargin_positive]
      have h1 : dist (Y₀.point x).2.1 (Y₀.point x₀).2.1 < X.jetMargin := by
        rw [dist_eq_norm]; linarith [X.jetMargin_positive]
      exact max_lt h0 h1
    · rw [Metric.mem_thickening_iff]
      refine ⟨(Y₀.point x₀).2.2, hroom_x₀, ?_⟩
      rw [dist_eq_norm]; linarith [X.jetMargin_positive]
    · have htri : ‖(Y₀.point x).2.1‖ ≤
          ‖(Y₀.point x).2.1 - (Y₀.point x₀).2.1‖ + ‖(Y₀.point x₀).2.1‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le ((Y₀.point x).2.1 - (Y₀.point x₀).2.1) (Y₀.point x₀).2.1
      linarith [X.jetMargin_positive]
  have hana_ball : AnalyticOnNhd ℂ f_cent (Metric.ball x₀ R_ball) := by
    intro x hx
    obtain ⟨hord_x, hjet_x, -⟩ := hball_in_jet x hx
    exact (X.jet_analytic word upper (Y₀.point x) hjet_x).comp
      (analyticAt_additiveChartPoint Y₀ x hord_x)
  let M_ball : ℝ := M_jet * (B_jet * W) ^ C_jet
  have hBW1 : 1 ≤ B_jet * W := one_le_mul_of_one_le_of_one_le hB_jet1 hW1
  have hM_ball1 : 1 ≤ M_ball :=
    one_le_mul_of_one_le_of_one_le hM_jet1 (Real.one_le_rpow hBW1 hC_jet_pos.le)
  have hbnd_ball : ∀ x ∈ Metric.ball x₀ R_ball, ‖f_cent x‖ ≤ M_ball := by
    intro x hx
    obtain ⟨-, hjet_x, hQx_bd⟩ := hball_in_jet x hx
    have hjb := hC_jet_bd upper (Y₀.point x).1 (Y₀.point x).2.1 (Y₀.point x).2.2 hjet_x
    have h1Q : 1 + ‖(Y₀.point x).2.1‖ ≤ B_jet * W := by
      have : 1 + X.jetMargin ≤ (1 + X.jetMargin) * W :=
        le_mul_of_one_le_right (by have := X.jetMargin_positive; positivity) hW1
      dsimp [B_jet]; linarith
    exact hjb.trans (mul_le_mul (le_max_right 1 C_jet)
      (Real.rpow_le_rpow (by positivity) h1Q hC_jet_pos.le)
      (Real.rpow_nonneg (by positivity) _) (by positivity))
  let δ_c : ℝ := R_ball / ((N : ℝ) + 1)
  have hδ_c_pos : 0 < δ_c := div_pos hR_pos (by positivity)
  have hx₀_cball : x₀ ∈ Metric.ball x₀ (R_ball - (w.length : ℝ) * δ_c) := by
    rw [Metric.mem_ball, dist_self]
    have hlt : (w.length : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hw_len
    have hmul : (w.length : ℝ) * δ_c < R_ball := by
      dsimp [δ_c]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith [mul_lt_mul_of_pos_right hlt hR_pos]
    linarith
  have hcauchy := complexIndependentJet_bound_of_ball_local
    hana_ball hbnd_ball w hδ_c_pos hx₀_cball
  have hinvδ_eq : 1 / δ_c = ((N : ℝ) + 1) * (C₀ * W) ^ (m + 1) := by
    dsimp [δ_c, R_ball]; field_simp
  have hinvδ1 : 1 ≤ 1 / δ_c := by
    rw [hinvδ_eq]
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) N])
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC₀1 hW1))
  have hjet_norm : ‖complexIndependentJet w f_cent x₀‖ ≤
      M_ball * (((N : ℝ) + 1) * (C₀ * W) ^ (m + 1)) ^ N := by
    have h1 : M_ball / δ_c ^ w.length = M_ball * (1 / δ_c) ^ w.length := by
      rw [one_div_pow]; ring
    rw [h1] at hcauchy
    exact hcauchy.trans (mul_le_mul_of_nonneg_left
      (by rw [← hinvδ_eq]; exact pow_le_pow_right₀ hinvδ1 hw_len) (by positivity))
  have hone : 1 ≤ M_ball * (((N : ℝ) + 1) * (C₀ * W) ^ (m + 1)) ^ N :=
    one_le_mul_of_one_le_of_one_le hM_ball1
      (one_le_pow₀ (by rw [← hinvδ_eq]; exact hinvδ1))
  have hlog := Real.log_le_log (by positivity : 0 < max 1 ‖complexIndependentJet w f_cent x₀‖)
    (max_le hone hjet_norm)
  have hlog_rhs : Real.log
      (M_ball * (((N : ℝ) + 1) * (C₀ * W) ^ (m + 1)) ^ N) = A + C * t := by
    dsimp [M_ball, W, A, C]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_exp]
    push_cast
    ring
  exact hlog.trans_eq hlog_rhs

/-- Every coefficient of the terminal array has a representative holomorphic on the common
ordinary geometric ball. The primary clock formulas use only exponentials of the analytic
backgrounds, ordinary clock remainders, ring operations and coefficientwise constant series.
Source: `06-additive.tex:1185–1252,1385–1402,1713–1748`. -/
private theorem additivePrefix_terminalCoefficients_represented (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    ∀ sign ν, OrdinaryRepresentedOn (additiveGeomOrdDomain X G)
      ((additiveATerminalArray X.terminal G word sign).coeff ν) := by
  classical
  let U := additiveGeomOrdDomain X G
  let E := additiveChartExtension G
  obtain ⟨S, hS⟩ := ordinaryRepresentedOn_subring (b := b) U
  obtain ⟨A, hA⟩ := coefficientArray_subring (m := m) S
  have hrepresented {g : Space n → ℂ} {f : ComplexSpace n → ℂ}
      (hf : AnalyticOnNhd ℂ f U)
      (hreal : ∀ᶠ t in nhds b, f (complexify t) = g t) : ordinaryGermAt b g ∈ S := by
    by_cases hg : AnalyticAt ℝ g b
    · apply (hS _).2
      refine ⟨f, hf, ?_⟩
      simp only [ordinaryGermAt, dif_pos hg]
      exact Germ.coe_eq.mpr hreal
    · simp only [ordinaryGermAt, dif_neg hg]
      exact S.zero_mem
  have hflag (g : Space n → ℂ) (hg : ordinaryGermAt b g ∈ S) : flagConstant m g ∈ A := by
    apply (hA _).2
    intro ν
    simp only [flagConstant, Hilbert16.Retest.CoefficientArray.coeff_constantHom]
    split_ifs
    · exact hg
    · exact S.zero_mem
  have hscalar (c : ℂ) : ordinaryGermAt b (fun _ => c) ∈ S :=
    hrepresented analyticOnNhd_const (Filter.Eventually.of_forall fun _ => rfl)
  have hconst (c : ℂ) : flagConstant m (fun _ => c) ∈ A := hflag _ (hscalar c)
  have hmon (ν : Space m) : flagMonomial m ν ∈ A := by
    apply (hA _).2
    intro μ
    simp only [flagMonomial, Hilbert16.Retest.CoefficientArray.monomial,
      Hilbert16.Retest.CoefficientArray.coeff_single]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  have hseries (c : ℕ → ℂ) (x : FlagArray m n b) (hx : x ∈ A) : constantSeries c x ∈ A := by
    apply (hA _).2
    exact germSum_coeff_mem_subring S _ _ (fun i => hscalar (c i))
      (fun i => (hA _).1 (A.pow_mem hx i))
  have hrealBall : ∀ᶠ t in nhds b, t ∈ Metric.ball b E.radius :=
    Metric.ball_mem_nhds b E.radius_positive
  have hbg (i : Fin m) : AnalyticOnNhd ℂ (fun w => E.background w i) U := by
    intro w hw
    exact E.background_analytic i w
      (additiveGeomOrdDomain_subset_target X G hw).1.1.1.1.1
  have hbgPlain (i : Fin m) (c : ℝ) :
      flagConstant m (fun t => ((c + D.background t i : ℝ) : ℂ)) ∈ A := by
    apply hflag
    apply hrepresented (f := fun w => (c : ℂ) + E.background w i)
    · exact analyticOnNhd_const.add (hbg i)
    · filter_upwards [hrealBall] with t ht
      rw [E.real_agreement t ht i]
      simp only [Complex.ofReal_add]
  have hbgExp (i : Fin m) (α c : ℝ) :
      flagConstant m (fun t => (Real.exp (α * (c + D.background t i)) : ℂ)) ∈ A := by
    apply hflag
    apply hrepresented (f := fun w => Complex.exp ((α : ℂ) * ((c : ℂ) + E.background w i)))
    · exact (analyticOnNhd_const.mul (analyticOnNhd_const.add (hbg i))).cexp
    · filter_upwards [hrealBall] with t ht
      rw [E.real_agreement t ht i]
      simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_add]
  have hscale (i : Fin m) : formalScale D i ∈ A := by
    apply A.mul_mem (hmon (-(F.coefficient i)))
    simpa only [zero_add, one_mul] using hbgExp i 1 0
  have hclockOrd (j : Fin 2) : ∃ f : ComplexSpace n → ℂ,
      AnalyticOnNhd ℂ f U ∧
      ∀ᶠ t in nhds b, f (complexify t) = (clockOrdinaryPart_local (G.clockExpression j) t : ℂ) := by
    fin_cases j
    · refine ⟨chartClock0Ord G, ?_, ?_⟩
      · intro w hw
        exact analyticAt_chartClock0Ord G
          (additiveGeomOrdDomain_subset_target X G hw).1.1.1.1.2
      · filter_upwards [hrealBall] with t ht
        exact chartClock0Ord_real_agreement G t ht
    · refine ⟨chartClock1Ord G, ?_, ?_⟩
      · intro w hw
        exact analyticAt_chartClock1Ord G
          (additiveGeomOrdDomain_subset_target X G hw).1.1.1.2
      · filter_upwards [hrealBall] with t ht
        exact chartClock1Ord_real_agreement G t ht
  have hprimary (j : Fin 2) (r : Fin G.primaryCount) (hr : G.clockExpression j = .primary r) :
      (∀ α : ℝ, formalClockPower D α (.primary r : ClockExpression D G.primaryCount G.primary) ∈ A) ∧
      formalClockLog D (.primary r : ClockExpression D G.primaryCount G.primary) ∈ A := by
    let P := G.primary r
    obtain ⟨f, hf, hfreal⟩ := hclockOrd j
    have hord : flagConstant m (fun t => (P.ordinary.value t : ℂ)) ∈ A := by
      apply hflag
      apply hrepresented hf
      simpa only [hr, clockOrdinaryPart_local] using hfreal
    have hformal : primaryFormal D P ∈ A := by
      apply A.add_mem
      · apply A.sum_mem
        intro i _
        exact A.mul_mem (hconst (P.coefficient i : ℂ)) (hscale i)
      · exact hord
    have hleadInv : primaryLeadInverse D P ∈ A := by
      apply A.mul_mem
        (A.mul_mem (hconst ((P.coefficient (primaryLead P))⁻¹ : ℂ))
          (hmon (F.coefficient (primaryLead P))))
      simpa only [zero_add, neg_one_mul] using hbgExp (primaryLead P) (-1) 0
    have hunit : primaryUnitPart D P ∈ A := A.sub_mem (A.mul_mem hformal hleadInv) A.one_mem
    constructor
    · intro α
      exact A.mul_mem
        (A.mul_mem (hmon (-(α • F.coefficient (primaryLead P))))
          (hbgExp (primaryLead P) α (Real.log (P.coefficient (primaryLead P)))))
        (hseries (binomialCoefficient α) _ hunit)
    · apply A.add_mem
        (A.add_mem (hbgPlain (primaryLead P) (Real.log (P.coefficient (primaryLead P)))) ?_)
        (hseries logCoefficient _ hunit)
      apply A.sum_mem
      intro i _
      exact A.mul_mem (hconst (F.coefficient (primaryLead P) i : ℂ)) (hscale i)
  have hgrowthDecay (j : Fin 2) : formalGrowth D (G.clockExpression j) ∈ A ∧
      formalDecay D (G.clockExpression j) ∈ A := by
    obtain ⟨f, hf, hfreal⟩ := hclockOrd j
    have hexp (α : ℝ) : flagConstant m
        (fun t => (Real.exp (α * clockOrdinaryPart_local (G.clockExpression j) t) : ℂ)) ∈ A := by
      apply hflag
      apply hrepresented (f := fun w => Complex.exp ((α : ℂ) * f w))
      · exact (analyticOnNhd_const.mul hf).cexp
      · filter_upwards [hfreal] with t ht
        rw [ht]
        simp only [Complex.ofReal_exp, Complex.ofReal_mul]
    cases hc : G.clockExpression j with
    | primary r =>
        constructor
        · apply A.mul_mem (hmon (-(G.primary r).coefficient))
          simpa only [hc, clockOrdinaryPart_local, one_mul] using hexp 1
        · apply A.mul_mem (hmon (G.primary r).coefficient)
          simpa only [hc, clockOrdinaryPart_local, neg_one_mul] using hexp (-1)
    | ordinary v =>
        constructor
        · simpa only [formalGrowth, hc, clockOrdinaryPart_local, one_mul] using hexp 1
        · simpa only [formalDecay, hc, clockOrdinaryPart_local, neg_one_mul] using hexp (-1)
  have hcharge : formalCharge G ∈ A :=
    A.mul_mem (hgrowthDecay 1).2 (hgrowthDecay 0).1
  have houterPower (q : ℤ) : X.terminal.outerPower G q ∈ A := by
    dsimp only [AdditiveATerminalData.outerPower]
    rw [additiveMap_clockExpression_one hmodel G]
    exact (hprimary 1 _ (additiveMap_clockExpression_one hmodel G)).1 _
  have houterLog : formalClockLog D (G.clockExpression 1) ∈ A := by
    rw [additiveMap_clockExpression_one hmodel G]
    exact (hprimary 1 _ (additiveMap_clockExpression_one hmodel G)).2
  have hinnerPower (r : Fin G.primaryCount) (hr : G.clockExpression 0 = .primary r) (q : ℤ) :
      X.terminal.innerPower G q ∈ A := by
    dsimp only [AdditiveATerminalData.innerPower]
    rw [hr]
    exact (hprimary 0 r hr).1 _
  have hinnerLog (r : Fin G.primaryCount) (hr : G.clockExpression 0 = .primary r) :
      formalClockLog D (G.clockExpression 0) ∈ A := by
    rw [hr]
    exact (hprimary 0 r hr).2
  intro sign ν
  apply (hS _).1
  exact terminalArray_coeff_mem_subring X.terminal G word S
    ((hA _).1 hcharge) (fun q => (hA _).1 (houterPower q)) ((hA _).1 houterLog)
    (fun r hr q => (hA _).1 (hinnerPower r hr q))
    (fun r hr => (hA _).1 (hinnerLog r hr))
    (fun sign p => (hS _).2 (terminalLargeGerm_representedOn X G word sign p))
    (fun v hv sign p => (hS _).2 (terminalBoundedGerm_representedOn X G hv word sign p)) sign ν

/-- A requested terminal coefficient and all its independent jets are uniformly bounded on
an ordinary room refined by the additive plan. Identity of representatives is applied on that
convex ordinary room, and the common geometric ball supplies the uniform Cauchy bound.
Source: `06-additive.tex:1713–1748`; `04-calculus.tex:90–109,245–313`. -/
private theorem additivePrefix_terminalScaleBound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R O : PacketRequest m n k b)
    (hO : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.Refines O)
    (sign : Bool) (ν : Space m)
    (asked : ((additivePrefixPlan hmodel X G word
      (additivePrefixData_mk hmodel X G word) R).working).RequestedMainLabel sign (PacketLabel.leaf m ν))
    (N : ℕ) :
    let J := additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)
    O.ordinary.larger ⊆ (J.coefficient sign ν).domain ∧
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ O.ordinary.larger →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        ‖complexIndependentJet w (fun y =>
          (J.coefficient sign ν).value (complexOrdinaryPart y)) x‖ ≤ M := by
  classical
  let pd := additivePrefixData_mk hmodel X G word
  let J := additivePrefixJet hmodel X G word pd
  let Pinit := buildInitialPlan_local (J.toCore (additiveMap_nodes_pos hmodel G)) R
  have hinside {w : ComplexSpace n} (hw : w ∈ O.ordinary.larger) :
      w ∈ additivePlanRoom hmodel X G word (additiveChartData G) pd Pinit.working := by
    exact fitPlanRoom_inside Pinit
      (additivePlanRoom hmodel X G word (additiveChartData G) pd Pinit.working)
      (isOpen_additivePlanRoom hmodel X G word (additiveChartData G) pd Pinit.working)
      (germ_mem_additivePlanRoom hmodel X G word (additiveChartData G) pd Pinit.working)
      (hO.2.2.2.2.2.2.2.2.2.2.2.2.1 hw)
  have hball {w : ComplexSpace n} (hw : w ∈ O.ordinary.larger) :
      w ∈ Metric.ball (complexify b) (additiveOrdRadius X G) := (hinside hw).2.2
  have hdom : O.ordinary.larger ⊆ (J.coefficient sign ν).domain := by
    intro w hw
    have hleaf := (hinside hw).2.1
    have requested : Pinit.working.RequestedMainLabel sign (PacketLabel.leaf m ν) := asked
    have hlast : (PacketLabel.leaf m ν).1 = Fin.last m := rfl
    rcases requested with listed | ⟨use, used, _, sameSign, sameLabel, _⟩
    · have hcomp := Set.mem_iInter₂.mp hleaf.2 (sign, PacketLabel.leaf m ν) listed
      rw [dite_eq_left hlast] at hcomp
      exact Set.inter_subset_left (connectedComponentIn_subset _ _ hcomp)
    · have hcomp := Set.mem_iInter₂.mp hleaf.1 use used
      rw [sameSign, sameLabel, dite_eq_left hlast] at hcomp
      exact Set.inter_subset_left (connectedComponentIn_subset _ _ hcomp)
  have hrep : OrdinaryRepresentedOn (additiveGeomOrdDomain X G)
      ((J.tree.array sign).coeff (exponentOfCoordinates m ν)) := by
    rw [J.tree_array]
    exact additivePrefix_terminalCoefficients_represented hmodel X G word sign _
  obtain ⟨f, hf, hfgerm⟩ := hrep
  have hVU : O.ordinary.larger ⊆ additiveGeomOrdDomain X G := by
    intro w hw
    exact Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) (hball hw)
  have hbV : complexify b ∈ O.ordinary.larger :=
    O.ordinary.closure_inside (subset_closure O.ordinary.contains_germ)
  have heq : EqOn (J.coefficient sign ν).value f O.ordinary.larger :=
    ordinaryCoefficient_eqOn_of_realGerm (J.coefficient sign ν)
      O.ordinary.larger_open O.ordinary.larger_convex.isPreconnected hbV hVU hdom hf hfgerm
  obtain ⟨M, hM, hbound⟩ := analyticOrdinaryLift_exists_jet_bound (k := k)
    (additiveOrdRadius_pos X G) hf N
  refine ⟨hdom, M, hM, ?_⟩
  intro x hx w hw
  have hnear : (fun y => (J.coefficient sign ν).value (complexOrdinaryPart y)) =ᶠ[nhds x]
      (fun y => f (complexOrdinaryPart y)) := by
    filter_upwards [continuous_complexOrdinaryPart_local.continuousAt.eventually
      (O.ordinary.larger_open.mem_nhds hx)] with y hy
    exact heq hy
  rw [(complexIndependentJet_eventuallyEq hnear w).self_of_nhds]
  exact hbound x (hball hx) w hw

/-- Requested terminal raws inherit the uniform ordinary coefficient jet bound on every
point lying in any room of the refined family.
Source: `06-additive.tex:1713–1748`; `04-calculus.tex:90–109,245–313`. -/
private theorem additivePrefix_terminalRawScaleBound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R O : PacketRequest m n k b)
    (hO : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (Ev : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (sign : Bool) (ν : Space m)
    (asked : ((additivePrefixPlan hmodel X G word
      (additivePrefixData_mk hmodel X G word) R).working).RequestedMainLabel sign (PacketLabel.leaf m ν))
    (N : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i sign₀ (j₀ : Fin m) (z : ℂ),
      z ∈ ((T.test i).geometry.room sign₀ j₀).domain →
      z ∈ (Ev i).domain sign (PacketLabel.leaf m ν) →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        logPlusNorm (((Ev i).raw sign (PacketLabel.leaf m ν)).jet w z) ≤ A := by
  classical
  let J := additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)
  obtain ⟨hdom, M, hM, hbound⟩ :=
    additivePrefix_terminalScaleBound hmodel X G word R O hO sign ν asked N
  refine ⟨Real.log M, Real.log_nonneg hM, ?_⟩
  intro i sign₀ j₀ z hz hzraw w hw
  have hord : complexOrdinaryPart ((T.test i).input z) ∈ O.ordinary.larger := by
    rw [complexOrdinaryPart_test_input_local]
    exact ((T.test i).room_ordinary_range hz).2
  obtain ⟨W, r, hW, hzW, _, hloc⟩ :=
    ((Ev i).raw sign (PacketLabel.leaf m ν)).locally_represented z hzraw
  have hxraw := (hloc z ⟨hzW, hzraw⟩).1
  have hjet := (hloc z ⟨hzW, hzraw⟩).2
  have hxC := hdom hord
  have hnear : ((J.raw sign (PacketLabel.leaf m ν)).value r) =ᶠ[nhds ((T.test i).input z)]
      (fun y => (J.coefficient sign ν).value (complexOrdinaryPart y)) := by
    filter_upwards [((J.raw sign (PacketLabel.leaf m ν)).domain_open r).mem_nhds hxraw,
      continuous_complexOrdinaryPart_local.continuousAt.eventually
        ((J.coefficient sign ν).domain_open.mem_nhds hxC)] with y hyraw hyC
    exact J.terminal_identity sign ν r y hyraw hyC
  have hjet' : ((Ev i).raw sign (PacketLabel.leaf m ν)).jet w z =
      complexIndependentJet w ((J.raw sign (PacketLabel.leaf m ν)).value r)
        ((T.test i).input z) := hjet w
  rw [hjet', (complexIndependentJet_eventuallyEq hnear w).self_of_nhds]
  apply Real.log_le_log (by positivity : (0 : ℝ) < max 1
    ‖complexIndependentJet w (fun y => (J.coefficient sign ν).value (complexOrdinaryPart y))
      ((T.test i).input z)‖)
  exact max_le hM (hbound ((T.test i).input z) hord w hw)

/-- Each nonterminal raw has an affine logarithmic jet bound in the retained scales on its
own room. Central, absent, holomorphic and weighted labels use their respective estimates.
Source: `06-additive.tex:1209–1300,1436–1550`; `04-calculus.tex:280–313`. -/
private theorem additivePrefix_nonterminalScaleBound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R O : PacketRequest m n k b)
    (hO : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (Ev : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (sign : Bool) (j : Fin m) (α : Space j.val) (N : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (z : ℂ), z ∈ ((T.test i).geometry.room sign j).domain →
        z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
        H.Ready (T.test i).path z.re →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l →
          ‖flagScales (additiveChartExtension G) ((T.test i).input z) l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l →
          |(flagScales (additiveChartExtension G) ((T.test i).input z) l).re| ≤ t) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          logPlusNorm (((Ev i).raw sign ⟨j.castSucc, α⟩).jet w z) ≤ A + B * t := by
  classical
  rcases additiveLabel_cover hmodel X G word (additivePrefixData_mk hmodel X G word)
    sign j α with hcentral | hprefix | habsent
  · obtain ⟨A, B, hA, hB, hbound⟩ := additivePrefix_centralScaleBound hmodel X G word N
    refine ⟨A, B, hA, hB, ⟨[]⟩, ?_, ?_⟩
    · intro e he
      simp at he
    intro i z hz hzraw _ t ht hscales hre w hw
    have hji : j ≤ additiveOuterLeadNode hmodel G := by
      rcases hcentral with h0 | ⟨_, hle⟩
      · exact Fin.le_def.mpr (by omega)
      · exact Fin.le_def.mpr hle
    obtain ⟨r, hx, hjet⟩ := liftedEvaluation_jet_of_eq_local
      (additiveCentral_raw_eq_local hmodel X G word hcentral)
      ((Ev i).raw sign ⟨j.castSucc, α⟩) hzraw
    rw [hjet w]
    exact hbound j hji ((T.test i).input z) hx t ht hscales w hw
  · have hnotroot : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ 0 := by
      intro h
      exact hprefix.1 (congrArg Fin.val h)
    have hnotlast : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
    have hraw : (additivePrefixJet hmodel X G word
        (additivePrefixData_mk hmodel X G word)).raw sign ⟨j.castSucc, α⟩ =
        additivePrefixRaw hmodel X G word sign ⟨j.castSucc, α⟩ := by
      change additiveRaw X (additiveChartData G) word
        (additiveTree X G word (additivePrefixData_mk hmodel X G word))
        (additivePrefixRaw hmodel X G word) sign ⟨j.castSucc, α⟩ = _
      unfold additiveRaw
      rw [ite_eq_right hnotroot, ite_eq_right hprefix.2.1, dite_eq_right hnotlast]
    have hafter : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤
        (additiveOuterLeadNode hmodel G).val := by
      exact not_le.mpr hprefix.2.2
    simp only [additivePrefixRaw, dif_neg hafter] at hraw
    by_cases hwgt : additiveWeightedBand hmodel G j.val
    · obtain ⟨A, B, hA, hB, H, hH, hbound⟩ :=
        additivePrefix_weightedScaleBound hmodel X G word R O hO T hrooms
          sign j α hprefix.2.2 hwgt N
      refine ⟨A, B, hA, hB, H, hH, ?_⟩
      intro i z hz hzraw hr t ht hscales hre w hw
      obtain ⟨r, hx, hjet⟩ := liftedEvaluation_jet_of_eq_local hraw
        ((Ev i).raw sign ⟨j.castSucc, α⟩) hzraw
      rw [hjet w]
      exact hbound i z hz hr hx.1 t ht hscales hre w hw
    · obtain ⟨A, B, hA, hB, hbound⟩ := additivePrefix_holomorphicScaleBound
        hmodel X G word sign j.val j.isLt.le hprefix.2.2 hwgt α N
      refine ⟨A, B, hA, hB, ⟨[]⟩, ?_, ?_⟩
      · intro e he
        simp at he
      intro i z hz hzraw _ t ht hscales hre w hw
      obtain ⟨r, hx, hjet⟩ := liftedEvaluation_jet_of_eq_local hraw
        ((Ev i).raw sign ⟨j.castSucc, α⟩) hzraw
      rw [hjet w]
      exact hbound ((T.test i).input z) hx.1 hx.2 t ht
        (fun l hl => hscales l (Fin.le_def.mpr hl))
        (fun l hl => hre l (Fin.le_def.mpr hl)) w hw
  · refine ⟨0, 0, le_rfl, le_rfl, ⟨[]⟩, ?_, ?_⟩
    · intro e he
      simp at he
    intro i z hz hzraw _ t ht hscales hre w hw
    obtain ⟨r, hx, hjet⟩ := liftedEvaluation_jet_of_eq_local
      (additiveAbsent_raw_eq_local hmodel X G word habsent)
      ((Ev i).raw sign ⟨j.castSucc, α⟩) hzraw
    have hjet' : ((Ev i).raw sign ⟨j.castSucc, α⟩).jet w z =
        complexIndependentJet w (fun _ : ComplexSpace (n + k) => (0 : ℂ))
          ((T.test i).input z) := hjet w
    rw [hjet', complexIndependentJet_const_zero_local]
    simp [logPlusNorm]

/-- Scale domination on the frame overlay after restricting nonterminal raw domains to their
own rooms. For each raw label, bound its independent jets by a fixed affine function of the
absolute real parts and logarithmic sizes of the retained scales. The central labels use the
polynomial charge-jet bound and retained-scale motion; the holomorphic prefix labels use
`additivePrefix_ball`, including the terminal case with no retained scales. For weighted labels,
localize the smooth bin series to its finitely many active bins and combine compact bounds on
bump derivatives with the optimal Gevrey-polynomial bounds. The chart backgrounds are bounded
on the ordinary room and the normalization formulas have linear logarithmic growth in the scales.
Finite maxima give one affine coefficient and additive constant before every scalar allowance.
Source: `06-additive.tex:1209–1300,1436–1587,1588–1748`;
`03-separation.tex:149–158,174–204`; `04-calculus.tex:90–158,291–312`. -/
private theorem additivePrefix_overlayScaleDomination (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R O : PacketRequest m n k b)
    (hO : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (seed Ev : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (Ev i))
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (hrawRooms : ∀ i sign (j : Fin m) (α : Space j.val),
      (Ev i).domain sign ⟨j.castSucc, α⟩ ⊆ (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.room sign j).domain) :
    ∃ Hextra : RateThreshold m,
      (∀ e ∈ Hextra.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ Db : DifferentiatedPacketBounds
        (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) Ev,
        (∀ i u, Db.threshold.Ready (T.test i).path u →
          Hextra.Ready (T.test i).path u) →
        NumericalChartFrameScaleDomination (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) Db := by
  classical
  let pd := additivePrefixData_mk hmodel X G word
  let J := additivePrefixJet hmodel X G word pd
  let W := (additivePrefixPlan hmodel X G word pd R).working
  let Tf := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  have sub (i : ι) sign j : ((Tf.test i).geometry.room sign j).domain ⊆
      ((T.test i).geometry.room sign j).domain :=
    fun _ hz => (T.test i).weaken_domain_subset (PacketRequest.frameOverlay_refines_right hO) hz
  let N := W.derivatives.sup List.length
  let Iraw := {L : ↥(requestedMainLabels W) // L.val.2.1.val < m}
  let Iterm := {L : ↥(requestedMainLabels W) // L.val.2.1 = Fin.last m}
  let Inorm := ↥W.normalizations
  let rband (L : Iraw) : Fin m := ⟨L.val.val.2.1.val, L.property⟩
  let ralpha (L : Iraw) : Space (rband L).val := L.val.val.2.2
  let tnu (L : Iterm) : Space m := L.val.val.2.terminalExponent L.property
  have hdecode (α : PacketLabel m) (h : α.1 = Fin.last m) :
      PacketLabel.leaf m (α.terminalExponent h) = α := by
    rcases α with ⟨j, ν⟩
    cases h
    rfl
  have htlabel (L : Iterm) :
      W.RequestedMainLabel L.val.val.1 (PacketLabel.leaf m (tnu L)) := by
    rw [show PacketLabel.leaf m (tnu L) = L.val.val.2 from hdecode _ _]
    exact mem_requestedMainLabels.mp L.val.property
  choose Ar Br hAr hBr Hr hHr hraw using fun L : Iraw =>
    additivePrefix_nonterminalScaleBound hmodel X G word R O hO T hrooms Ev
      L.val.val.1 (rband L) (ralpha L) N
  choose At hAt hterm using fun L : Iterm =>
    additivePrefix_terminalRawScaleBound hmodel X G word R O hO T Ev
      L.val.val.1 (tnu L) (htlabel L) N
  choose An Bn hAn hBn hnorm using fun r : Inorm =>
    additivePrefix_shiftScaleBound hmodel X G r.val.band.val
      (fun l => -r.val.exponent l) N
  obtain ⟨M, hM⟩ := additivePrefixPlan_background_bounded hmodel X G word pd R
  let Mb := Real.log (max 1 M)
  have hMb : 0 ≤ Mb := Real.log_nonneg (le_max_left _ _)
  let Sr := ∑ L : Iraw, (Ar L + Br L)
  let St := ∑ L : Iterm, At L
  let Sn := ∑ r : Inorm, (An r + Bn r)
  have hSr : 0 ≤ Sr := Finset.sum_nonneg fun L _ => add_nonneg (hAr L) (hBr L)
  have hSt : 0 ≤ St := Finset.sum_nonneg fun L _ => hAt L
  have hSn : 0 ≤ Sn := Finset.sum_nonneg fun r _ => add_nonneg (hAn r) (hBn r)
  let Cdom := 1 + Mb + Sr + St + Sn
  have hCdom : 1 ≤ Cdom := by dsimp [Cdom]; linarith
  have hMbC : Mb ≤ Cdom := by dsimp [Cdom]; linarith
  have hrC (L : Iraw) : Ar L ≤ Cdom ∧ Br L ≤ Cdom := by
    have h : Ar L + Br L ≤ Sr :=
      Finset.single_le_sum (fun L _ => add_nonneg (hAr L) (hBr L)) (Finset.mem_univ L)
    dsimp [Cdom]
    constructor <;> linarith [hAr L, hBr L]
  have htC (L : Iterm) : At L ≤ Cdom := by
    have h : At L ≤ St := Finset.single_le_sum (fun L _ => hAt L) (Finset.mem_univ L)
    dsimp [Cdom]
    linarith
  have hnC (r : Inorm) : An r ≤ Cdom ∧ Bn r ≤ Cdom := by
    have h : An r + Bn r ≤ Sn :=
      Finset.single_le_sum (fun r _ => add_nonneg (hAn r) (hBn r)) (Finset.mem_univ r)
    dsimp [Cdom]
    constructor <;> linarith [hAn r, hBn r]
  let Hextra : RateThreshold m :=
    ⟨(Finset.univ.toList : List Iraw).flatMap (fun L => (Hr L).comparisons)⟩
  refine ⟨Hextra, ?_, ?_⟩
  · intro e he
    obtain ⟨L, _, he⟩ := List.mem_flatMap.mp he
    exact hHr L e he
  intro Db hready
  have hHrReady (L : Iraw) (i : ι) (u : ℝ)
      (hu : Db.threshold.Ready (T.test i).path u) : (Hr L).Ready (T.test i).path u := by
    intro e he
    exact hready i u hu e (List.mem_flatMap.mpr ⟨L, Finset.mem_toList.mpr
      (Finset.mem_univ L), he⟩)
  have hword (w : List (ComplexDerivativeSlot (n + k))) (hw : w ∈ W.derivatives) :
      w.length ≤ N := Finset.le_sup (f := List.length) hw
  have hord (i : ι) sign (j : Fin m) z
      (hz : z ∈ ((T.test i).geometry.room sign j).domain) :
      complexOrdinaryPart ((T.test i).input z) ∈ W.ordinary.larger := by
    rw [complexOrdinaryPart_test_input_local]
    exact hO.2.2.2.2.2.2.2.2.2.2.2.2.1 ((T.test i).room_ordinary_range hz).2
  have hpreimage (i : ι) sign (j : Fin m) z
      (hz : z ∈ ((T.test i).geometry.room sign j).domain) :
      z ∈ chartPreimage (Tf.test i) (additiveChartExtension G).domain := by
    refine ⟨((T.test i).room_ordinary_range hz).1, ?_⟩
    have hx := additiveRequestPlan_chart hmodel X G word (additiveChartData G) pd R
      (hord i sign j z hz)
    rw [complexOrdinaryPart_test_input_local] at hx
    exact hx
  have hbgBound (i : ι) sign (j : Fin m) z
      (hz : z ∈ ((T.test i).geometry.room sign j).domain) (l : Fin m)
      (w : List (ComplexDerivativeSlot (n + k))) (hw : w ∈ W.derivatives) :
      logPlusNorm (complexIndependentJet w
        (fun y => (additiveChartExtension G).background (complexOrdinaryPart y) l)
        ((T.test i).input z)) ≤ Mb := by
    apply Real.log_le_log (by positivity : (0 : ℝ) < max 1 _)
    exact max_le (le_max_left _ _) ((hM l w hw _ (hord i sign j z hz)).trans (le_max_right _ _))
  have hscales (i : ι) sign (j : Fin m) z
      (hz : z ∈ ((T.test i).geometry.room sign j).domain) (t : ℝ)
      (hs : ∀ l : Fin m, j ≤ l →
        |(((T.test i).geometry.determination sign j).scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sign j).scale l z) ≤ t) :
      (∀ l : Fin m, j ≤ l →
        ‖flagScales (additiveChartExtension G) ((T.test i).input z) l‖ ≤ Real.exp t) ∧
      (∀ l : Fin m, j ≤ l →
        |(flagScales (additiveChartExtension G) ((T.test i).input z) l).re| ≤ t) := by
    have heq (l : Fin m) : flagScales (additiveChartExtension G) ((T.test i).input z) l =
        ((T.test i).geometry.determination sign j).scale l z :=
      by
        have htf : z ∈ ((Tf.test i).geometry.room sign j).domain :=
          (T.test i).mem_weaken_domain_of_backstep (PacketRequest.frameOverlay_refines_right hO) rfl hz
        exact flagScales_input_eq_scale_local (additiveChartExtension G) (Tf.test i) htf
          (chartBackground_of_evaluation_local J (additiveMap_nodes_pos hmodel G) (Ev i) sign j z htf) l
    have hlog (l : Fin m) :
        0 ≤ logPlusNorm (((T.test i).geometry.determination sign j).scale l z) :=
      Real.log_nonneg (le_max_left _ _)
    constructor
    · intro l hl
      rw [heq l]
      have hsize : logPlusNorm (((T.test i).geometry.determination sign j).scale l z) ≤ t := by
        linarith [hs l hl, abs_nonneg ((((T.test i).geometry.determination sign j).scale l z).re)]
      calc
        ‖((T.test i).geometry.determination sign j).scale l z‖ ≤
            Real.exp (logPlusNorm (((T.test i).geometry.determination sign j).scale l z)) := by
          rw [logPlusNorm, Real.exp_log (by positivity)]
          exact le_max_right _ _
        _ ≤ Real.exp t := Real.exp_le_exp.mpr hsize
    · intro l hl
      rw [heq l]
      linarith [hs l hl, hlog l]
  apply numericalChartFrameScaleDomination_of_ownBandBounds Tf Db Cdom hCdom hrawRooms
  · intro i sign j α hlabel w hw z hz hzraw hr t ht hs
    replace hz := sub i sign j hz
    let L : Iraw := ⟨⟨(sign, ⟨j.castSucc, α⟩), mem_requestedMainLabels.mpr hlabel⟩, j.isLt⟩
    have hb := hraw L i z hz hzraw (hHrReady L i z.re hr) t ht
      (hscales i sign j z hz t hs).1 (hscales i sign j z hz t hs).2 w (hword w hw)
    exact hb.trans (by
      calc Ar L + Br L * t ≤ Cdom + Cdom * t :=
            add_le_add (hrC L).1 (mul_le_mul_of_nonneg_right (hrC L).2 ht)
           _ = Cdom * (t + 1) := by ring)
  · intro i sign₀ j₀ z hz sign ν hlabel w hw hzraw
    replace hz := sub i sign₀ j₀ hz
    let L : Iterm := ⟨⟨(sign, PacketLabel.leaf m ν), mem_requestedMainLabels.mpr hlabel⟩, rfl⟩
    exact (hterm L i sign₀ j₀ z hz hzraw w (hword w hw)).trans (htC L)
  · intro i sign₀ j₀ z hz sign j α l _ w hw _
    replace hz := sub i sign₀ j₀ hz
    rw [(hE i).backgroundRaw_jet l sign ⟨j.castSucc, α⟩ w z (hpreimage i sign₀ j₀ z hz)]
    change logPlusNorm (complexIndependentJet w
      (fun y => if α = 0 then (additiveChartExtension G).background (complexOrdinaryPart y) l else 0)
      ((T.test i).input z)) ≤ Cdom
    by_cases ha : α = 0
    · simp only [ha, ite_true]
      exact (hbgBound i sign₀ j₀ z hz l w hw).trans hMbC
    · simp only [ha, ite_false, complexIndependentJet_const_zero_local]
      simpa only [logPlusNorm, norm_zero, max_eq_left zero_le_one, Real.log_one] using
        (zero_le_one.trans hCdom)
  · intro i sign j z hz l w hw
    replace hz := sub i sign j hz
    rw [(hE i).background_jet sign j l w z (hpreimage i sign j z hz)]
    exact (hbgBound i sign j z hz l w hw).trans hMbC
  · intro i sign r hr z hz _ t ht hs w hw
    let rr : Inorm := ⟨r, hr⟩
    rw [chartNormalization_jet_eq_shift J (additiveMap_nodes_pos hmodel G) (Ev i)
      sign r (Db.normalization i sign r hr) w z hz]
    replace hz := sub i sign r.band hz
    have hb := hnorm rr ((T.test i).input z)
      (additivePrefix_plan_input_ordinaryBall hmodel X G word R O hO (T.test i) sign r.band z hz)
      t ht (fun l hl => (hscales i sign r.band z hz t hs).1 l (Fin.le_def.mpr hl))
      (fun l hl => (hscales i sign r.band z hz t hs).2 l (Fin.le_def.mpr hl)) w (hword w hw)
    exact hb.trans (by
      calc An rr + Bn rr * t ≤ Cdom + Cdom * t :=
            add_le_add (hnC rr).1 (mul_le_mul_of_nonneg_right (hnC rr).2 ht)
           _ = Cdom * (t + 1) := by ring)

/-- **Column certificates of the additive prefix jet** on every controlled family of every request
refined by a plan of the additive dispersal, at the frame overlay: every ready column after the
common start safe, with bounds carrying their cross control.
Source: `06-additive.tex:1209–1748`; `03-separation.tex:91–112,149–204`;
`04-calculus.tex:90–158,245–313`. -/
theorem additivePrefix_columnStructure (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) :
    NumericalChartColumnStructure
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G)
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word)) := by
  classical
  intro R O hO ι T hT hrooms Ev hEv
  let pd := additivePrefixData_mk hmodel X G word
  let J := additivePrefixJet hmodel X G word pd
  let W := (additivePrefixPlan hmodel X G word pd R).working
  let P := W.frameOverlay O
  let Tf := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  have hroom : P.ordinary.larger ⊆ (additiveChartExtension G).domain := by
    exact fun x hx => additiveRequestPlan_chart hmodel X G word (additiveChartData G) pd R
      (hO.2.2.2.2.2.2.2.2.2.2.2.2.1 hx)
  have hjets : ∃ M : ℝ, ∀ l, ∀ w ∈ P.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ P.ordinary.larger →
        ‖complexIndependentJet w
          (fun y => (additiveChartExtension G).background (complexOrdinaryPart y) l) x‖ ≤ M := by
    obtain ⟨M, hM⟩ := additivePrefixPlan_background_bounded hmodel X G word pd R
    exact ⟨M, fun l w hw x hx => hM l w hw x (hO.2.2.2.2.2.2.2.2.2.2.2.2.1 hx)⟩
  have hcut : ∀ c r, (J.cutoff c).domain r =
      {x | complexOrdinaryPart x ∈ (additiveChartExtension G).domain} := by
    intros
    rfl
  have hrep : ∀ c (t : FlagLift F), ∃ r, (J.cutoff c).tag r = t := by
    exact fun c t => ⟨t, rfl⟩
  have hval : ∀ c r s, (J.cutoff c).value r = (J.cutoff c).value s := by
    intros
    rfl
  have hp : (additivePrefixPlan hmodel X G word pd (R.frameOverlay O)).working = P :=
    additivePrefixPlan_frameOverlay hmodel X G word R O hO
  obtain ⟨H, expr, raw⟩ := additivePrefix_coverage hmodel X G word (R.frameOverlay O)
    Tf.commonBound (max Tf.bufferBound Tf.polylogBound) Tf.geometry_error
  have hc : ∀ i, ChartCovered J (Tf.test i) H := by
    have h : ∀ U : PacketTest F n b P, ChartTestRooms (additiveChartExtension G) U →
        U.geometry.constant ≤ Tf.commonBound →
        U.geometry.bufferPower ≤ max Tf.bufferBound Tf.polylogBound →
        U.geometry.polylogPower ≤ max Tf.bufferBound Tf.polylogBound →
        (∀ u, U.geometry.error.value u ≤ Tf.geometry_error.value u) → ChartCovered J U H := by
      rw [← hp]
      exact raw
    exact fun i => h (Tf.test i).errorFromStart
      (RequestBoundsRestriction.chartRooms_weaken (PacketRequest.frameOverlay_refines_right hO)
        (hrooms i)) (Tf.geometry_bound i)
      ((Tf.buffer_bound i).trans (le_max_left _ _))
      ((Tf.polylog_bound i).trans (le_max_right _ _)) (Tf.errorFromStart_error_le i)
  obtain ⟨whole, lifts, _, hwhole⟩ := exists_chartSeed_of_coverage J (additiveMap_nodes_pos hmodel G)
    Tf Ev H expr hc hroom (additivePrefix_raw_domain_retag hmodel X G word)
  choose Ev₀ hEv₀lift _bg _terminal preserve hEv₀rooms using fun i =>
    exists_evaluation_rawDomains_in_rooms_covered (whole i)
  have window : PacketFamilyCoverage Tf Ev₀ := by
    obtain ⟨H₀, listed, cover⟩ := hwhole
    exact ⟨H₀, listed, fun i z time => preserve i z (cover i z time)⟩
  choose Ev' hE _terminal' using fun i =>
    exists_chartReevaluation_with_terminalLift J (additiveMap_nodes_pos hmodel G) (Tf.test i) (Ev₀ i)
      (fun c r => (hcut c r).symm.subset) hrep hval
  have hrawRooms : ∀ i sign (j : Fin m) (α : Space j.val),
      (Ev' i).domain sign ⟨j.castSucc, α⟩ ⊆ ((Tf.test i).geometry.room sign j).domain := by
    intro i sign j α
    rw [(hE i).domain]
    exact hEv₀rooms i sign j α
  have hEv' : ∀ i, ChartBackgroundEvaluation J (additiveMap_nodes_pos hmodel G) (Ev' i) := by
    intro i
    exact ⟨(hEv i).1, fun l sign α w z hz => (hE i).backgroundRaw_jet l sign α w z hz⟩
  obtain ⟨Hextra, hHextra, hscale⟩ :=
    additivePrefix_overlayScaleDomination hmodel X G word R O hO T Ev₀ Ev' hE hrooms hrawRooms
  obtain ⟨B, hB, hBextra, covered⟩ :=
    additivePrefix_columnRawBounds_withThreshold hmodel X G word (R.frameOverlay O) P hp Tf Ev₀ Ev'
      (by intro e he; change e ∈ ([] : List (RateExpression m)) at he; simp at he)
      (fun i => RequestBoundsRestriction.chartRooms_weaken
        (PacketRequest.frameOverlay_refines_right hO) (      hrooms i)) hE window Hextra hHextra
  obtain ⟨Db, _, _, hsafe, hDb_threshold, _hDb_normalization, hcut_sources⟩ :=
    exists_chartBounds_of_rawBounds_provenance J
    (additiveMap_nodes_pos hmodel G) Tf Ev₀ Ev' hE hroom hjets B
    covered
    (additivePrefixPlan hmodel X G word pd R).backgroundTruncation
    (by
      intro l sign j t ht matchAt
      change (0 : ℝ) < max 0 t.budget + 1
      positivity)
    (additivePrefixPlan hmodel X G word pd R).backgroundTruncation_terms
  left
  refine ⟨Ev', fun i => (hE i).lift.trans ((hEv₀lift i).trans (lifts i)), hEv', Db, ?_, hcut_sources, hsafe hB⟩
  have hDb_ready : ∀ i u, Db.threshold.Ready (T.test i).path u →
      Hextra.Ready (T.test i).path u := by
    intro i u hready
    rw [hDb_threshold] at hready
    exact fun e he => hready e (hBextra e he)
  exact ⟨numericalChartFrameEnteringCosts_of_cutoff Tf Db hcut_sources, hscale Db hDb_ready⟩

end Hilbert16.AdditiveA

#print axioms Hilbert16.AdditiveA.additivePrefix_columnStructure
