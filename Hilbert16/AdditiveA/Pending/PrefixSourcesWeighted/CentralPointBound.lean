import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Pointwise growth of the central additive raw value -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Independent jets of a central additive raw value on its full domain have logarithmic size
bounded by an affine function of a common logarithmic bound for the retained scales.
The bound uses polynomial charge growth and Cauchy balls supplied by retained-scale motion.

Proof sketch: this is the statement of the private `additivePrefix_centralScaleBound`
(`Pending/PrefixColumnStructure.lean:70–259`, whose module cannot be imported here); copy its proof
verbatim (`X.jet_growth`, `additivePoint_motion_from_band`, `complexIndependentJet_bound_of_ball_local`,
`analyticAt_additiveChartPoint`, all available through `PrefixBands`).
Source: `06-additive.tex:1209–1230,1534–1550`; `04-calculus.tex:280–313`. -/
theorem additivePrefix_centralPointBound (hmodel : IsAdditiveModel model)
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

end Hilbert16.AdditiveA
