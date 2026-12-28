import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixBallInfiniteInner
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.BinFamilyRoomCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.PrefixDomainCoverage
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.SideWeightLater
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.Retest.PrefixSupport
/-! # The later transition jets on the infinite-anchor bands of a primary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The infinite-anchor inner function of a primary inner clock is holomorphic on the wide room
with inner clock in the inner room of the charge data. -/
theorem analyticOnNhd_additiveInfiniteInner_innerRoom (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp B : ℕ) :
    AnalyticOnNhd ℂ (additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp B)
      {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧
        y.2.1 ∈ additiveInnerRoom X.threshold X.angle sign} := by
  intro y hy
  unfold additiveInfiniteInner
  have htarget := additiveGeomOrdDomain_subset_target X G hy.1.1
  have hroom_y : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
  have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveSmallArgs hmodel X G hy.1.1
      (lt_trans hy.1.2.1 (by norm_num)) (lt_trans hy.1.2.2.1 (by norm_num)))
  have htail : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        chargeTail (additiveSmallArgs hmodel X G (z.1, z.2.2))) y := by
    apply analyticAt_pi_iff.mpr
    intro idx
    fin_cases idx
    · exact (analyticAt_pi_iff.mp hargs) 2
    · exact (analyticAt_pi_iff.mp hargs) 3
    · exact (analyticAt_pi_iff.mp hargs) 4
  have htail_ball :
      chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2)) ∈ Metric.ball 0 X.radius := by
    have hb5 := hy.1.2.2.2
    rw [Metric.mem_ball, dist_zero_right] at hb5 ⊢
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_ |>.trans_lt hb5
    intro idx
    fin_cases idx
    · exact norm_le_pi_norm _ 2
    · exact norm_le_pi_norm _ 3
    · exact norm_le_pi_norm _ 4
  have hbnd : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => chartBoundedOrd G z.2.2) y :=
    analyticAt_comp_of (analyticAt_proj22_local y)
      (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
  have hq_snd : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => z.2.1) y :=
    analyticAt_comp_of (analyticAt_snd (p := y)) (analyticAt_fst (p := y.2))
  refine (analyticAt_largePrefactorUnit hmodel X G r0 π uExp vExp hy.1).mul
    (Finset.analyticAt_fun_sum _ fun jQ _ =>
      Finset.analyticAt_fun_sum _ fun κ0 _ =>
        Finset.analyticAt_fun_sum _ fun κ1 _ => ?_)
  have hinf := X.infinite_analytic word sign n' π jQ ![κ0, κ1]
    (y.2.1, chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2)),
      chartBoundedOrd G y.2.2) ⟨hy.2, htail_ball, hroom_y⟩
  exact ((((analyticAt_comp_of (hq_snd.prod (htail.prod hbnd)) hinf).mul
    (((analyticAt_pi_iff.mp hargs) 0).pow κ0)).mul
    (((analyticAt_pi_iff.mp hargs) 1).pow κ1)).mul
    ((analyticAt_invClockQ hmodel X G hy.1).pow jQ))

/-- The inner room of threshold `t + 1/2` and angle `3/4 a` lies in the inner room of threshold `t`
and angle `a`. -/
theorem additiveInnerRoom_threeQuarters_subset (X : AdditiveChargeData K model)
    (sign : Bool) :
    additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) sign ⊆
      additiveInnerRoom X.threshold X.angle sign := by
  rintro q ⟨h1, h2⟩
  have ha := X.angle_positive
  have hre : 0 < q.re := by linarith [X.threshold_large]
  refine ⟨by linarith, ?_⟩
  split_ifs at h2 ⊢
  · nlinarith
  · nlinarith

/-- A disc of radius `1/2` about a point of the margin inner room lies in the inner room of
threshold `t + 1/2` and angle `3/4 a`. -/
theorem additiveInnerRoom_ball_half_subset (X : AdditiveChargeData K model) (sign : Bool)
    {q₀ : ℂ} (hq₀ : q₀ ∈ additiveInnerRoom (additiveInnerMargin X) (X.angle / 2) sign) :
    Metric.ball q₀ (1 / 2) ⊆ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) sign := by
  intro q hq
  rw [Metric.mem_ball, dist_eq_norm] at hq
  have hre_n : |(q - q₀).re| ≤ ‖q - q₀‖ := Complex.abs_re_le_norm _
  have him_n : |(q - q₀).im| ≤ ‖q - q₀‖ := Complex.abs_im_le_norm _
  rw [Complex.sub_re] at hre_n
  rw [Complex.sub_im] at him_n
  have hre : |q.re - q₀.re| < 1 / 2 := lt_of_le_of_lt hre_n hq
  have him : |q.im - q₀.im| < 1 / 2 := lt_of_le_of_lt him_n hq
  obtain ⟨hr1, _⟩ := abs_lt.mp hre
  obtain ⟨hi1, hi2⟩ := abs_lt.mp him
  have ha := X.angle_positive
  have hM1 : X.threshold + 1 ≤ additiveInnerMargin X := le_max_left _ _
  have hM2 : 4 / X.angle + 2 ≤ additiveInnerMargin X := le_max_right _ _
  obtain ⟨hq₀re, hq₀im⟩ := hq₀
  have hq₀re' : 4 / X.angle + 2 < q₀.re := lt_of_le_of_lt hM2 hq₀re
  have h4 : X.angle * (4 / X.angle) = 4 := by field_simp
  have hre₀ : 4 + 2 * X.angle ≤ X.angle * q₀.re := by
    nlinarith [mul_le_mul_of_nonneg_left hq₀re'.le ha.le]
  have ht : X.threshold + 1 / 2 < q.re := by linarith
  refine ⟨ht, ?_⟩
  have k1 : X.angle * (-(1 / 2)) < X.angle * (q.re - q₀.re) :=
    mul_lt_mul_of_pos_left hr1 ha
  split_ifs at hq₀im ⊢ with hs
  · nlinarith
  · nlinarith


/-- The coefficients of a primary combination vanish below its leading index. -/
private theorem p3_coeff_eq_zero_of_lt_primaryLead {P : PrimaryCombination D} (u : Fin m)
    (hu : u < primaryLead P) : P.coefficient u = 0 :=
  (Classical.choose_spec P.positive_leading).2 u hu


/-- The real and imaginary parts of the chart clock of a primary inner clock move by a bounded
multiple of the ordinary and free motions from node `j` on. -/
theorem chartClock0Val_motion_primary (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) (j : ℕ)
    (hjl : j ≤ (primaryLead (G.primary r0)).val) :
    ∃ Lg : ℝ, 0 ≤ Lg ∧ ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      ‖chartClock0Val G x - chartClock0Val G x₀‖ ≤
        Lg * (‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
          ∑ l : Fin m, if j ≤ l.val then
            ‖flagScales (additiveChartExtension G) x l - flagScales (additiveChartExtension G) x₀ l‖
          else 0) := by
  have hρ := additiveOrdRadius_pos X G
  have hana : AnalyticOnNhd ℂ (chartClock0Ord G)
      (Metric.ball (complexify b) (4 * additiveOrdRadius X G)) := fun w hw =>
    analyticAt_chartClock0Ord G (ball_four_additiveOrdRadius_subset X G hw).1.1.1.1.2
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_on_double_ball_local hρ hana
  set S : ℝ := ∑ u : Fin m, |(G.primary r0).coefficient u| with hS_def
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun u _ => abs_nonneg _
  refine ⟨S + L, add_nonneg hS0 hL0, fun x₀ x hx₀ hx => ?_⟩
  have hx₀' : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith) hx₀
  have hx' : complexOrdinaryPart x ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith) hx
  have hsplit : chartClock0Val G x - chartClock0Val G x₀ =
      ∑ u : Fin m, ((G.primary r0).coefficient u : ℂ) *
        (flagScales (additiveChartExtension G) x u - flagScales (additiveChartExtension G) x₀ u) +
      (chartClock0Ord G (complexOrdinaryPart x) - chartClock0Ord G (complexOrdinaryPart x₀)) := by
    rw [chartClock0Val_eq_sum G x, chartClock0Val_eq_sum G x₀, hc]
    simp only [clockCoefficients_local, mul_sub, Finset.sum_sub_distrib]
    ring
  have hterm : ∀ u : Fin m,
      ‖((G.primary r0).coefficient u : ℂ) *
        (flagScales (additiveChartExtension G) x u - flagScales (additiveChartExtension G) x₀ u)‖ ≤
        S * (if j ≤ u.val then
          ‖flagScales (additiveChartExtension G) x u - flagScales (additiveChartExtension G) x₀ u‖
        else 0) := by
    intro u
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hu : (G.primary r0).coefficient u = 0
    · rw [hu, abs_zero, zero_mul]
      apply mul_nonneg hS0
      split_ifs <;> positivity
    · have hle : (primaryLead (G.primary r0)).val ≤ u.val := by
        by_contra hlt
        apply hu
        apply p3_coeff_eq_zero_of_lt_primaryLead
        exact Fin.lt_def.mpr (not_le.mp hlt)
      rw [if_pos (le_trans hjl hle)]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun v : Fin m => |(G.primary r0).coefficient v|)
          (fun v _ => abs_nonneg _) (Finset.mem_univ u)) (norm_nonneg _)
  have hSum : ‖∑ u : Fin m, ((G.primary r0).coefficient u : ℂ) *
      (flagScales (additiveChartExtension G) x u - flagScales (additiveChartExtension G) x₀ u)‖ ≤
      S * ∑ l : Fin m, (if j ≤ l.val then
        ‖flagScales (additiveChartExtension G) x l - flagScales (additiveChartExtension G) x₀ l‖
      else 0) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => hterm u
  have hC : ‖chartClock0Ord G (complexOrdinaryPart x) - chartClock0Ord G (complexOrdinaryPart x₀)‖ ≤
      L * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := hL _ _ hx₀' hx'
  have hSigNN : 0 ≤ ∑ l : Fin m, (if j ≤ l.val then
      ‖flagScales (additiveChartExtension G) x l - flagScales (additiveChartExtension G) x₀ l‖
    else 0) :=
    Finset.sum_nonneg fun l _ => by split_ifs <;> positivity
  have hΔ : 0 ≤ ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := norm_nonneg _
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hmain := add_le_add hSum hC
  nlinarith [mul_nonneg hS0 hΔ, mul_nonneg hL0 hSigNN, mul_nonneg hS0 hSigNN, mul_nonneg hL0 hΔ]

/-- A constant times the bin partition of unity. -/
theorem finsum_binBump_const_mul (u : ℝ) (A : ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * A) = A := by
  have h := finsum_binBump_mul u (fun _ : ℤ => A)
  have h1 := finsum_binBump_mul u (fun _ : ℤ => (1 : ℝ))
  have hone := finsum_binBump_eq_one u
  simp only [smul_eq_mul, mul_one] at h1
  rw [h1] at hone
  simp only [Complex.real_smul] at h
  rw [h, ← Finset.sum_mul, ← Complex.ofReal_sum, hone, Complex.ofReal_one, one_mul]


set_option maxHeartbeats 4000000 in
/-- Later transition jets on the infinite-anchor bands of a primary inner clock (`r < j`, `j + 1 ≤ l`): the
infinite-anchor kernels at both bands, with the inner clock in the parameter slot, which stays in the inner room
on the fringe balls. Source: `06-additive.tex:1385–1400`; `07-regular.tex:478–509,535–557`. -/
theorem later_jets_P3P3_proof (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions)
    (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word)) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (hlast : t.band.val + 1 < m) (hr : min (primaryLead (G.primary r0)).val (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0)))) < t.band.val) (hj : t.band.val + 1 ≤ (primaryLead (G.primary r0)).val) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  set P := additiveGeomPresentation hmodel X G with hPdef
  set n' := additiveCharge hmodel G t.prefixValues with hn'
  set tr := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht
    with htr
  have hrj : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) < t.band.val := by
    rcases Nat.lt_or_ge (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) with h | h
    · rw [min_eq_left h.le] at hr; omega
    · rw [min_eq_right h] at hr; exact hr
  have hjl : t.band.val ≤ (primaryLead (G.primary r0)).val := by omega
  have hnotmin : ¬ t.band.val ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) := by
    intro h; exact absurd (lt_of_le_of_lt h hr) (lt_irrefl _)
  have hQsub : additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) t.sign ⊆
      additiveInnerRoom X.threshold X.angle t.sign := additiveInnerRoom_threeQuarters_subset X t.sign
  set Bf : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => matchesBoundAux P t.band.val t.band.isLt.le
      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
        (largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2)) t.band.val + 1 with hBf
  have hUopen : IsOpen {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
      (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧ y.2.1 ∈ additiveInnerRoom X.threshold X.angle t.sign} :=
    ((isOpen_additiveGeomRoom_aux hmodel X G (1 / 8) X.radius (by norm_num)).preimage
      (continuous_fst.prodMk continuous_snd.snd)).inter
      ((isOpen_additiveInnerRoom_local X.threshold X.angle t.sign).preimage continuous_snd.fst)
  obtain ⟨Lg, hLg0, hmot⟩ := chartClock0Val_motion_primary X G r0 hc t.band.val hjl
  obtain ⟨Hc, hHc, hcov⟩ :=
    additive_band_prefixDomain_coverage hmodel X G word R' T hrooms t.sign t.band hband
  have hρo := additiveOrdRadius_pos X G
  refine later_jets_of_binned_family_room_fun hmodel X G word R' T hrooms t ht hlast.le
    (additiveTransitionFun hmodel X G word t tr.terms) (largeTermIndex X word t.sign n')
    (fun e => largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun e => largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun _ e => additiveInfiniteInner hmodel X G r0 word t.sign n' e.1
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Bf e))
    (fun _ => 0) (chartClock0Val G)
    (fun x hx => analyticAt_chartClock0Val G ((additiveGeomOrdDomain_subset_target X G hx).1.1))
    (fun _ => {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧
      y.2.1 ∈ additiveInnerRoom X.threshold X.angle t.sign}) (fun _ => hUopen)
    (fun _ y => chartClock0Val G y ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) t.sign)
    ?hgood (fun _ _ => analyticAt_const) ⟨0, le_rfl, fun _ _ _ _ => by simp⟩
    (fun e he => Set.mem_union_right _
      ⟨r0, t.sign, n', e.1, e.2.1, e.2.2, hc, (Finset.mem_sigma.mp he).1, rfl⟩)
    (fun e => analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun _ e => analyticOnNhd_additiveInfiniteInner_innerRoom hmodel X G r0 word t.sign n' e.1 _ _ _)
    ?hkbd
    (fun e he => laterTermLoss_le_sideWeight hmodel X G word R' t ht _
      (largeTerm_count_le hmodel X G word hc t e he))
    ?hroom (fun _ _ => 0) (fun _ _ _ _ _ _ _ _ _ => analyticAt_const)
    ⟨0, fun _ _ _ _ _ => ⟨0, le_rfl, by intros; simp⟩⟩ ?hid
  case hgood =>
    refine ⟨1 / (4 * (Lg + 1)), Hc, by positivity, hHc, ?_⟩
    intro i' z hz hready y hy32 hmotion
    obtain ⟨hdom, hball0⟩ := hcov i' z hz.1 hready
    have hmargin : chartClock0Val G ((T.test i').input z) ∈
        additiveInnerRoom (additiveInnerMargin X) (X.angle / 2) t.sign := by
      unfold additivePrefixDomain at hdom
      simp only [hc] at hdom
      rw [if_neg hnotmin, if_pos hjl] at hdom
      exact hdom.2.2
    have hx₀ : complexOrdinaryPart ((T.test i').input z) ∈
        Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) :=
      Metric.ball_subset_ball (by linarith) hball0
    have hd := hmot ((T.test i').input z) y hx₀ hy32
    have hlt : ‖chartClock0Val G y - chartClock0Val G ((T.test i').input z)‖ < 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hmotion hLg0
      have h2 : Lg * (1 / (4 * (Lg + 1))) < 1 / 2 := by
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    exact additiveInnerRoom_ball_half_subset X t.sign hmargin (by rw [Metric.mem_ball, dist_eq_norm]; exact hlt)
  case hkbd =>
    intro Y e _
    obtain ⟨M, c, hM, hc0, hb⟩ := exists_additiveInfiniteInner_bound hmodel X G r0 word t.sign n' e.1
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Bf e)
    refine ⟨M * (1 + max Y 0) ^ c, mul_nonneg hM (Real.rpow_nonneg (by linarith [le_max_right Y 0]) _), ?_⟩
    intro y p y' _ _ hmid _ hnorm _ hg _
    obtain ⟨r', hg'⟩ := hg
    refine (hb (y'.1, (chartClock0Val G y, y'.2)) hmid hg').trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM
    exact Real.rpow_le_rpow (by positivity) (by linarith [le_max_left Y 0]) hc0
  case hroom =>
    refine ⟨0, fun ρ hρ hρ1 r sw p y _ _ _ _ _ hpoly hcur _ _ _ _ hg => ?_⟩
    have hq : chartClock0Val G y ∈ additiveInnerRoom X.threshold X.angle t.sign := hQsub hg
    refine ⟨⟨?_, hq⟩, ⟨?_, hq⟩, fun y' hy'2 hy'd hy'l => ⟨?_, hq⟩⟩
    · refine additiveGeomMidRoom_subset_wideRoom hmodel X G (hpoly _ rfl fun u => ?_)
      rw [presentation_pointAt_succ_sub P t.band.val y u]
      split_ifs with hu
      · exact (hcur u hu).trans (by linarith)
      · rw [norm_zero]; exact hρ.le
    · refine additiveGeomMidRoom_subset_wideRoom hmodel X G (hpoly _ rfl fun u => ?_)
      rw [sub_self, norm_zero]; exact hρ.le
    · refine additiveGeomMidRoom_subset_wideRoom hmodel X G (hpoly y' hy'2 fun u => ?_)
      by_cases hu : P.Early (t.band.val + 1) u
      · exact hy'd u hu
      · rw [hy'l u hu, sub_self, norm_zero]; exact hρ.le
  case hid =>
    intro x _ hgx h0 h1
    obtain ⟨r', hg⟩ := hgx
    rw [additiveTransitionFun_P3_family hmodel X G word hc t hband hpres hrj hj hlast tr.terms
      (fun c hc' => ((tr.exact_terms c).mp hc').1) x h0 h1 (hQsub hg)]
    simp only [add_zero]
    rw [finsum_binBump_const_mul]

end Hilbert16.AdditiveA
