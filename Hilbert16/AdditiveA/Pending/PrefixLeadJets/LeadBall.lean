import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixBallPointMotion
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.InnerClockMotion
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.PlanInputOrdinaryRoom
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RetainedLogMotion
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ChargeDiffLower
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ChargeMassWeight
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ClockMargin
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.FringeModuli
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.FringePhase
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.InnerUnit
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterClockMotion
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterUnit
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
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
/-! # Small complex balls about the test inputs of the outer leading fringe -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem exists_log_lt_linear (s A c K : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r → s * Real.log (c * (1 + r) ^ 2) + K < A * r := by
  set δ : ℝ := A / (4 * (|s| + 1)) with hδ
  have hs1 : 0 < |s| + 1 := by positivity
  have hδpos : 0 < δ := by rw [hδ]; positivity
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (Real.isLittleO_log_id_atTop.bound hδpos)
  set R₀ : ℝ := max (max R₁ 1) (2 * (|s| * |Real.log c| + |K|) / A + 2) with hR₀
  refine ⟨R₀, le_trans zero_le_one ((le_max_right _ _).trans (le_max_left _ _)), fun r hr => ?_⟩
  have hr1 : 1 ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hrR₁ : R₁ ≤ 1 + r := by
    have := (le_max_left R₁ 1).trans ((le_max_left _ _).trans hr); linarith
  have hr2 : 2 * (|s| * |Real.log c| + |K|) / A + 2 ≤ r := (le_max_right _ _).trans hr
  have hpos : (0 : ℝ) < 1 + r := by linarith
  have hlog1 : Real.log (1 + r) ≤ δ * (1 + r) := by
    have h := hR₁ (1 + r) hrR₁
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos hpos] at h
    exact (le_abs_self _).trans h
  have hlog1' : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  have hsplit : Real.log (c * (1 + r) ^ 2) = Real.log c + 2 * Real.log (1 + r) := by
    rw [Real.log_mul hc.ne' (by positivity), Real.log_pow]; push_cast; ring
  rw [hsplit]
  have hb1 : s * (Real.log c + 2 * Real.log (1 + r)) ≤ |s| * |Real.log c| + 2 * |s| * (δ * (1 + r)) := by
    have h1 : s * (Real.log c + 2 * Real.log (1 + r)) ≤ |s| * |Real.log c + 2 * Real.log (1 + r)| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |Real.log c + 2 * Real.log (1 + r)| ≤ |Real.log c| + 2 * (δ * (1 + r)) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_nonneg hlog1']
      linarith
    calc s * (Real.log c + 2 * Real.log (1 + r)) ≤ |s| * |Real.log c + 2 * Real.log (1 + r)| := h1
      _ ≤ |s| * (|Real.log c| + 2 * (δ * (1 + r))) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |s| * |Real.log c| + 2 * |s| * (δ * (1 + r)) := by ring
  have hb2 : 2 * |s| * (δ * (1 + r)) ≤ A / 2 * (1 + r) := by
    have h : 2 * |s| * δ ≤ A / 2 := by
      rw [hδ]
      rw [show 2 * |s| * (A / (4 * (|s| + 1))) = A / 2 * (|s| / (|s| + 1)) by field_simp; ring]
      have : |s| / (|s| + 1) ≤ 1 := by rw [div_le_one hs1]; linarith
      nlinarith
    nlinarith
  have hb3 : |s| * |Real.log c| + |K| < A / 2 * (r - 1) := by
    have h := hr2
    have h' : 2 * (|s| * |Real.log c| + |K|) / A < r - 1 := by linarith
    rw [div_lt_iff₀ hA] at h'
    linarith
  have hK : K ≤ |K| := le_abs_self K
  nlinarith

set_option maxHeartbeats 8000000 in
/-- On the fringe of the outer leading band `i` of every test of a controlled family of the plan,
beyond one threshold of the family: the real part `r` of the leading scale is at least `M`, and on
a complex ball of radius `ρ ≥ (Cp (1 + r)^P)⁻¹` about the test input the ordinary part stays in the
ordinary ball, the clocks stay in the clock room with `|Q| > T₀`, the bounded point in the room,
the corrections `Θ_Q`, `Θ_q` below `1/8`, the principal logarithms of the clocks are the lifted
leading logarithms plus the unit logarithms, the outer leading logarithm moves by at most `1/64`,
`M r ≤ |Q| ≤ Cp (1 + r)^P`, and `Re (Q − q) ≥ A₀ r − S r / sw − Kq`, where `S` is the mass of the
later coefficients of the charge shift and `sw` the side weight of the test.
Source: `06-additive.tex:1300–1365`; `07-regular.tex:449–457,528–557`; `02-flags.tex:581–634`. -/
theorem additive_leadFringe_ball (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hT : T.Covers
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (sign : Bool) (M T₀ : ℝ) :
    ∃ (H₀ : RateThreshold m) (Kq Cp : ℝ) (P : ℕ),
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i' z, z ∈ ((T.test i').geometry.room sign (additiveOuterLeadNode hmodel G)).fringe →
        H₀.Ready (T.test i').path z.re →
        M ≤ (((T.test i').geometry.determination sign (additiveOuterLeadNode hmodel G)).scale
            (additiveOuterLeadNode hmodel G) z).re ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
          1 / ρ ≤ Cp * (1 + (((T.test i').geometry.determination sign
            (additiveOuterLeadNode hmodel G)).scale (additiveOuterLeadNode hmodel G) z).re) ^ P ∧
          ∀ y ∈ Metric.ball ((T.test i').input z) ρ,
            complexOrdinaryPart y ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) ∧
            (chartClock0Val G y, chartClock1Val G y) ∈
              additiveAClockRoom X.threshold X.slope X.angle sign ∧
            T₀ < ‖chartClock1Val G y‖ ∧
            chartBoundedOrd G (complexOrdinaryPart y) ∈ X.room ∧
            ‖additiveThetaQ hmodel G (additiveGeomPoint hmodel X G y)‖ < 1 / 8 ∧
            ‖additiveThetaInner G (additiveGeomPoint hmodel X G y)‖ < 1 / 8 ∧
            chartClock1Val G y ≠ 0 ∧
            Complex.log (chartClock1Val G y) = outerLeadLog hmodel G y +
              Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G y)) ∧
            (∀ r0, G.clockExpression 0 = .primary r0 → chartClock0Val G y ≠ 0 ∧
              Complex.log (chartClock0Val G y) = innerLeadLog G r0 y +
                Complex.log (1 + additiveThetaInner G (additiveGeomPoint hmodel X G y))) ∧
            ‖outerLeadLog hmodel G y - outerLeadLog hmodel G ((T.test i').input z)‖ ≤ 1 / 64 ∧
            M * (((T.test i').geometry.determination sign (additiveOuterLeadNode hmodel G)).scale
              (additiveOuterLeadNode hmodel G) z).re ≤ ‖chartClock1Val G y‖ ∧
            ‖chartClock1Val G y‖ ≤ Cp * (1 + (((T.test i').geometry.determination sign
              (additiveOuterLeadNode hmodel G)).scale (additiveOuterLeadNode hmodel G) z).re) ^ P ∧
            additiveOuterLeadCoeff hmodel G * (((T.test i').geometry.determination sign
                (additiveOuterLeadNode hmodel G)).scale (additiveOuterLeadNode hmodel G) z).re -
              (∑ u : Fin m, if additiveOuterLeadNode hmodel G < u then
                |chargeBaseShift hmodel G u| else 0) *
                (((T.test i').geometry.determination sign (additiveOuterLeadNode hmodel G)).scale
                  (additiveOuterLeadNode hmodel G) z).re / (T.test i').geometry.sideWeight - Kq ≤
              (chartClock1Val G y - chartClock0Val G y).re := by
  classical
  set i := additiveOuterLeadNode hmodel G with hidef
  set E := additiveChartExtension G with hEdef
  set A₀ : ℝ := additiveOuterLeadCoeff hmodel G with hA₀def
  have hA₀ : 0 < A₀ := additiveOuterLeadCoeff_pos hmodel G
  have hρo : 0 < additiveOrdRadius X G := additiveOrdRadius_pos X G
  set S : ℝ := ∑ u : Fin m, if i < u then |chargeBaseShift hmodel G u| else 0 with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun u _ => by split_ifs <;> positivity
  have hi_nf : i ∉ Set.range F.freeNode :=
    primaryLead_not_free_local (G.primary (additiveOuterPrimaryIndex hmodel G))
  -- the units of the two clocks
  obtain ⟨DQ, MQ, hDQ, hMQ, hunitQ⟩ := additive_outerUnit_of_scales hmodel X G
  obtain ⟨Dq, Mq, Cq, hDq, hMq, hCq, hunitq⟩ : ∃ Dq Mq Cq : ℝ, 1 ≤ Dq ∧ 1 ≤ Mq ∧ 0 ≤ Cq ∧
      ∀ r0 (_hc : G.clockExpression 0 = .primary r0) (y : ComplexSpace (n + k)),
        complexOrdinaryPart y ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
        (∀ c' : Fin m, primaryLead (G.primary r0) < c' →
          Dq * ‖flagScales E y c'‖ ≤ ‖flagScales E y (primaryLead (G.primary r0))‖) →
        Mq ≤ ‖flagScales E y (primaryLead (G.primary r0))‖ →
        |(nodeScaleLog E (primaryLead (G.primary r0)) y).im| ≤ 5 / 2 →
        ‖additiveThetaInner G (additiveGeomPoint hmodel X G y)‖ < 1 / 8 ∧
        chartClock0Val G y ≠ 0 ∧
        Complex.log (chartClock0Val G y) = innerLeadLog G r0 y +
          Complex.log (1 + additiveThetaInner G (additiveGeomPoint hmodel X G y)) ∧
        ‖chartClock0Val G y‖ ≤ Cq * ‖flagScales E y (primaryLead (G.primary r0))‖ := by
    cases hc : G.clockExpression 0 with
    | ordinary v =>
        exact ⟨1, 1, 0, le_rfl, le_rfl, le_rfl, fun r0 hc' => by cases hc'⟩
    | primary r1 =>
        obtain ⟨D₀, M₀, h1, h2, h⟩ := additive_innerUnit_of_scales hmodel X G hc
        have hA1 : 0 < (G.primary r1).coefficient (primaryLead (G.primary r1)) :=
          (Classical.choose_spec (G.primary r1).positive_leading).1
        refine ⟨D₀, M₀, 2 * (G.primary r1).coefficient (primaryLead (G.primary r1)), h1, h2,
          by positivity, ?_⟩
        intro r0 hc'
        cases hc'
        exact h
  -- the motion constants
  obtain ⟨LQ, hLQ0, hLQ⟩ := chartClock1Val_lipschitz_retained hmodel X G
  have hlow0 : ∀ l : Fin m, l.val < i.val →
      clockCoefficients_local (G.clockExpression 0) l = 0 := by
    intro l hl
    cases hc : G.clockExpression 0 with
    | ordinary v => rfl
    | primary r0 =>
        have hil := (inner_retirement_order_local hmodel G hc).1
        exact (Classical.choose_spec (G.primary r0).positive_leading).2 l
          (lt_trans (Fin.lt_def.mpr hl) hil)
  obtain ⟨Lq, hLq0, hLq⟩ := chartClock0Val_lipschitz_retained X G i.val hlow0
  obtain ⟨Li, hLi0, hLi⟩ := nodeScaleLog_lipschitz_retained X G i.val i
    (outerLead_coeff_pos_local hmodel G).2.le
  obtain ⟨Ll, hLl0, hLl⟩ : ∃ Ll : ℝ, 0 ≤ Ll ∧ ∀ r0, G.clockExpression 0 = .primary r0 →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
        complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
        ‖nodeScaleLog E (primaryLead (G.primary r0)) x -
            nodeScaleLog E (primaryLead (G.primary r0)) x₀‖ ≤
          Ll * (‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
            ∑ l : Fin m, if i.val ≤ l.val then ‖flagScales E x l - flagScales E x₀ l‖ else 0) := by
    cases hc : G.clockExpression 0 with
    | ordinary v => exact ⟨0, le_rfl, fun r0 hc' => by cases hc'⟩
    | primary r1 =>
        obtain ⟨-, -, hssl, -, -⟩ := inner_retirement_order_local hmodel G hc
        have hu : i.val ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r1))) :=
          le_trans (outerLead_coeff_pos_local hmodel G).2.le hssl
        obtain ⟨L, hL0, hL⟩ := nodeScaleLog_lipschitz_retained X G i.val (primaryLead (G.primary r1)) hu
        exact ⟨L, hL0, fun r0 hc' => by cases hc'; exact hL⟩
  obtain ⟨C₀, hC₀, hmot⟩ := additiveGeom_point_motion hmodel X G
  obtain ⟨Kd, hKd0, hdiff⟩ := chargeDiff_re_lower hmodel X G
  obtain ⟨η, Hc, hη, hHc, hmargin⟩ := additive_leadFringe_clockMargin hmodel X G word R' T hrooms sign
  set K₀ : ℝ := |(clockOrdinaryPart_local (G.clockExpression 0)) b| + 1 with hK₀def
  have hK₀ : 0 ≤ K₀ := by rw [hK₀def]; positivity
  -- the motion tolerance
  set Lsum : ℝ := LQ + Lq + Li + Ll + 1 with hLsumdef
  have hLsum : 1 ≤ Lsum := by rw [hLsumdef]; linarith
  set ηm : ℝ := min η 1 / 64 with hηmdef
  have hηm : 0 < ηm := by rw [hηmdef]; exact div_pos (lt_min hη one_pos) (by norm_num)
  have hηm_η : ηm ≤ η := by
    rw [hηmdef]; have := min_le_left η 1; have := lt_min hη one_pos; linarith
  have hηm_1 : ηm ≤ 1 / 64 := by
    rw [hηmdef]; have := min_le_right η 1; linarith
  set ε : ℝ := min 1 (ηm / (Lsum * ((m : ℝ) + 1))) with hεdef
  have hε : 0 < ε := lt_min one_pos (div_pos hηm (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεL : Lsum * (((m : ℝ) + 1) * ε) ≤ ηm := by
    have h := min_le_right 1 (ηm / (Lsum * ((m : ℝ) + 1)))
    rw [← hεdef] at h
    have hpos : 0 < Lsum * ((m : ℝ) + 1) := by positivity
    calc Lsum * (((m : ℝ) + 1) * ε) = (Lsum * ((m : ℝ) + 1)) * ε := by ring
      _ ≤ (Lsum * ((m : ℝ) + 1)) * (ηm / (Lsum * ((m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h hpos.le
      _ = ηm := by field_simp
  -- thresholds
  obtain ⟨Rlog, hRlog0, hRlog⟩ := exists_log_lt_linear X.slope ((3 / 4) * A₀) (4 * A₀) (Kd + 1)
    (by positivity) (by positivity)
  set Mbig : ℝ := max (max (max (2 * DQ + 2) (MQ + 1)) (max (2 * Dq + 2) (Mq + 1)))
    (max (16 * (Cq + K₀ + 1) / A₀ + 2) (2 * (|T₀| + 1) / A₀ + 2)) with hMbigdef
  set MA : ℝ := max (max (max M 1) Rlog) Mbig with hMAdef
  set DA : ℝ := max (max (2 * DQ) (2 * Dq)) (32 * Cq / A₀ + 1) with hDAdef
  set MP : ℝ := 4 * |M| / A₀ + 2 with hMPdef
  obtain ⟨Hm, hHm, hmod⟩ := additive_leadFringe_moduli hmodel X G word R' T hrooms sign MA DA
  obtain ⟨Hp, hHp, hphase⟩ := additive_leadFringe_phase hmodel X G word R' T hrooms sign MP
  set Kq : ℝ := Kd + 1 with hKqdef
  set P : ℕ := 2 * (m + 1) with hPdef
  set Cp : ℝ := C₀ ^ (m + 1) / ε + 4 * A₀ + 1 with hCpdef
  refine ⟨⟨Hm.comparisons ++ (Hp.comparisons ++ Hc.comparisons)⟩, Kq, Cp, P, ?_, ?_⟩
  · intro e he
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · exact hHm e he
    · exact hHp e he
    · exact hHc e he
  intro i' z hz hready
  have hrm : Hm.Ready (T.test i').path z.re := fun e he => hready e (List.mem_append_left _ he)
  have hrp : Hp.Ready (T.test i').path z.re := fun e he =>
    hready e (List.mem_append_right _ (List.mem_append_left _ he))
  have hrc : Hc.Ready (T.test i').path z.re := fun e he =>
    hready e (List.mem_append_right _ (List.mem_append_right _ he))
  obtain ⟨hdet, hrMA, hZi_sq, hratio, hbig, hrepos, hside⟩ := hmod i' z hz hrm
  obtain ⟨hMPr, hph⟩ := hphase i' z hz hrp
  obtain ⟨hmQ, hmq⟩ := hmargin i' z hz hrc
  set x₀ := (T.test i').input z with hx₀
  set r : ℝ := (flagScales E x₀ i).re with hrdef
  have hr_eq : (((T.test i').geometry.determination sign i).scale i z).re = r := by
    rw [hrdef, hdet i]
  rw [hr_eq]
  have hMA1 : max (max M 1) Rlog ≤ MA := le_max_left _ _
  have hMAbig : Mbig ≤ MA := le_max_right _ _
  have hrM : M ≤ r := ((le_max_left M 1).trans ((le_max_left _ _).trans hMA1)).trans hrMA
  have hr1 : 1 ≤ r := ((le_max_right M 1).trans ((le_max_left _ _).trans hMA1)).trans hrMA
  have hrlog : Rlog ≤ r := ((le_max_right _ _).trans hMA1).trans hrMA
  have hr0 : 0 ≤ r := by linarith
  -- the leading scale is large
  set a₀ : ℝ := ‖flagScales E x₀ i‖ with ha₀def
  have ha₀big : Mbig ≤ a₀ := hMAbig.trans ((hbig i le_rfl))
  have hMb1 : max (max (2 * DQ + 2) (MQ + 1)) (max (2 * Dq + 2) (Mq + 1)) ≤ Mbig := le_max_left _ _
  have hMb2 : max (16 * (Cq + K₀ + 1) / A₀ + 2) (2 * (|T₀| + 1) / A₀ + 2) ≤ Mbig := le_max_right _ _
  have hbDQ : 2 * DQ + 2 ≤ Mbig := (le_max_left _ _).trans ((le_max_left _ _).trans hMb1)
  have hbMQ : MQ + 1 ≤ Mbig := (le_max_right _ _).trans ((le_max_left _ _).trans hMb1)
  have hbDq : 2 * Dq + 2 ≤ Mbig := (le_max_left _ _).trans ((le_max_right _ _).trans hMb1)
  have hbMq : Mq + 1 ≤ Mbig := (le_max_right _ _).trans ((le_max_right _ _).trans hMb1)
  have hbCq : 16 * (Cq + K₀ + 1) ≤ A₀ * (a₀ - 2) := by
    have h := (le_max_left _ _).trans (hMb2.trans ha₀big)
    have h' : 16 * (Cq + K₀ + 1) / A₀ ≤ a₀ - 2 := by linarith
    have h'' := (div_le_iff₀ hA₀).mp h'
    linarith
  have hbT : 2 * (|T₀| + 1) ≤ A₀ * (a₀ - 2) := by
    have h := (le_max_right _ _).trans (hMb2.trans ha₀big)
    have h' : 2 * (|T₀| + 1) / A₀ ≤ a₀ - 2 := by linarith
    have h'' := (div_le_iff₀ hA₀).mp h'
    linarith
  have hDA1 : 2 * DQ ≤ DA := (le_max_left _ _).trans (le_max_left _ _)
  have hDA2 : 2 * Dq ≤ DA := (le_max_right _ _).trans (le_max_left _ _)
  have hDA3 : 32 * Cq / A₀ + 1 ≤ DA := le_max_right _ _
  have hDA3' : 32 * Cq ≤ A₀ * DA := by
    have h : 32 * Cq / A₀ ≤ DA := by linarith
    have h' := (div_le_iff₀ hA₀).mp h
    linarith
  have hDA_one : 1 ≤ DA := by linarith
  -- the radius
  set W : ℝ := (1 + r) ^ 2 with hWdef
  have hW1 : 1 ≤ W := one_le_pow₀ (by linarith)
  have hZlW : ∀ l : Fin m, i.val ≤ l.val → ‖flagScales E x₀ l‖ ≤ W := by
    intro l hl
    rcases eq_or_lt_of_le (Fin.le_iff_val_le_val.mpr hl) with h | h
    · rw [← h]; exact hZi_sq
    · have h1 := hratio i l le_rfl h
      have h2 : ‖flagScales E x₀ l‖ ≤ a₀ := by nlinarith [norm_nonneg (flagScales E x₀ l)]
      exact h2.trans hZi_sq
  have hord0 : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) :=
    additivePrefix_plan_input_ordinaryBall hmodel X G word R' _ (PacketRequest.refines_refl _)
      (T.test i') sign i z hz.1
  have hord0' : complexOrdinaryPart x₀ ∈
      Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith) hord0
  have hCW : 1 ≤ C₀ * W := one_le_mul_of_one_le_of_one_le hC₀ hW1
  set ρ : ℝ := ε / (C₀ * W) ^ (m + 1) with hρdef
  have hpowpos : 0 < (C₀ * W) ^ (m + 1) := pow_pos (by linarith) _
  have hρpos : 0 < ρ := div_pos hε hpowpos
  have hρ1 : ρ ≤ 1 := by
    rw [hρdef, div_le_one hpowpos]
    exact hε1.trans (one_le_pow₀ hCW)
  have hPW : W ≤ (1 + r) ^ P := by
    rw [hWdef]
    exact pow_le_pow_right₀ (by linarith) (by rw [hPdef]; omega)
  have h4Cp : 4 * A₀ ≤ Cp := by
    have : 0 ≤ C₀ ^ (m + 1) / ε := by positivity
    rw [hCpdef]; linarith
  refine ⟨hrM, ρ, hρpos, hρ1, ?_, ?_⟩
  · -- the inverse radius
    have h1 : 1 / ρ = C₀ ^ (m + 1) / ε * W ^ (m + 1) := by
      rw [hρdef, one_div_div, mul_pow]; ring
    have h2 : W ^ (m + 1) = (1 + r) ^ P := by rw [hWdef, ← pow_mul]
    rw [h1, h2]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : 0 ≤ 4 * A₀ := by positivity
    rw [hCpdef]; linarith
  intro y hy
  have hdist : ‖y - x₀‖ < ε / (C₀ * W) ^ (m + 1) := by
    rw [← dist_eq_norm]; exact Metric.mem_ball.mp hy
  obtain ⟨hy32, hyord, hyZ, -⟩ := hmot i.val W ε hW1 hε hε1 x₀ y hord0 hZlW hdist
  -- the total motion
  set ms : ℝ := ‖complexOrdinaryPart y - complexOrdinaryPart x₀‖ +
    ∑ l : Fin m, (if i.val ≤ l.val then ‖flagScales E y l - flagScales E x₀ l‖ else 0) with hmsdef
  have hms0 : 0 ≤ ms := by
    rw [hmsdef]
    exact add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun l _ => by split_ifs <;> positivity)
  have hms : ms ≤ ((m : ℝ) + 1) * ε := by
    have h1 : ∑ l : Fin m, (if i.val ≤ l.val then ‖flagScales E y l - flagScales E x₀ l‖ else 0) ≤
        ∑ _l : Fin m, ε := Finset.sum_le_sum fun l _ => by
      split_ifs with h
      · exact hyZ l h
      · exact hε.le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [hmsdef]; nlinarith
  have hmotL : ∀ L : ℝ, 0 ≤ L → L ≤ Lsum → L * ms ≤ ηm := fun L hL0 hL =>
    (mul_le_mul hL hms hms0 (by linarith)).trans hεL
  have hΔQ : ‖chartClock1Val G y - chartClock1Val G x₀‖ ≤ ηm :=
    (hLQ x₀ y hord0' hy32).trans (hmotL LQ hLQ0 (by rw [hLsumdef]; linarith))
  have hΔq : ‖chartClock0Val G y - chartClock0Val G x₀‖ ≤ ηm :=
    (hLq x₀ y hord0' hy32).trans (hmotL Lq hLq0 (by rw [hLsumdef]; linarith))
  have hΔi : ‖nodeScaleLog E i y - nodeScaleLog E i x₀‖ ≤ ηm :=
    (hLi x₀ y hord0' hy32).trans (hmotL Li hLi0 (by rw [hLsumdef]; linarith))
  have hZup : ∀ l : Fin m, i.val ≤ l.val → ‖flagScales E y l‖ ≤ ‖flagScales E x₀ l‖ + 1 := by
    intro l hl
    have h1 := hyZ l hl
    have h2 := norm_sub_norm_le (flagScales E y l) (flagScales E x₀ l)
    linarith
  have hZlo : ∀ l : Fin m, i.val ≤ l.val → ‖flagScales E x₀ l‖ - 1 ≤ ‖flagScales E y l‖ := by
    intro l hl
    have h1 := hyZ l hl
    have h2 := norm_sub_norm_le (flagScales E x₀ l) (flagScales E y l)
    rw [norm_sub_rev] at h1
    linarith
  -- the outer unit at `y`
  have hratQ : ∀ c' : Fin m, i < c' →
      DQ * ‖flagScales (additiveChartExtension G) y c'‖ ≤
        ‖flagScales (additiveChartExtension G) y i‖ := by
    intro c' hc'
    have h1 := hratio i c' le_rfl hc'
    have h2 := hZup c' (le_of_lt hc')
    have h3 := hZlo i le_rfl
    have h4 : DQ * ‖flagScales E x₀ c'‖ ≤ a₀ / 2 := by nlinarith [norm_nonneg (flagScales E x₀ c')]
    have h5 : DQ * ‖flagScales E y c'‖ ≤ DQ * (‖flagScales E x₀ c'‖ + 1) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    change DQ * ‖flagScales E y c'‖ ≤ ‖flagScales E y i‖
    nlinarith
  have hsizeQ : MQ ≤ ‖flagScales (additiveChartExtension G) y i‖ := by
    have h3 := hZlo i le_rfl
    change MQ ≤ ‖flagScales E y i‖
    linarith
  have hphQ : |(nodeScaleLog (additiveChartExtension G) i y).im| ≤ 5 / 2 := by
    have h1 := hph i le_rfl hi_nf
    have h2 : |(nodeScaleLog E i y - nodeScaleLog E i x₀).im| ≤ ηm :=
      (Complex.abs_im_le_norm _).trans hΔi
    rw [Complex.sub_im] at h2
    change |(nodeScaleLog E i y).im| ≤ 5 / 2
    have := abs_sub_abs_le_abs_sub (nodeScaleLog E i y).im (nodeScaleLog E i x₀).im
    linarith
  obtain ⟨hθQ, hQne, hQlog, hQlow, hQup⟩ := hunitQ y hy32 hratQ hsizeQ hphQ
  have hQlow' : A₀ / 2 * (a₀ - 1) ≤ ‖chartClock1Val G y‖ := by
    have h3 := hZlo i le_rfl
    have h4 : A₀ / 2 * (a₀ - 1) ≤ A₀ / 2 * ‖flagScales E y i‖ :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    exact h4.trans hQlow
  have hQup' : ‖chartClock1Val G y‖ ≤ 4 * A₀ * W := by
    have h3 := hZup i le_rfl
    have h4 : 2 * A₀ * ‖flagScales E y i‖ ≤ 2 * A₀ * (a₀ + 1) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : a₀ + 1 ≤ 2 * W := by linarith [hZi_sq]
    nlinarith
  have hy4 : complexOrdinaryPart y ∈ Metric.ball (complexify b) (4 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith) hy32
  have htarget := ball_four_additiveOrdRadius_subset X G hy4
  have hcQ : chartClock1Val G y ∈ Metric.closedBall (chartClock1Val G x₀) η := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hΔQ.trans hηm_η
  have hQroom := hmQ hcQ
  -- the inner clock at `y`
  have hinner : ‖additiveThetaInner G (additiveGeomPoint hmodel X G y)‖ < 1 / 8 ∧
      (∀ r0, G.clockExpression 0 = .primary r0 → chartClock0Val G y ≠ 0 ∧
        Complex.log (chartClock0Val G y) = innerLeadLog G r0 y +
          Complex.log (1 + additiveThetaInner G (additiveGeomPoint hmodel X G y))) ∧
      chartClock0Val G y ∈ additiveInnerRoom X.threshold X.angle sign ∧
      4 * ‖chartClock0Val G y‖ < ‖chartClock1Val G y‖ := by
    cases hc : G.clockExpression 0 with
    | ordinary v =>
        have hq_eq := chartClock0Val_ordinary G hc y
        have hθ0 : additiveThetaInner G (additiveGeomPoint hmodel X G y) = 0 := by
          simp only [additiveThetaInner, hc]
        have hy2 : complexOrdinaryPart y ∈ additiveGeomOrdDomain X G :=
          Metric.ball_subset_ball (by linarith) hy32
        have hroom := (ordinary_clock0_mem_innerRoom_on_geomOrd X G hc sign hy2).1
        have hqb : ‖chartClock0Ord G (complexOrdinaryPart y)‖ < K₀ := by
          exact htarget.2.2.1
        refine ⟨(by rw [hθ0, norm_zero]; norm_num), (fun r0 hc' => by cases hc'),
          (by rw [hq_eq]; exact hroom), ?_⟩
        rw [hq_eq]
        nlinarith
    | primary r0 =>
        have hil : i < primaryLead (G.primary r0) := (inner_retirement_order_local hmodel G hc).1
        have hl_nf : primaryLead (G.primary r0) ∉ Set.range F.freeNode :=
          primaryLead_not_free_local _
        set l := primaryLead (G.primary r0) with hldef
        have hli : i.val ≤ l.val := (Fin.lt_def.mp hil).le
        have hal : MA ≤ ‖flagScales E x₀ l‖ := hbig l hil.le
        have hratq : ∀ c' : Fin m, l < c' → Dq * ‖flagScales E y c'‖ ≤ ‖flagScales E y l‖ := by
          intro c' hc'
          have h1 := hratio l c' hil.le hc'
          have h2 := hZup c' (le_trans hli (Fin.lt_def.mp hc').le)
          have h3 := hZlo l hli
          have h4 : Dq * ‖flagScales E x₀ c'‖ ≤ ‖flagScales E x₀ l‖ / 2 := by
            nlinarith [norm_nonneg (flagScales E x₀ c')]
          have h5 : Dq * ‖flagScales E y c'‖ ≤ Dq * (‖flagScales E x₀ c'‖ + 1) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
          nlinarith
        have hsizeq : Mq ≤ ‖flagScales E y l‖ := by
          have h3 := hZlo l hli
          linarith
        have hphq : |(nodeScaleLog E l y).im| ≤ 5 / 2 := by
          have h1 := hph l hil.le hl_nf
          have hΔl : ‖nodeScaleLog E l y - nodeScaleLog E l x₀‖ ≤ ηm :=
            (hLl r0 hc x₀ y hord0' hy32).trans (hmotL Ll hLl0 (by rw [hLsumdef]; linarith))
          have h2 : |(nodeScaleLog E l y - nodeScaleLog E l x₀).im| ≤ ηm :=
            (Complex.abs_im_le_norm _).trans hΔl
          rw [Complex.sub_im] at h2
          have := abs_sub_abs_le_abs_sub (nodeScaleLog E l y).im (nodeScaleLog E l x₀).im
          linarith
        obtain ⟨hθq, hqne, hqlog, hqb⟩ := hunitq r0 hc y hy32 hratq hsizeq hphq
        have hcq : chartClock0Val G y ∈ Metric.closedBall (chartClock0Val G x₀) η := by
          rw [Metric.mem_closedBall, dist_eq_norm]; exact hΔq.trans hηm_η
        refine ⟨hθq, fun r0' hc' => ?_, hmq r0 hc hcq, ?_⟩
        · cases hc'
          exact ⟨hqne, hqlog⟩
        · have h1 := hratio i l le_rfl hil
          have h2 := hZup l hli
          have h3 : 32 * Cq * ‖flagScales E x₀ l‖ ≤ A₀ * a₀ := by
            have h4 : 32 * Cq * ‖flagScales E x₀ l‖ ≤ A₀ * DA * ‖flagScales E x₀ l‖ :=
              mul_le_mul_of_nonneg_right hDA3' (norm_nonneg _)
            have h5 : A₀ * (DA * ‖flagScales E x₀ l‖) ≤ A₀ * a₀ := mul_le_mul_of_nonneg_left h1 hA₀.le
            nlinarith
          have h6 : ‖chartClock0Val G y‖ ≤ Cq * (‖flagScales E x₀ l‖ + 1) :=
            hqb.trans (mul_le_mul_of_nonneg_left h2 hCq)
          nlinarith
  obtain ⟨hθq, hqbranch, hqroom, hq4⟩ := hinner
  -- the charge exponent
  have hsw0 : 0 < (T.test i').geometry.sideWeight := (T.test i').geometry.sideWeight_positive
  have hdiff0 := hdiff (T.test i').geometry.sideWeight x₀ hsw0 hord0' hrepos hside
  have hdiffy : (chartClock1Val G x₀ - chartClock0Val G x₀).re - 2 * ηm ≤
      (chartClock1Val G y - chartClock0Val G y).re := by
    have h1 : ‖(chartClock1Val G y - chartClock0Val G y) -
        (chartClock1Val G x₀ - chartClock0Val G x₀)‖ ≤ 2 * ηm := by
      have : (chartClock1Val G y - chartClock0Val G y) -
          (chartClock1Val G x₀ - chartClock0Val G x₀) =
          (chartClock1Val G y - chartClock1Val G x₀) -
            (chartClock0Val G y - chartClock0Val G x₀) := by ring
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith)
    have h2 := Complex.abs_re_le_norm ((chartClock1Val G y - chartClock0Val G y) -
        (chartClock1Val G x₀ - chartClock0Val G x₀))
    rw [Complex.sub_re] at h2
    have := (abs_le.mp (h2.trans h1)).1
    linarith
  have hmass := chargeMass_le_sideWeight hmodel X G word R' (T.test i')
  have hSr : S * r / (T.test i').geometry.sideWeight ≤ A₀ / 4 * r := by
    rw [div_le_iff₀ hsw0]
    have : 4 * S ≤ A₀ * (T.test i').geometry.sideWeight := hmass
    nlinarith
  have hre_y : A₀ * r - S * r / (T.test i').geometry.sideWeight - Kq ≤
      (chartClock1Val G y - chartClock0Val G y).re := by
    rw [hKqdef]; linarith
  -- the logarithmic slope condition
  have hQpos : 0 < ‖chartClock1Val G y‖ := norm_pos_iff.mpr hQne
  have hlogQ : Real.log ‖chartClock1Val G y‖ ≤ Real.log (4 * A₀ * (1 + r) ^ 2) := by
    apply Real.log_le_log hQpos
    rw [← hWdef]; exact hQup'
  have hslope0 : 0 ≤ X.slope := le_trans zero_le_one X.slope_large
  have hslope : X.slope * Real.log ‖chartClock1Val G y‖ <
      (chartClock1Val G y - chartClock0Val G y).re := by
    have h1 := hRlog r hrlog
    have h2 := mul_le_mul_of_nonneg_left hlogQ hslope0
    linarith
  refine ⟨hy32, ⟨hqroom.1, hq4, hslope, hqroom.2, hQroom.2⟩, ?_, htarget.1.2, hθQ, hθq, hQne, hQlog,
    hqbranch, ?_, ?_, ?_, hre_y⟩
  · -- the outer clock is large
    have h1 : |T₀| + 1 ≤ A₀ / 2 * (a₀ - 1) := by nlinarith
    have := le_abs_self T₀
    linarith
  · -- the motion of the leading logarithm
    have : outerLeadLog hmodel G y - outerLeadLog hmodel G x₀ =
        nodeScaleLog E i y - nodeScaleLog E i x₀ := by
      simp only [outerLeadLog]; ring
    rw [this]; exact hΔi.trans hηm_1
  · -- the outer clock dominates the leading real part
    have h1 : MP * r ≤ a₀ := hMPr
    have hA₀MP : A₀ * MP = 4 * |M| + 2 * A₀ := by rw [hMPdef]; field_simp
    have h2 : M * r ≤ |M| * r := mul_le_mul_of_nonneg_right (le_abs_self M) hr0
    have h3 : A₀ * (MP * r) ≤ A₀ * a₀ := mul_le_mul_of_nonneg_left h1 hA₀.le
    nlinarith
  · exact hQup'.trans (by
      have := mul_le_mul_of_nonneg_left hPW (by positivity : (0 : ℝ) ≤ 4 * A₀)
      have h2 : 4 * A₀ * (1 + r) ^ P ≤ Cp * (1 + r) ^ P :=
        mul_le_mul_of_nonneg_right h4Cp (by positivity)
      linarith)

end Hilbert16.AdditiveA
