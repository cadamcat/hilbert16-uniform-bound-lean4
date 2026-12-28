import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseAnalytic
import Hilbert16.AdditiveB.Pending.ChargeRoomFacts
import Hilbert16.AdditiveB.Pending.WordJetAnalytic
import Hilbert16.AdditiveB.Pending.WordJetBound
import Hilbert16.AdditiveB.Pending.WordJetReal
import Hilbert16.AdditiveB.TerminalData
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Rooms and word jets of the residual charge data -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveAClockRoom additiveJetRoom subset_additiveJetRoom)

set_option maxHeartbeats 800000

/- Proof sketch. `F := additiveBChargeBase Pc C`, `U := additiveBChargeRoom C (3/2 …)` (open, real
points, and a ball margin `ρ` into the `7/4` room: `additiveBChargeRoom_facts`), `V_upper := {p |
(p.1, p.2.1) ∈ additiveWideClockRoom Pc.threshold Pc.slope Pc.angle upper ∧ p.2.2 ∈
additiveBChargeRoom C (7/4 …)}` (`F` analytic there: `additiveBChargeBase_analytic`).
(1) Clock margin: every point of `additiveAClockRoom θ₁ s₁ α₁ upper` has its ball of radius `1/8`
inside `additiveWideClockRoom Pc.threshold Pc.slope Pc.angle upper` (`Re` moves by `≤ 1/8 < 1`;
`4 ‖q‖ < ‖Q‖` with `‖q‖ > θ₁ ≥ 2` gives `3 ‖q'‖ < ‖Q'‖`; `Pc.slope log ‖Q'‖ < (Q' - q').re` from
`s₁ ≥ Pc.slope + 1` and `log ‖Q‖ ≥ log 8`; the angles from `2 α₁ ≤ Pc.angle` and `α₁ θ₁ ≥ 1`).
(2) Jet margin `r := min (1/8) ρ / 2`: every point of `additiveJetRoom r θ₁ s₁ α₁ U upper` has its
ball of radius `r` inside `V_upper` (`Metric.mem_thickening_iff`, the triangle inequality and (1);
verbatim the `hball_joint` step of `additiveA_chargeJetPart_of_wideExtension`,
`AdditiveA/ChargeParts.lean`). Fields: `jet := additiveWordJet (.additiveB S C) F`,
`jetMargin := r`; `jet_analytic` from `additiveWordJet_analytic` on `V_upper` and (2);
`jet_growth` from `additiveWordJet_bound` with `M := ‖S.stateCenter‖ + S.stateRadius`
(`Pc.trajectory_end`, `Pc.trajectory_room` at `τ = 1` on the record's domain) on the jet room with
radius `r` (2); take `C := max 1 bound`. `jet_real` from `additiveWordJet_real` with
`L x := (q, Q, complexify (withoutClocks x))` (ℝ-linear through `C.layout`), `K.domain` open
(`C.admitted`: strict inequalities in the layout), the real points in the jet room by
`subset_additiveJetRoom`, `hreal` from `Pc.real_identity` and
`additiveBComplexBounded C (complexify (withoutClocks x)) = (additiveBRealPoint C x).2.2`.
`real_clocks`: `C.threshold < q`, `4 q < Q` (`C.admitted`), `s₁ log Q < 3 Q / 4 < Q - q` by `hlog`,
real parts positive and imaginary parts zero for the angles. -/
/-- Rooms and word jets of the residual charge data on the clock rooms `(θ₁, s₁, α₁)` and the
bounded room of fraction `3/2`, with the word jets of the continued passage on a jet room of
positive margin.
Source: `06-additive.tex:62–107,129–163,1197–1208`. -/
private theorem additiveB_charge_clockMargin {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    {P : AdditiveBCommonPrimitives A} {c θ : ℝ}
    (Pc : AdditiveBComplexPassage P c θ)
    {θ₁ s₁ α₁ : ℝ} (hθ₁ : Pc.threshold + 1 ≤ θ₁) (hs₁ : Pc.slope + 1 ≤ s₁)
    (hα₁ : 0 < α₁) (h2α₁ : 2 * α₁ ≤ Pc.angle) (hαθ : 1 ≤ α₁ * θ₁) :
    ∀ upper : Bool, ∀ p ∈ additiveAClockRoom θ₁ s₁ α₁ upper,
      Metric.ball p (1 / 8) ⊆
        additiveWideClockRoom Pc.threshold Pc.slope Pc.angle upper := by
  intro upper p hp p' hp'
  obtain ⟨hq, hratio, hslope, hqangle, hQangle⟩ := hp
  have hPcThreshold : 1 < Pc.threshold :=
    lt_of_le_of_lt (le_max_left 1 _) Pc.threshold_large
  have hθ₁gt2 : 2 < θ₁ := by linarith [hθ₁, hPcThreshold]
  rw [Metric.mem_ball, dist_eq_norm] at hp'
  have hdq : ‖p'.1 - p.1‖ < 1 / 8 :=
    lt_of_le_of_lt (norm_fst_le (p' - p)) hp'
  have hdQ : ‖p'.2 - p.2‖ < 1 / 8 :=
    lt_of_le_of_lt (norm_snd_le (p' - p)) hp'
  have hqReDiff : |p'.1.re - p.1.re| ≤ ‖p'.1 - p.1‖ := by
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have hQReDiff : |p'.2.re - p.2.re| ≤ ‖p'.2 - p.2‖ := by
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have hqImDiff : |p'.1.im - p.1.im| ≤ ‖p'.1 - p.1‖ := by
    rw [← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  have hQImDiff : |p'.2.im - p.2.im| ≤ ‖p'.2 - p.2‖ := by
    rw [← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  have hqReLow : p.1.re - 1 / 8 < p'.1.re := by
    have h := (abs_le.mp hqReDiff).1
    linarith
  have hqReUp : p'.1.re < p.1.re + 1 / 8 := by
    have h := (abs_le.mp hqReDiff).2
    linarith
  have hQReLow : p.2.re - 1 / 8 < p'.2.re := by
    have h := (abs_le.mp hQReDiff).1
    linarith
  have hqNormLower : 2 < ‖p.1‖ := by
    have hnorm := Complex.re_le_norm p.1
    linarith [hq, hθ₁gt2]
  have hQNormLower : 8 < ‖p.2‖ := by linarith
  have hqNormUpper : ‖p'.1‖ ≤ ‖p.1‖ + 1 / 8 := by
    have h := norm_le_norm_add_norm_sub' p'.1 p.1
    linarith
  have hQNormLower' : ‖p.2‖ - 1 / 8 ≤ ‖p'.2‖ := by
    have h := norm_sub_norm_le p.2 p'.2
    rw [norm_sub_rev] at h
    linarith
  have hQNormUpper' : ‖p'.2‖ ≤ ‖p.2‖ + 1 / 8 := by
    have h := norm_le_norm_add_norm_sub' p'.2 p.2
    linarith
  have hQpos : 0 < ‖p.2‖ := by linarith
  have hQ'pos : 0 < ‖p'.2‖ := by linarith
  have hlogQ : 2 / 3 < Real.log ‖p.2‖ := by
    have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by
      have h := Real.lt_log_one_add_of_pos (show (0 : ℝ) < 1 by norm_num)
      norm_num at h ⊢
      exact h
    have hlogMon : Real.log 2 < Real.log ‖p.2‖ :=
      Real.log_lt_log (by norm_num) (by linarith [hQNormLower])
    exact hlog2.trans hlogMon
  have hqprimeThreshold : Pc.threshold < p'.1.re := by
    linarith
  have h3ratio : 3 * ‖p'.1‖ < ‖p'.2‖ := by
    have hqsmall : ‖p.1‖ < ‖p.2‖ / 4 := by
      exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2 (by nlinarith [hratio])
    linarith
  have hReDiffUpper : (p.2 - p.1).re ≤ ‖p.2‖ + ‖p.1‖ := by
    calc
      (p.2 - p.1).re ≤ ‖p.2 - p.1‖ := Complex.re_le_norm _
      _ ≤ ‖p.2‖ + ‖p.1‖ := norm_sub_le _ _
  have hqsmall' : ‖p.1‖ < ‖p.2‖ / 4 := by
    exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2 (by nlinarith [hratio])
  have hs1upper : s₁ < 15 / 8 * ‖p.2‖ := by
    have hloglower : (2 / 3) * s₁ ≤ s₁ * Real.log ‖p.2‖ := by
      have hs₁pos : 0 < s₁ := by
        have hm : 0 < Pc.margin := Pc.margin_positive
        linarith [Pc.slope_large]
      have h := mul_le_mul_of_nonneg_left (le_of_lt hlogQ) hs₁pos.le
      nlinarith
    have hslopeRe := hslope.trans_le hReDiffUpper
    nlinarith [hqsmall']
  have hlogDiff : Real.log ‖p'.2‖ - Real.log ‖p.2‖ ≤
      (1 / 8) / ‖p.2‖ := by
    have hratioPos : 0 < ‖p'.2‖ / ‖p.2‖ := div_pos hQ'pos hQpos
    have hlog := Real.log_le_sub_one_of_pos hratioPos
    rw [← Real.log_div hQ'pos.ne' hQpos.ne']
    have hdiv : ‖p'.2‖ / ‖p.2‖ - 1 ≤ (1 / 8) / ‖p.2‖ := by
      rw [div_sub_one hQpos.ne']
      exact div_le_div_of_nonneg_right (by linarith [hQNormUpper']) hQpos.le
    linarith
  have hPcSlopePos : 0 < Pc.slope := by
    have hm := Pc.margin_positive
    linarith [Pc.slope_large]
  have hslopeErr : Pc.slope * ((1 / 8) / ‖p.2‖) < 15 / 64 := by
    have hPc_le : Pc.slope ≤ s₁ := by linarith [Pc.slope_large, Pc.margin_positive]
    have hs₁div : s₁ / ‖p.2‖ < 15 / 8 := (div_lt_iff₀ hQpos).2 hs1upper
    calc
      Pc.slope * ((1 / 8) / ‖p.2‖) ≤ s₁ * ((1 / 8) / ‖p.2‖) :=
        mul_le_mul_of_nonneg_right hPc_le (by positivity)
      _ = (1 / 8) * (s₁ / ‖p.2‖) := by field_simp [ne_of_gt hQpos]
      _ < (1 / 8) * (15 / 8) := by nlinarith
      _ = 15 / 64 := by norm_num
  have hPcLog : Pc.slope * Real.log ‖p'.2‖ ≤
      Pc.slope * Real.log ‖p.2‖ + Pc.slope * ((1 / 8) / ‖p.2‖) := by
    have hsum : Real.log ‖p'.2‖ - Real.log ‖p.2‖ + Real.log ‖p.2‖ ≤
        (1 / 8) / ‖p.2‖ + Real.log ‖p.2‖ := by linarith [hlogDiff]
    calc
      Pc.slope * Real.log ‖p'.2‖ =
          Pc.slope * (Real.log ‖p'.2‖ - Real.log ‖p.2‖ + Real.log ‖p.2‖) := by ring
      _ ≤ Pc.slope * ((1 / 8) / ‖p.2‖ + Real.log ‖p.2‖) :=
        mul_le_mul_of_nonneg_left hsum hPcSlopePos.le
      _ = Pc.slope * Real.log ‖p.2‖ + Pc.slope * ((1 / 8) / ‖p.2‖) := by ring
  have hlogGap : Pc.slope * Real.log ‖p.2‖ + Real.log ‖p.2‖ ≤
      s₁ * Real.log ‖p.2‖ := by
    have hlogPositive : 0 < Real.log ‖p.2‖ := by linarith [hlogQ]
    have h := mul_le_mul_of_nonneg_right (show Pc.slope + 1 ≤ s₁ by linarith)
      hlogPositive.le
    nlinarith
  have hlogPrime : Pc.slope * Real.log ‖p'.2‖ <
      s₁ * Real.log ‖p.2‖ - 1 / 4 := by
    linarith [hPcLog, hslopeErr, hlogGap, hlogQ]
  have hReDiffMove : (p.2 - p.1).re - 1 / 4 < (p'.2 - p'.1).re := by
    rw [Complex.sub_re]
    calc
      p.2.re - p.1.re - 1 / 4 =
          (p.2.re - 1 / 8) - (p.1.re + 1 / 8) := by ring
      _ < p'.2.re - p'.1.re := sub_lt_sub hQReLow hqReUp
  have hwideSlope : Pc.slope * Real.log ‖p'.2‖ < (p'.2 - p'.1).re := by
    calc
      Pc.slope * Real.log ‖p'.2‖ < s₁ * Real.log ‖p.2‖ - 1 / 4 := hlogPrime
      _ < (p.2 - p.1).re - 1 / 4 := sub_lt_sub_right hslope (1 / 4)
      _ < (p'.2 - p'.1).re := hReDiffMove
  have hqRePos : 0 < p'.1.re := by linarith [hqReLow]
  have hqReOld : 2 < p.1.re := by linarith [hq, hθ₁gt2]
  have holdDiffPos : 0 < (p.2 - p.1).re := by
    have hs₁pos : 0 < s₁ := by linarith [Pc.slope_large, Pc.margin_positive]
    have hlogPos : 0 < Real.log ‖p.2‖ := by linarith [hlogQ]
    have hprod : 0 < s₁ * Real.log ‖p.2‖ :=
      mul_pos hs₁pos hlogPos
    linarith [hslope]
  have hdiff : p.1.re < p.2.re := by
    have h := holdDiffPos
    rw [Complex.sub_re] at h
    linarith
  have hQrePos : 2 < p.2.re := by linarith [hdiff, hqReOld]
  have hQprimeRePos : 0 < p'.2.re := by linarith [hQReLow, hQrePos]
  have hqalpha : 1 < α₁ * p.1.re := by
    have h := mul_lt_mul_of_pos_left hq (hα₁)
    nlinarith [hαθ]
  have hqalphaQuarter : α₁ / 4 + 1 / 8 < α₁ * p.1.re := by
    have hmul0 := mul_lt_mul_of_pos_left hqReOld hα₁
    have hmul : 2 * α₁ < α₁ * p.1.re := by nlinarith [hmul0]
    nlinarith [hqalpha, hmul]
  have hQalpha : 1 < α₁ * p.2.re := by
    have h := mul_lt_mul_of_pos_left hdiff hα₁
    nlinarith [hqalpha, h]
  have hQalphaQuarter : α₁ / 4 + 1 / 8 < α₁ * p.2.re := by
    have hmul0 := mul_lt_mul_of_pos_left hQrePos hα₁
    have hmul : 2 * α₁ < α₁ * p.2.re := by nlinarith [hmul0]
    nlinarith [hQalpha, hmul]
  have hqSignMove :
      (if upper then p'.1.im else -p'.1.im) >
        (if upper then p.1.im else -p.1.im) - 1 / 8 := by
    have habs : |p'.1.im - p.1.im| < 1 / 8 := lt_of_le_of_lt hqImDiff hdq
    cases upper with
    | true =>
        simp only [ite_true]
        have h := (abs_lt.mp habs).1
        linarith
    | false =>
        simp only [Bool.false_eq_true, ite_false]
        have h := (abs_lt.mp habs).2
        linarith
  have hQSignMove :
      (if upper then p'.2.im else -p'.2.im) >
        (if upper then p.2.im else -p.2.im) - 1 / 8 := by
    have habs : |p'.2.im - p.2.im| < 1 / 8 := lt_of_le_of_lt hQImDiff hdQ
    cases upper with
    | true =>
        simp only [ite_true]
        have h := (abs_lt.mp habs).1
        linarith
    | false =>
        simp only [Bool.false_eq_true, ite_false]
        have h := (abs_lt.mp habs).2
        linarith
  have hqTargetLow : -(Pc.angle * p'.1.re) < -α₁ * p.1.re - 1 / 8 := by
    have hqprimeLow : p.1.re - 1 / 8 < p'.1.re := hqReLow
    have hmul0 := mul_lt_mul_of_pos_left hqprimeLow hα₁
    have hmul : α₁ * p.1.re - α₁ / 8 < α₁ * p'.1.re := by
      calc
        α₁ * p.1.re - α₁ / 8 = α₁ * (p.1.re - 1 / 8) := by ring
        _ < α₁ * p'.1.re := hmul0
    have hanglePos : 0 < p'.1.re := hqRePos
    have hangle := mul_le_mul_of_nonneg_right h2α₁ hanglePos.le
    have hmul2 : 2 * (α₁ * p.1.re) - α₁ / 4 < 2 * (α₁ * p'.1.re) := by
      calc
        2 * (α₁ * p.1.re) - α₁ / 4 = 2 * (α₁ * p.1.re - α₁ / 8) := by ring
        _ < 2 * (α₁ * p'.1.re) := mul_lt_mul_of_pos_left hmul (by norm_num)
    have hdouble : α₁ * p.1.re + 1 / 8 < 2 * (α₁ * p'.1.re) := by
      linarith [hqalphaQuarter, hmul2]
    have hangle' : 2 * (α₁ * p'.1.re) ≤ Pc.angle * p'.1.re := by
      calc
        2 * (α₁ * p'.1.re) = (2 * α₁) * p'.1.re := by ring
        _ ≤ Pc.angle * p'.1.re := hangle
    linarith [hdouble, hangle']
  have hQTargetLow : -(Pc.angle * p'.2.re) < -α₁ * p.2.re - 1 / 8 := by
    have hQprimeLow : p.2.re - 1 / 8 < p'.2.re := hQReLow
    have hmul0 := mul_lt_mul_of_pos_left hQprimeLow hα₁
    have hmul : α₁ * p.2.re - α₁ / 8 < α₁ * p'.2.re := by
      calc
        α₁ * p.2.re - α₁ / 8 = α₁ * (p.2.re - 1 / 8) := by ring
        _ < α₁ * p'.2.re := hmul0
    have hanglePos : 0 < p'.2.re := hQprimeRePos
    have hangle := mul_le_mul_of_nonneg_right h2α₁ hanglePos.le
    have hmul2 : 2 * (α₁ * p.2.re) - α₁ / 4 < 2 * (α₁ * p'.2.re) := by
      calc
        2 * (α₁ * p.2.re) - α₁ / 4 = 2 * (α₁ * p.2.re - α₁ / 8) := by ring
        _ < 2 * (α₁ * p'.2.re) := mul_lt_mul_of_pos_left hmul (by norm_num)
    have hdouble : α₁ * p.2.re + 1 / 8 < 2 * (α₁ * p'.2.re) := by
      linarith [hQalphaQuarter, hmul2]
    have hangle' : 2 * (α₁ * p'.2.re) ≤ Pc.angle * p'.2.re := by
      calc
        2 * (α₁ * p'.2.re) = (2 * α₁) * p'.2.re := by ring
        _ ≤ Pc.angle * p'.2.re := hangle
    linarith [hdouble, hangle']
  have hwideQAngle : -(Pc.angle * p'.1.re) <
      (if upper then p'.1.im else -p'.1.im) := by
    exact hqTargetLow.trans (by linarith [hqangle, hqSignMove])
  have hwideQAngleOuter : -(Pc.angle * p'.2.re) <
      (if upper then p'.2.im else -p'.2.im) := by
    exact hQTargetLow.trans (by linarith [hQangle, hQSignMove])
  exact ⟨hqprimeThreshold, h3ratio, hwideSlope, hwideQAngle, hwideQAngleOuter⟩

private theorem additiveBRealEmbedding_exists {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) :
    ∃ L : Space a →L[ℝ] ℂ × ℂ × ComplexSpace a,
      ∀ x, L x = ((((PrimitiveCertificate.additiveB S C).clock 0 x : ℝ) : ℂ),
        (((PrimitiveCertificate.additiveB S C).clock 1 x : ℝ) : ℂ),
        complexify ((PrimitiveCertificate.additiveB S C).withoutClocks x)) := by
  let L0 := C.layout.toContinuousLinearMap
  let qL : Space a →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ _).comp L0)
  let QL : Space a →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ _).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp L0))
  let tail := (ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp L0)
  let wc : Space a →L[ℝ] Space a :=
    C.layout.symm.toContinuousLinearMap.comp
      ((0 : Space a →L[ℝ] ℝ).prod ((0 : Space a →L[ℝ] ℝ).prod tail))
  let cpx : Space a →L[ℝ] ComplexSpace a :=
    ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  refine ⟨qL.prod (QL.prod (cpx.comp wc)), ?_⟩
  intro x
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [qL, L0, PrimitiveCertificate.clock]
  · simp [QL, L0, PrimitiveCertificate.clock]
  · funext i
    simp [cpx, wc, tail, L0, PrimitiveCertificate.withoutClocks, complexify]

private theorem additiveBComplexBounded_complexify_layout_local {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) (y : Space a) :
    additiveBComplexBounded C (complexify y) =
      (((C.layout y).2.2.1 : ℂ), complexify (C.layout y).2.2.2.1,
        complexify (C.layout y).2.2.2.2.1,
        complexify (C.layout y).2.2.2.2.2.1,
        ((C.layout y).2.2.2.2.2.2.1 : ℂ),
        complexify (C.layout y).2.2.2.2.2.2.2) := by
  unfold additiveBComplexBounded
  have hre : (fun j : Fin a => (complexify y j).re) = y := by
    funext j
    simp [complexify]
  have him : (fun j : Fin a => (complexify y j).im) = 0 := by
    funext j
    simp [complexify]
  have hzero {n : ℕ} : complexify (0 : Space n) = 0 := by
    ext j
    simp [complexify]
  rw [hre, him]
  simp [C.layout.map_zero, hzero]

private theorem additiveBRealPoint_withoutClocks_eq {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) (x : Space a) :
    additiveBRealPoint C x =
      ((((PrimitiveCertificate.additiveB S C).clock 0 x : ℝ) : ℂ),
        (((PrimitiveCertificate.additiveB S C).clock 1 x : ℝ) : ℂ),
        additiveBComplexBounded C
          (complexify ((PrimitiveCertificate.additiveB S C).withoutClocks x))) := by
  let tail : ℝ × Space S.slow.count × Space S.left.count × Space S.right.count × ℝ ×
      Space S.ordinaryDimension :=
    ((C.layout x).2.2.1, (C.layout x).2.2.2.1, (C.layout x).2.2.2.2.1,
      (C.layout x).2.2.2.2.2.1, (C.layout x).2.2.2.2.2.2.1,
      (C.layout x).2.2.2.2.2.2.2)
  have hlayout : C.layout ((PrimitiveCertificate.additiveB S C).withoutClocks x) =
      (0, 0, tail) := by
    dsimp [PrimitiveCertificate.withoutClocks]
    exact C.layout.apply_symm_apply _
  have hbounded := additiveBComplexBounded_complexify_layout_local C
    ((PrimitiveCertificate.additiveB S C).withoutClocks x)
  rw [additiveBRealPoint, hbounded, hlayout]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [PrimitiveCertificate.clock]
  · simp [PrimitiveCertificate.clock]
  · rfl

theorem additiveB_chargeJetPart {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} {P : AdditiveBCommonPrimitives A} {c θ : ℝ}
    (hc : 0 < c) (Pc : AdditiveBComplexPassage P c θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (hθC : θ ≤ C.threshold)
    (hamp : C.amplitude ≤ c *
      min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius))
    (hin : C.inputRadius ≤ c * P.ordinaryRadius) (hpar : C.parameterSlack ≤ c * P.ordinaryRadius)
    {θ₁ s₁ α₁ : ℝ} (hθ₁ : Pc.threshold + 1 ≤ θ₁) (hθ₁C : θ₁ < C.threshold)
    (hs₁ : Pc.slope + 1 ≤ s₁) (hα₁ : 0 < α₁) (hα₁' : 2 * α₁ ≤ Pc.angle) (hαθ : 1 ≤ α₁ * θ₁)
    (hlog : ∀ Q : ℝ, 4 * C.threshold < Q → s₁ * Real.log Q < 3 * Q / 4) :
    ∃ J : AdditiveChargeJetPart K (.additiveB S C), J.threshold = θ₁ ∧ J.slope = s₁ ∧
      J.angle = α₁ ∧
      J.room = additiveBChargeRoom C
        (3 / 2 * (c * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (3 / 2 * (c * P.ordinaryRadius)) (3 / 2 * (c * P.ordinaryRadius)) ∧
      J.jet = additiveWordJet (.additiveB S C) (additiveBChargeBase Pc C) := by
  let m₀ : ℝ := min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt
  let m : ℝ := min m₀ (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)
  let U : Set (ComplexSpace a) := additiveBChargeRoom C
    (3 / 2 * (c * m)) (3 / 2 * (c * P.ordinaryRadius)) (3 / 2 * (c * P.ordinaryRadius))
  let U74 : Set (ComplexSpace a) := additiveBChargeRoom C
    (7 / 4 * (c * m)) (7 / 4 * (c * P.ordinaryRadius)) (7 / 4 * (c * P.ordinaryRadius))
  have hm : 0 < m := by
    dsimp [m, m₀]
    exact lt_min (lt_min (lt_min P.profileRadius_positive A.formal.fastRadius_positive)
      T.geometry.tilt_positive)
      (mul_pos (div_pos P.ordinaryRadius_positive T.stateRadius_positive)
        A.formal.fastRadius_positive)
  have hm_le : m ≤ m₀ := min_le_left _ _
  have hcm : 0 < c * m := mul_pos hc hm
  have hco : 0 < c * P.ordinaryRadius := mul_pos hc P.ordinaryRadius_positive
  have hprofileGap : 7 / 4 * (c * m) ≤ 2 * c * m₀ := by
    calc
      7 / 4 * (c * m) ≤ 2 * (c * m) := by nlinarith [hcm]
      _ = 2 * c * m := by ring
      _ ≤ 2 * c * m₀ := mul_le_mul_of_nonneg_left hm_le (by linarith [hc])
  have hordinaryGap : 7 / 4 * (c * P.ordinaryRadius) ≤ 2 * c * P.ordinaryRadius := by
    nlinarith [hco]
  obtain ⟨hUOpen0, hUReal0, _, ρ, hρ, hUball0⟩ :=
    additiveBChargeRoom_facts P hc C hamp hin hpar
  have hUOpen : IsOpen U := by
    simpa only [U, m, m₀] using hUOpen0
  have hUReal : ∀ x ∈ K.domain,
      complexify ((PrimitiveCertificate.additiveB S C).withoutClocks x) ∈ U := by
    simpa only [U, m, m₀] using hUReal0
  have hUball : ∀ w ∈ U, Metric.ball w ρ ⊆ U74 := by
    intro w hw z hz
    simpa only [U, U74, m, m₀] using hUball0 w (by simpa only [U, m, m₀] using hw) hz
  let rJet : ℝ := min (1 / 8 : ℝ) ρ / 2
  have hrJet : 0 < rJet := by
    dsimp [rJet]
    exact half_pos (lt_min (by norm_num) hρ)
  have hrJetClock : rJet + rJet ≤ 1 / 8 := by
    dsimp [rJet]
    linarith [min_le_left (1 / 8 : ℝ) ρ]
  have hrJetRoom : rJet + rJet ≤ ρ := by
    dsimp [rJet]
    linarith [min_le_right (1 / 8 : ℝ) ρ]
  have hballClock := additiveB_charge_clockMargin Pc hθ₁ hs₁ hα₁ hα₁' hαθ
  let V (upper : Bool) : Set (ℂ × ℂ × ComplexSpace a) :=
    {p | (p.1, p.2.1) ∈ additiveWideClockRoom Pc.threshold Pc.slope Pc.angle upper ∧
      p.2.2 ∈ U74}
  have hballJoint : ∀ upper : Bool, ∀ p ∈ additiveJetRoom rJet θ₁ s₁ α₁ U upper,
      Metric.ball p rJet ⊆ V upper := by
    intro upper p hp p' hp'
    obtain ⟨c₀, hc₀, hdc⟩ := Metric.mem_thickening_iff.1 hp.1
    obtain ⟨w₀, hw₀, hdw⟩ := Metric.mem_thickening_iff.1 hp.2
    rw [Metric.mem_ball] at hp'
    have hd1 : dist p'.1 p.1 ≤ dist p' p :=
      (le_max_left _ _).trans le_rfl
    have hd2 : dist p'.2.1 p.2.1 ≤ dist p' p :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hd3 : dist p'.2.2 p.2.2 ≤ dist p' p :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hcl : dist (p'.1, p'.2.1) (p.1, p.2.1) < rJet := by
      rw [Prod.dist_eq]
      exact max_lt (lt_of_le_of_lt hd1 hp') (lt_of_le_of_lt hd2 hp')
    have hcl' : (p'.1, p'.2.1) ∈ Metric.ball c₀ (1 / 8) := by
      rw [Metric.mem_ball]
      calc dist (p'.1, p'.2.1) c₀
          ≤ dist (p'.1, p'.2.1) (p.1, p.2.1) + dist (p.1, p.2.1) c₀ :=
            dist_triangle _ _ _
        _ < rJet + rJet := add_lt_add hcl hdc
        _ ≤ 1 / 8 := hrJetClock
    have hrm' : p'.2.2 ∈ Metric.ball w₀ ρ := by
      rw [Metric.mem_ball]
      calc dist p'.2.2 w₀ ≤ dist p'.2.2 p.2.2 + dist p.2.2 w₀ := dist_triangle _ _ _
        _ < rJet + rJet := add_lt_add (lt_of_le_of_lt hd3 hp') hdw
        _ ≤ ρ := hrJetRoom
    refine ⟨?_, ?_⟩
    · exact hballClock upper c₀ hc₀ hcl'
    · exact hUball _ hw₀ hrm'
  have hFAnalytic : ∀ upper : Bool,
      AnalyticOnNhd ℂ
        (fun p : ℂ × ℂ × ComplexSpace a => additiveBChargeBase Pc C p.1 p.2.1 p.2.2)
        (V upper) := by
    intro upper
    simpa only [V, U74, m, m₀] using
      (additiveBChargeBase_analytic hc Pc C le_rfl le_rfl le_rfl upper)
  have hFBound : ∀ upper : Bool, ∀ p : ℂ × ℂ × ComplexSpace a,
      p ∈ V upper →
        ‖additiveBChargeBase Pc C p.1 p.2.1 p.2.2‖ ≤ ‖S.stateCenter‖ + S.stateRadius := by
    intro upper p hp
    change (p.1, p.2.1) ∈ additiveWideClockRoom Pc.threshold Pc.slope Pc.angle upper ∧
      p.2.2 ∈ U74 at hp
    rcases hp with ⟨hclock, hroom⟩
    change additiveBComplexBounded C p.2.2 ∈ additiveBBoundedBox S
      (7 / 4 * (c * m)) (7 / 4 * (c * P.ordinaryRadius))
      (7 / 4 * (c * P.ordinaryRadius)) at hroom
    rcases hroom with ⟨hδ, hχ, he, hd, hz, hη⟩
    have hbox : additiveBComplexBounded C p.2.2 ∈ additiveBBoundedBox S
        (2 * c * m₀) (2 * c * P.ordinaryRadius) (2 * c * P.ordinaryRadius) := by
      exact ⟨lt_of_lt_of_le hδ hprofileGap, lt_of_lt_of_le hχ hprofileGap,
        lt_of_lt_of_le he hprofileGap, lt_of_lt_of_le hd hprofileGap,
        lt_of_lt_of_le hz hordinaryGap, lt_of_lt_of_le hη hordinaryGap⟩
    have hpass : (p.1, p.2.1, additiveBComplexBounded C p.2.2) ∈
        additiveBPassageDomain S Pc.threshold Pc.slope Pc.angle
          (2 * c * m₀) (2 * c * P.ordinaryRadius) (2 * c * P.ordinaryRadius) := by
      simp only [additiveBPassageDomain, additiveBLateralDomain]
      cases upper with
      | true => exact Or.inl ⟨hclock, hbox⟩
      | false => exact Or.inr ⟨hclock, hbox⟩
    have hend := Pc.trajectory_end (p.1, p.2.1, additiveBComplexBounded C p.2.2) hpass
    have htraj := Pc.trajectory_room (p.1, p.2.1, additiveBComplexBounded C p.2.2)
      hpass 1 (by norm_num)
    change ‖additiveBChargeBase Pc C p.1 p.2.1 p.2.2‖ ≤
      ‖S.stateCenter‖ + S.stateRadius
    dsimp [additiveBChargeBase]
    rw [← hend]
    calc
      ‖Pc.trajectory (p.1, p.2.1, additiveBComplexBounded C p.2.2) 1‖ ≤
          ‖Pc.trajectory (p.1, p.2.1, additiveBComplexBounded C p.2.2) 1 -
            (S.stateCenter : ℂ)‖ + ‖(S.stateCenter : ℂ)‖ := by
          exact (norm_le_norm_add_norm_sub'
            (Pc.trajectory (p.1, p.2.1, additiveBComplexBounded C p.2.2) 1)
            (S.stateCenter : ℂ)).trans_eq (by ring)
      _ ≤ S.stateRadius + ‖S.stateCenter‖ := by
          have hcenter : ‖(S.stateCenter : ℂ)‖ = ‖S.stateCenter‖ := by
            simp [Complex.norm_real, Real.norm_eq_abs]
          rw [hcenter]
          linarith [htraj, S.stateRadius_positive]
      _ = ‖S.stateCenter‖ + S.stateRadius := by ring
  have hrealClocks : ∀ x ∈ K.domain, ∀ upper : Bool,
      ((((PrimitiveCertificate.additiveB S C).clock 0 x : ℝ) : ℂ),
        (((PrimitiveCertificate.additiveB S C).clock 1 x : ℝ) : ℂ)) ∈
        additiveAClockRoom θ₁ s₁ α₁ upper := by
    intro x hx upper
    obtain ⟨hqC0, hQC0, _, _, _, _, _, _⟩ := (C.admitted x).1 hx
    set q : ℝ := (C.layout x).1
    set Q : ℝ := (C.layout x).2.1
    have hqC : C.threshold < q := hqC0
    have hQC : 4 * q < Q := hQC0
    have hqpos : 0 < q := by
      have hPc : 1 < Pc.threshold := lt_of_le_of_lt (le_max_left 1 _) Pc.threshold_large
      linarith [hθ₁, hθ₁C]
    have hQpos : 0 < Q := by linarith
    have hCq : 4 * C.threshold < Q := by linarith
    have hlogQ := hlog Q hCq
    have hQq : 3 * Q / 4 < Q - q := by linarith
    change (((q : ℝ) : ℂ), ((Q : ℝ) : ℂ)) ∈ additiveAClockRoom θ₁ s₁ α₁ upper
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Complex.ofReal_re]
      linarith [hθ₁C, hqC]
    · rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hqpos.le,
        Real.norm_of_nonneg hQpos.le]
      exact hQC
    · rw [Complex.norm_real, Real.norm_of_nonneg hQpos.le, ← Complex.ofReal_sub,
        Complex.ofReal_re]
      exact hlogQ.trans hQq
    · rw [Complex.ofReal_re, Complex.ofReal_im]
      cases upper <;> simp <;> positivity
    · rw [Complex.ofReal_re, Complex.ofReal_im]
      cases upper <;> simp <;> positivity
  obtain ⟨L, hL⟩ := additiveBRealEmbedding_exists C
  have hjetV : ∀ x ∈ K.domain, L x ∈ V true := by
    intro x hx
    have hpJet : L x ∈ additiveJetRoom rJet θ₁ s₁ α₁ U true := by
      rw [hL x]
      exact subset_additiveJetRoom hrJet θ₁ s₁ α₁ U true
        ⟨hrealClocks x hx true, hUReal x hx⟩
    change L x ∈ V true
    exact hballJoint true (L x) hpJet (Metric.mem_ball_self hrJet)
  have hrealIdentity : ∀ x ∈ K.domain,
      ((K.transfer x : ℝ) : ℂ) =
        additiveBChargeBase Pc C
          ((PrimitiveCertificate.additiveB S C).clock 0 x : ℂ)
          ((PrimitiveCertificate.additiveB S C).clock 1 x : ℂ)
          (complexify ((PrimitiveCertificate.additiveB S C).withoutClocks x)) := by
    intro x hx
    have hamp₀ : C.amplitude ≤ c * m₀ :=
      hamp.trans (mul_le_mul_of_nonneg_left hm_le hc.le)
    have hRI := Pc.real_identity a K C hθC hamp₀ hin hpar x hx
    have hOut := congrArg
      (fun p : ℂ × ℂ × AdditiveBBoundedPoint S => Pc.output p.1 p.2.1 p.2.2)
      (additiveBRealPoint_withoutClocks_eq C x)
    simpa [additiveBChargeBase] using hRI.trans hOut
  let F : ℂ → ℂ → ComplexSpace a → ℂ := additiveBChargeBase Pc C
  refine ⟨{
    threshold := θ₁
    threshold_large := by
      have hPc : 1 < Pc.threshold := lt_of_le_of_lt (le_max_left 1 _) Pc.threshold_large
      linarith [hθ₁]
    slope := s₁
    slope_large := by nlinarith [hs₁, Pc.slope_large, Pc.margin_positive]
    angle := α₁
    angle_positive := hα₁
    room := U
    room_open := hUOpen
    real_room := hUReal
    real_clocks := hrealClocks
    jet := additiveWordJet (.additiveB S C) F
    jetMargin := rJet
    jetMargin_positive := hrJet
    jet_analytic := fun word upper => by
      change AnalyticOnNhd ℂ
        (fun p : ℂ × ℂ × ComplexSpace a =>
          additiveWordJet (.additiveB S C) F word p.1 p.2.1 p.2.2)
        (additiveJetRoom rJet θ₁ s₁ α₁ U upper)
      refine (additiveWordJet_analytic (.additiveB S C) (hFAnalytic upper) word).mono ?_
      intro p hp
      exact hballJoint upper p hp (Metric.mem_ball_self hrJet)
    jet_growth := fun word => by
      obtain ⟨Ct, hCt⟩ := additiveWordJet_bound (.additiveB S C) hrJet
        (hFAnalytic true) (fun p hp => hFBound true p hp)
        (hballJoint true) word
      obtain ⟨Cf, hCf⟩ := additiveWordJet_bound (.additiveB S C) hrJet
        (hFAnalytic false) (fun p hp => hFBound false p hp)
        (hballJoint false) word
      let Cmax : ℝ := max 1 (max Ct Cf)
      have hCpos : 0 < Cmax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨Cmax, hCpos, fun upper q Q w hp => ?_⟩
      have hjet : ‖additiveWordJet (.additiveB S C) F word q Q w‖ ≤ Cmax := by
        cases upper with
        | true =>
            exact (hCt (q, Q, w) hp).trans
              ((le_max_left Ct Cf).trans (le_max_right 1 _))
        | false =>
            exact (hCf (q, Q, w) hp).trans
              ((le_max_right Ct Cf).trans (le_max_right 1 _))
      have hpow : 1 ≤ (1 + ‖Q‖) ^ Cmax :=
        Real.one_le_rpow (by linarith [norm_nonneg Q]) hCpos.le
      calc
        ‖additiveWordJet (.additiveB S C) F word q Q w‖ ≤ Cmax := hjet
        _ ≤ Cmax * (1 + ‖Q‖) ^ Cmax := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hCpos.le
    jet_real := fun word =>
      additiveWordJet_real (.additiveB S C) (hFAnalytic true) L hL K.domain_open
        hjetV hrealIdentity word
  }, rfl, rfl, rfl, rfl, rfl⟩

end Hilbert16.AdditiveB
