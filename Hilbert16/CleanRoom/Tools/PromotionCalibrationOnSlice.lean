import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CalibratedWidth
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.Tools.PowerRecordOnSlice
import Hilbert16.CleanRoom.Tools.PromotionCalibration
import Hilbert16.CleanRoom.Tools.PromotionReferencePoint
/-! # Calibration on the common retained-free slice

The positivity and the logarithmic estimates are needed on the
common tail only. The actual promoted hit is compared to the same
physical point with its reference records, using the measured
record error of the completed center member.
Source: `05-elimination.tex:388–401,643–651,839–861,1009–1012`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Real Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  (R : LiftRequest X I L) {l d : ℕ} {b' : Space l} {p : Promotion l I.m I.k} {ξ : Fin e}

theorem calibrated_of_eventual_power_log_error (mode : R.mode = .promotion d b' p ξ)
    (ref : ℕ → ℝ) (accuracy : ℕ)
    (pos : ∀ a, 0 < ref a) (lim : Tendsto ref atTop (𝓝 0))
    (actualPos : ∀ᶠ a in atTop, 0 < R.hitScale a)
    (physical : ∀ᶠ a in atTop, R.physicalWidth (R.referenceIndex a) = lateralSign p.sign * ref a)
    (error : ∀ᶠ a in atTop, |log (R.hitScale a) - log (ref a)| ≤ ref a ^ (accuracy+1)) :
    R.Calibrated ∧ R.CalibratedAt accuracy := by
  have powLim : Tendsto (fun a => ref a ^ (accuracy+1)) atTop (𝓝 0) := by
    simpa only [zero_pow (by omega : accuracy+1 ≠ 0)] using lim.pow (accuracy+1)
  have diff : Tendsto (fun a => log (R.hitScale a) - log (ref a)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ powLim
    simpa only [Real.norm_eq_abs] using error
  have ratio : Tendsto (fun a => ref a / R.hitScale a) atTop (𝓝 1) := by
    have h := continuous_exp.continuousAt.tendsto.comp diff.neg
    simp only [neg_zero,exp_zero] at h
    apply h.congr'
    filter_upwards [actualPos] with a hp
    change exp (-(log (R.hitScale a) - log (ref a))) = _
    rw [neg_sub,exp_sub,exp_log (pos a), exp_log hp]
  have absSign : |lateralSign p.sign| = 1 := by cases p.sign <;> norm_num [lateralSign]
  constructor
  · rw [Calibrated,mode]
    have h := ratio.const_mul (lateralSign p.sign)
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [physical] with a ha
    rw [ha,mul_div_assoc]
  · rw [CalibratedAt,mode]
    refine ⟨exp 1 * exp 1 ^ accuracy,by positivity,?_⟩
    filter_upwards [physical,error,powLim.eventually (gt_mem_nhds one_pos),
      lim.eventually (gt_mem_nhds one_pos),actualPos] with a ha he hsmall small hp
    have errOne := he.trans hsmall.le
    have errorAbs := abs_le.mp errOne
    have compare : ref a ≤ exp 1 * R.hitScale a := by
      have h := exp_le_exp.mpr (show log (ref a) ≤ 1 + log (R.hitScale a) by linarith [errorAbs.1])
      rwa [exp_log (pos a),exp_add,exp_log hp] at h
    have residual := calibrated_width_residual (w := lateralSign p.sign * ref a) errOne
    have divEq : lateralSign p.sign * ref a / exp (log (ref a)) = lateralSign p.sign := by
      rw [exp_log (pos a),mul_div_assoc,div_self (ne_of_gt (pos a)),mul_one]
    rw [divEq,exp_log hp,abs_mul,absSign,one_mul,abs_of_pos (pos a)] at residual
    rw [ha,abs_sub_comm]
    calc |lateralSign p.sign * R.hitScale a - lateralSign p.sign * ref a|
        ≤ ref a * (exp 1 * |log (R.hitScale a) - log (ref a)|) := residual
      _ ≤ exp 1 * (ref a ^ (accuracy+1) * ref a) := by
        calc _ ≤ ref a * (exp 1 * ref a ^ (accuracy+1)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (exp_pos _).le) (pos a).le
          _ = _ := by ring
      _ ≤ exp 1 * ref a ^ accuracy := by
        rw [← pow_succ]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (pos a).le small.le (by omega)) (exp_pos _).le
      _ ≤ exp 1 * (exp 1 * R.hitScale a) ^ accuracy :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos a).le compare accuracy) (exp_pos _).le
      _ = (exp 1 * exp 1 ^ accuracy) * R.hitScale a ^ accuracy := by rw [mul_pow]; ring

/-- The measured record error and its finite logarithmic jet
estimates on the common room pay the two promotion calibration
predicates for the actual lift request. -/
theorem calibrated_of_reference_records (calculus : Packages.FormulaPacketClosure source)
    (mode : R.mode = .promotion d b' p ξ)
    {M : ℕ} (ref : NumericalWidth) (records : ℕ → Space r)
    (a : Space M) (u : Fin M → Space (I.n+I.k) → ℝ)
    (S : ℕ → Set (Space (I.n+I.k))) {precision accuracy : ℕ}
    (large : accuracy+1 < precision)
    (physical : ∀ᶠ t in atTop, R.physicalWidth (R.referenceIndex t) = lateralSign p.sign * ref.value t)
    (atReference : ∀ᶠ t in atTop, log (ref.value t) = ∑ j, a j * u j (R.referenceRecordPoint records t))
    (atHit : ∀ᶠ t in atTop, log (R.hitScale t) = ∑ j, a j * u j (R.ambientHit t))
    (jets : ∀ j, a j ≠ 0 → LogJetBound S ref.value 1 (u j))
    (smooth : ∀ᶠ t in atTop, ∀ z ∈ S t, ∀ j, ContDiffAt ℝ 1 (u j) z)
    (room : ∀ᶠ t in atTop, Convex ℝ (S t) ∧ R.referenceRecordPoint records t ∈ S t ∧ R.ambientHit t ∈ S t)
    (error : L.RecordError ref.value records precision) :
    R.Calibrated ∧ R.CalibratedAt accuracy := by
  obtain ⟨K,hK,shift⟩ := R.referenceRecordPoint_error error
  apply R.calibrated_of_eventual_power_log_error mode ref.value accuracy ref.positive ref.tends_zero
    (R.hitScale_limits calculus).1 physical
  have cmp := power_record_logarithms_on_room a u hK.le large ref.positive ref.tends_zero jets smooth room shift
  filter_upwards [cmp,atReference,atHit] with t he hx hy
  rwa [hx,hy]

#print axioms calibrated_of_eventual_power_log_error
#print axioms calibrated_of_reference_records

end Hilbert16.CleanRoom.LiftRequest
