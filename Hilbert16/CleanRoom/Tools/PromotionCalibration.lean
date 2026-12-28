import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CalibratedWidth
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.Tools.PowerRecordTransfer
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Calibration at the desired physical point

The promoted value is prescribed using the reference records. A
power-small change from those records to the completed hit maintains
both the limiting signed ratio and the accuracy-indexed error.
Source: `05-elimination.tex:388–401,649–651,839–861,1009–1012`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Real Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  (R : LiftRequest X I L) {l d : ℕ} {b' : Space l} {p : Promotion l I.m I.k} {ξ : Fin e}

/-- The calibration premises of the promotion lift follow from exact
reference calibration and sufficiently accurate logarithmic comparison
of the hit width with the reference width. -/
theorem calibrated_of_power_log_error (mode : R.mode = .promotion d b' p ξ)
    (ref : ℕ → ℝ) (accuracy : ℕ)
    (pos : ∀ a, 0 < ref a) (lim : Tendsto ref atTop (𝓝 0))
    (actualPos : ∀ a, 0 < R.hitScale a)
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
    apply h.congr
    intro a
    change exp (-(log (R.hitScale a) - log (ref a))) = _
    rw [neg_sub,exp_sub,exp_log (pos a), exp_log (actualPos a)]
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
      lim.eventually (gt_mem_nhds one_pos)] with a ha he hsmall small
    have errOne := he.trans hsmall.le
    have errorAbs := abs_le.mp errOne
    have compare : ref a ≤ exp 1 * R.hitScale a := by
      have h := exp_le_exp.mpr (show log (ref a) ≤ 1 + log (R.hitScale a) by linarith [errorAbs.1])
      rwa [exp_log (pos a),exp_add,exp_log (actualPos a)] at h
    have residual := calibrated_width_residual (w := lateralSign p.sign * ref a) errOne
    have divEq : lateralSign p.sign * ref a / exp (log (ref a)) = lateralSign p.sign := by
      rw [exp_log (pos a),mul_div_assoc,div_self (ne_of_gt (pos a)),mul_one]
    rw [divEq,exp_log (actualPos a),abs_mul,absSign,one_mul,abs_of_pos (pos a)] at residual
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

/-- Instantiate the lift calibration using the finite logarithms
of its width on the reference and hit records. -/
theorem calibrated_of_power_records (mode : R.mode = .promotion d b' p ξ)
    {N M : ℕ} (ref : ℕ → ℝ) (x y : ℕ → Space N)
    (a : Space M) (u : Fin M → Space N → ℝ)
    {c K : ℝ} {roomPower precision accuracy : ℕ}
    (hc : 0 < c) (hK : 0 ≤ K) (room : roomPower < precision)
    (large : accuracy+1 < precision)
    (pos : ∀ t, 0 < ref t) (lim : Tendsto ref atTop (𝓝 0))
    (actualPos : ∀ t, 0 < R.hitScale t)
    (physical : ∀ᶠ t in atTop, R.physicalWidth (R.referenceIndex t) = lateralSign p.sign * ref t)
    (atReference : ∀ᶠ t in atTop, log (ref t) = ∑ j, a j * u j (x t))
    (atHit : ∀ᶠ t in atTop, log (R.hitScale t) = ∑ j, a j * u j (y t))
    (jets : ∀ j, a j ≠ 0 → LogJetBound (fun t => ball (x t) (c * ref t ^ roomPower)) ref 1 (u j))
    (smooth : ∀ᶠ t in atTop, ∀ z ∈ ball (x t) (c * ref t ^ roomPower), ∀ j, ContDiffAt ℝ 1 (u j) z)
    (shift : ∀ᶠ t in atTop, dist (y t) (x t) ≤ K * ref t ^ precision) :
    R.Calibrated ∧ R.CalibratedAt accuracy := by
  apply R.calibrated_of_power_log_error mode ref accuracy pos lim actualPos physical
  have error := power_record_logarithms a u hc hK room large pos lim jets smooth shift
  filter_upwards [error,atReference,atHit] with t he hx hy
  rwa [hx,hy]

#print axioms calibrated_of_power_log_error
#print axioms calibrated_of_power_records

end Hilbert16.CleanRoom.LiftRequest

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Metric Real Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V : Endpoint source} {R R' : FloorPlan I} {B : Segment X I V} {δ : NumericalWidth}

/-- The finite logarithms of the realized floor, evaluated at the actual
reference and the corrected records on the same clock, preserve Realizes
when the record error is a sufficiently high power of the floor. -/
theorem realizes_at_power_records {N M : ℕ} (x y : ℕ → Space N)
    (a : Space M) (u : Fin M → Space N → ℝ) {c K : ℝ} {roomPower precision : ℕ}
    (hc : 0 < c) (hK : 0 ≤ K) (room : roomPower < precision)
    (realizes : R.Realizes B δ) (clock : R'.extension.subsequence = R.extension.subsequence)
    (atReference : ∀ᶠ t in atTop, log (R.value t) = ∑ j, a j * u j (x t))
    (atHit : ∀ᶠ t in atTop, log (R'.value t) = ∑ j, a j * u j (y t))
    (jets : ∀ j, a j ≠ 0 → LogJetBound (fun t => ball (x t) (c * R.value t ^ roomPower)) R.value 1 (u j))
    (smooth : ∀ᶠ t in atTop, ∀ z ∈ ball (x t) (c * R.value t ^ roomPower), ∀ j, ContDiffAt ℝ 1 (u j) z)
    (shift : ∀ᶠ t in atTop, dist (y t) (x t) ≤ K * R.value t ^ precision) : R'.Realizes B δ := by
  apply realizes_after_log_record_error realizes clock
  have error := power_record_logarithms a u hc hK room (by omega : 0 < precision)
    R.positive realizes.1 jets smooth shift
  filter_upwards [error,atReference,atHit] with t he hx hy
  rw [hx,hy]
  simpa only [pow_zero] using he

#print axioms realizes_at_power_records

end Hilbert16.CleanRoom.FloorPlan
