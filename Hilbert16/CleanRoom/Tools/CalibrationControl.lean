import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-!
# Controls for the calibration at the corrected center hit

Source: `05-elimination.tex:245–251,389–400,839–861,1009–1012`.

Part N (the actual definitions).
N1. The thickness parameter divides by the width at the corrected hit.
N2. At the corrected hit the width times the parameter is the desired
    physical coordinate: no calibration miss.
N3. A parameter formed with the width at the start records misses it by
    the physical coordinate times the width ratio minus one.
N4. The corrected ambient hit carries the desired physical coordinate.
N5. A promotion calibrated exactly at the hit is calibrated at every power.
Part Q (quantity shapes, Mathlib only), each rejected by a calibration with
the width at the start records and accepted by one at the corrected records:
Q1. power_offset: offset `w ^ A` of the records.
Q2. inner_offset: offset `1/(a+1)` of an inner width, outer width `(1/2)^a`.
Part R (the record reference of a measured member, Mathlib only): records
that land at the exact hit of a completed block, offset from its start by a
fixed power `r ^ A0`, measured with member error `O(r ^ A)`:
R1. start_reference_fails: rejected by the start reference (the reference
    `I.anchors.point (s ..)` of the former `MeasuredMember` clause).
R2. hit_reference_holds: accepted by the hit reference
    (`I.inputAt V B.earlier (V.anchors.point (v a))`, Recursion.lean).
-/

set_option autoImplicit false
noncomputable section

open Filter Topology

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

namespace CalibrationHit

/-- N1. The thickness parameter divides by the width at the corrected hit. -/
theorem calibrated_thickness_hit (R : LiftRequest X I L) {d l : ℕ} (b : Space l)
    (u : Space 1) (floor : ThicknessFloor d l I.m I.k) (hm : R.mode = .thickness b u floor)
    (t : ℕ) :
    R.calibratedParameter t = R.physicalWidth (R.referenceIndex t) /
      R.width.current I (R.ambientHit t) ^ R.mode.power := by
  unfold LiftRequest.calibratedParameter LiftRequest.hitScale
  rw [hm]

/-- N2. No calibration miss at the corrected hit. -/
theorem thickness_hit_exact (R : LiftRequest X I L) {d l : ℕ} (b : Space l)
    (u : Space 1) (floor : ThicknessFloor d l I.m I.k) (hm : R.mode = .thickness b u floor)
    (t : ℕ) (h : R.hitScale t ≠ 0) :
    R.hitScale t * R.calibratedParameter t = R.physicalWidth (R.referenceIndex t) := by
  have e : R.calibratedParameter t = R.physicalWidth (R.referenceIndex t) / R.hitScale t := by
    unfold LiftRequest.calibratedParameter
    rw [hm]
  rw [e]
  field_simp

/-- N3. A thickness parameter formed with the width at the start
records misses the desired physical coordinate by that coordinate times the
ratio of the hit and start widths minus one. -/
theorem start_parameter_miss (R : LiftRequest X I L) (t : ℕ)
    (h : R.scale (R.referenceIndex t) ≠ 0) :
    R.hitScale t * (R.physicalWidth (R.referenceIndex t) / R.scale (R.referenceIndex t)) -
        R.physicalWidth (R.referenceIndex t) =
      R.physicalWidth (R.referenceIndex t) *
        (R.hitScale t / R.scale (R.referenceIndex t) - 1) := by
  field_simp

/-- N4. The corrected ambient hit carries the desired physical coordinate. -/
theorem ambientHit_transverse (R : LiftRequest X I L) (t : ℕ) :
    R.ambientHit t (Fin.castAdd I.k (Fin.cast R.augmented.1.symm (Fin.last J.n))) =
      R.physicalWidth (R.referenceIndex t) := by
  unfold LiftRequest.ambientHit
  rw [Fin.append_left]
  simp

/-- N5. A promotion calibrated exactly at the hit is calibrated at every power. -/
theorem promotion_calibratedAt_of_exact (R : LiftRequest X I L) {l d : ℕ} {b : Space l}
    {p : Promotion l I.m I.k} {ξ : Fin e} (hm : R.mode = .promotion d b p ξ)
    (exact : ∀ᶠ t in atTop,
      R.physicalWidth (R.referenceIndex t) = lateralSign p.sign * R.hitScale t)
    (nonneg : ∀ᶠ t in atTop, 0 ≤ R.hitScale t) (accuracy : ℕ) :
    R.CalibratedAt accuracy := by
  unfold LiftRequest.CalibratedAt
  rw [hm]
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [exact, nonneg] with t h1 h2
  rw [h1, sub_self, abs_zero, one_mul]
  exact pow_nonneg h2 _

/-- The correction asks for `Corrected k` exactly when the calibration
at the hit is accurate to the corresponding power. -/
theorem correction_demands {e' r' : ℕ} {V : Segment X I E} (R : LiftRequest X I L)
    (M : Layout V e' r') (ρ : ℕ → ℝ) (old new : Powers) (threshold accuracy : ℕ)
    (h : R.correction M ρ old new threshold accuracy) (cal : R.Calibrated) (k : ℕ)
    (hk : k ≤ accuracy) (calk : R.CalibratedAt (threshold + k)) : R.Corrected M ρ old new k :=
  (h cal).2 k hk calk

/-- For a thickness the calibration at the hit is no premise at all. -/
theorem thickness_calibratedAt (R : LiftRequest X I L) {d l : ℕ} (b : Space l)
    (u : Space 1) (floor : ThicknessFloor d l I.m I.k) (hm : R.mode = .thickness b u floor)
    (accuracy : ℕ) : R.CalibratedAt accuracy := by
  unfold LiftRequest.CalibratedAt
  rw [hm]
  trivial

end CalibrationHit

namespace CalibrationControl

/-! ## Part Q -/

/-- The miss of a calibration with `sI` (width at the uncorrected records)
while the lifted point carries the width `sI * exp (-δ)` at the corrected
records is at least `w * δ / 2`. -/
theorem calibration_miss {w sI δ : ℝ} (hw : 0 ≤ w) (hs : 0 < sI) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) : w * δ / 2 ≤ |sI * Real.exp (-δ) * (w / sI) - w| := by
  have e : sI * Real.exp (-δ) * (w / sI) - w = -(w * (1 - Real.exp (-δ))) := by
    field_simp
    ring
  rw [e, abs_neg]
  have hexp : Real.exp (-δ) ≤ 1 - δ / 2 := by
    have h2 : δ + 1 ≤ Real.exp δ := Real.add_one_le_exp δ
    have h3 : Real.exp (-δ) * Real.exp δ = 1 := by rw [← Real.exp_add]; simp
    have hE : 0 < Real.exp (-δ) := Real.exp_pos _
    have h4 : Real.exp (-δ) * (δ + 1) ≤ 1 := by
      calc Real.exp (-δ) * (δ + 1) ≤ Real.exp (-δ) * Real.exp δ :=
            mul_le_mul_of_nonneg_left h2 hE.le
        _ = 1 := h3
    by_contra hc
    rw [not_le] at hc
    have : (1 - δ / 2) * (δ + 1) < Real.exp (-δ) * (δ + 1) :=
      mul_lt_mul_of_pos_right hc (by linarith)
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  have hpos : 0 ≤ w * (1 - Real.exp (-δ)) := mul_nonneg hw (by linarith [Real.exp_pos (-δ)])
  rw [abs_of_nonneg hpos]
  nlinarith

theorem offset_of_miss {w sI δ : ℕ → ℝ} (hw : ∀ a, 0 < w a) (hs : ∀ a, 0 < sI a)
    (h0 : ∀ a, 0 ≤ δ a) (h1 : ∀ a, δ a ≤ 1) {k : ℕ} (hk : 1 ≤ k) {K : ℝ}
    (hmiss : ∀ᶠ a in atTop, |sI a * Real.exp (-δ a) * (w a / sI a) - w a| ≤ K * w a ^ k) :
    ∀ᶠ a in atTop, δ a ≤ 2 * K * w a ^ (k - 1) := by
  filter_upwards [hmiss] with a ha
  have lo := calibration_miss (hw a).le (hs a) (h0 a) (h1 a)
  have hk' : w a ^ k = w a * w a ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hk'] at ha
  have : w a * δ a ≤ w a * (2 * K * w a ^ (k - 1)) := by nlinarith
  exact le_of_mul_le_mul_left this (hw a)

/-- Q1 with the width at the start records: the calibration with the start width misses by
more than `O(w ^ k)` for `k ≥ A + 2`. -/
theorem power_offset_rejected_start (A k : ℕ) (hk : A + 2 ≤ k) :
    let w : ℕ → ℝ := fun a => (1 / 2 : ℝ) ^ a
    ¬ ∃ K : ℝ, ∀ᶠ a in atTop,
      |1 * Real.exp (-(w a ^ A)) * (w a / 1) - w a| ≤ K * w a ^ k := by
  intro w ⟨K, hK⟩
  have hw : ∀ a, 0 < w a := fun a => by positivity
  have hle : ∀ a, w a ≤ 1 := fun a => pow_le_one₀ (by norm_num) (by norm_num)
  have ev := offset_of_miss (w := w) (sI := fun _ => 1) (δ := fun a => w a ^ A) hw
    (fun _ => one_pos) (fun a => pow_nonneg (hw a).le A)
    (fun a => pow_le_one₀ (hw a).le (hle a)) (by omega) hK
  have lim : Tendsto (fun a => 2 * K * w a ^ (k - 1 - A)) atTop (𝓝 0) := by
    have t : Tendsto (fun a => w a) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have := (t.pow (k - 1 - A)).const_mul (2 * K)
    simpa [zero_pow (show k - 1 - A ≠ 0 by omega)] using this
  obtain ⟨a, ha, hb⟩ := (ev.and (lim.eventually (gt_mem_nhds one_pos))).exists
  have split : w a ^ (k - 1) = w a ^ A * w a ^ (k - 1 - A) := by
    rw [← pow_add]; congr 1; omega
  rw [split] at ha
  have hA : 0 < w a ^ A := pow_pos (hw a) A
  have : w a ^ A * 1 ≤ w a ^ A * (2 * K * w a ^ (k - 1 - A)) := by nlinarith
  have := le_of_mul_le_mul_left this hA
  linarith

/-- The calibration with the width at the corrected records has no miss. -/
theorem hit_calibration_exact {w sI δ : ℝ} (hs : 0 < sI) :
    sI * Real.exp (-δ) * (w / (sI * Real.exp (-δ))) - w = 0 := by
  have : sI * Real.exp (-δ) ≠ 0 := (mul_pos hs (Real.exp_pos _)).ne'
  field_simp
  ring

/-- Q1 with the width at the corrected records: calibrating with the width at the corrected records,
the miss is `O(w ^ k)` for every `k`. -/
theorem power_offset_accepted_hit (A k : ℕ) :
    let w : ℕ → ℝ := fun a => (1 / 2 : ℝ) ^ a
    ∃ K : ℝ, ∀ᶠ a in atTop,
      |1 * Real.exp (-(w a ^ A)) * (w a / (1 * Real.exp (-(w a ^ A)))) - w a| ≤
        K * w a ^ k := by
  intro w
  refine ⟨1, Eventually.of_forall fun a => ?_⟩
  rw [hit_calibration_exact one_pos, abs_zero, one_mul]
  positivity

/-- Q2 with the width at the start records: an inner-width offset with outer width `(1/2)^a`
misses by more than `O(w ^ k)` for every `k ≥ 2`. -/
theorem inner_offset_rejected_start (k : ℕ) (hk : 2 ≤ k) :
    let w : ℕ → ℝ := fun a => (1 / 2 : ℝ) ^ a
    let δ : ℕ → ℝ := fun a => 1 / ((a : ℝ) + 1)
    ¬ ∃ K : ℝ, ∀ᶠ a in atTop,
      |1 * Real.exp (-δ a) * (w a / 1) - w a| ≤ K * w a ^ k := by
  intro w δ ⟨K, hK⟩
  have hw : ∀ a, 0 < w a := fun a => by positivity
  have hδ0 : ∀ a, 0 ≤ δ a := fun a => by positivity
  have hδ1 : ∀ a, δ a ≤ 1 := fun a => by
    show 1 / ((a : ℝ) + 1) ≤ 1
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  have ev := offset_of_miss (w := w) (sI := fun _ => 1) (δ := δ) hw (fun _ => one_pos)
    hδ0 hδ1 (by omega) hK
  have lim : Tendsto (fun a : ℕ => 2 * K * (((a : ℝ) + 1) * w a ^ (k - 1))) atTop (𝓝 0) := by
    have base : Tendsto (fun a : ℕ => (a : ℝ) ^ 1 * ((1 / 2 : ℝ) ^ (k - 1)) ^ a) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
        (by rw [abs_of_pos (by positivity)]; exact pow_lt_one₀ (by norm_num) (by norm_num)
              (by omega))
    have base2 : Tendsto (fun a : ℕ => ((1 / 2 : ℝ) ^ (k - 1)) ^ a) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
    have sum := base.add base2
    have eq : ∀ a : ℕ, (a : ℝ) ^ 1 * ((1 / 2 : ℝ) ^ (k - 1)) ^ a + ((1 / 2 : ℝ) ^ (k - 1)) ^ a =
        ((a : ℝ) + 1) * w a ^ (k - 1) := by
      intro a
      simp only [w, pow_one, ← pow_mul, mul_comm (k - 1) a]
      ring
    simp only [eq, add_zero] at sum
    simpa using sum.const_mul (2 * K)
  obtain ⟨a, ha, hb⟩ := (ev.and (lim.eventually (gt_mem_nhds one_pos))).exists
  have hpos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have : δ a * ((a : ℝ) + 1) = 1 := by
    show 1 / ((a : ℝ) + 1) * ((a : ℝ) + 1) = 1
    field_simp
  have h2 : δ a * ((a : ℝ) + 1) ≤ 2 * K * w a ^ (k - 1) * ((a : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right ha hpos.le
  nlinarith

/-- Q2 with the width at the corrected records: no miss at the corrected records. -/
theorem inner_offset_accepted_hit (k : ℕ) :
    let w : ℕ → ℝ := fun a => (1 / 2 : ℝ) ^ a
    let δ : ℕ → ℝ := fun a => 1 / ((a : ℝ) + 1)
    ∃ K : ℝ, ∀ᶠ a in atTop,
      |1 * Real.exp (-δ a) * (w a / (1 * Real.exp (-δ a))) - w a| ≤ K * w a ^ k := by
  intro w δ
  refine ⟨1, Eventually.of_forall fun a => ?_⟩
  rw [hit_calibration_exact one_pos, abs_zero, one_mul]
  positivity

/-- R1, rejected at the start reference: the member records are the exact-hit
records `start + r ^ A0` up to the member error `ε = O(r ^ A)`. Measured
against the start anchors, no accuracy `j > A0` holds, for any member
accuracy `A > A0`. -/
theorem start_reference_fails (A0 A j : ℕ) (hj : A0 < j) (hA : A0 < A) (ε : ℕ → ℝ)
    (hε : ∀ a, |ε a| ≤ ((1 / 2 : ℝ) ^ a) ^ A) :
    ¬ ∃ K : ℝ, ∀ᶠ a in atTop,
      |((1 / 2 : ℝ) ^ a) ^ A0 + ε a| ≤ K * ((1 / 2 : ℝ) ^ a) ^ j := by
  rintro ⟨K, hK⟩
  have hpos : ∀ a : ℕ, (0 : ℝ) < (1 / 2 : ℝ) ^ a := fun a => by positivity
  have hhalf : ∀ a : ℕ, 1 ≤ a → (1 / 2 : ℝ) ^ a ≤ 1 / 2 := fun a ha => by
    calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
      _ = 1 / 2 := pow_one _
  have lim : Tendsto (fun a : ℕ => 2 * K * ((1 / 2 : ℝ) ^ a) ^ (j - A0)) atTop (𝓝 0) := by
    have t : Tendsto (fun a : ℕ => (1 / 2 : ℝ) ^ a) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [zero_pow (show j - A0 ≠ 0 by omega)] using (t.pow (j - A0)).const_mul (2 * K)
  obtain ⟨a, ha, hb, h1⟩ :=
    (hK.and ((lim.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 1))).exists
  set x := (1 / 2 : ℝ) ^ a with hx
  have x0 : 0 < x := hpos a
  have xh : x ≤ 1 / 2 := hhalf a h1
  have small : |ε a| ≤ x ^ A0 / 2 := by
    calc |ε a| ≤ x ^ A := hε a
      _ ≤ x ^ (A0 + 1) := pow_le_pow_of_le_one x0.le (by linarith) hA
      _ = x ^ A0 * x := pow_succ _ _
      _ ≤ x ^ A0 * (1 / 2) := mul_le_mul_of_nonneg_left xh (pow_nonneg x0.le _)
      _ = x ^ A0 / 2 := by ring
  have low : x ^ A0 / 2 ≤ |x ^ A0 + ε a| := by
    have hy := neg_abs_le (ε a)
    calc x ^ A0 / 2 ≤ x ^ A0 + ε a := by linarith
      _ ≤ |x ^ A0 + ε a| := le_abs_self _
  have split : x ^ j = x ^ A0 * x ^ (j - A0) := by
    rw [← pow_add]; congr 1; omega
  have key : x ^ A0 / 2 ≤ K * (x ^ A0 * x ^ (j - A0)) := by
    rw [← split]; exact low.trans ha
  have hA0 : 0 < x ^ A0 := pow_pos x0 A0
  have : x ^ A0 * 1 ≤ x ^ A0 * (2 * K * x ^ (j - A0)) := by nlinarith
  have := le_of_mul_le_mul_left this hA0
  linarith

/-- R2, accepted at the hit reference: the same members, measured against the
records at the exact hit, meet every accuracy `j ≤ A`. -/
theorem hit_reference_holds (A j : ℕ) (hj : j ≤ A) (ε : ℕ → ℝ)
    (hε : ∀ a, |ε a| ≤ ((1 / 2 : ℝ) ^ a) ^ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, |ε a| ≤ K * ((1 / 2 : ℝ) ^ a) ^ j := by
  refine ⟨1, one_pos, Eventually.of_forall fun a => ?_⟩
  rw [one_mul]
  exact (hε a).trans (pow_le_pow_of_le_one (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) hj)

end CalibrationControl

end Hilbert16.CleanRoom

#print axioms Hilbert16.CleanRoom.CalibrationHit.calibrated_thickness_hit
#print axioms Hilbert16.CleanRoom.CalibrationHit.thickness_hit_exact
#print axioms Hilbert16.CleanRoom.CalibrationHit.start_parameter_miss
#print axioms Hilbert16.CleanRoom.CalibrationHit.ambientHit_transverse
#print axioms Hilbert16.CleanRoom.CalibrationHit.promotion_calibratedAt_of_exact
#print axioms Hilbert16.CleanRoom.CalibrationHit.correction_demands
#print axioms Hilbert16.CleanRoom.CalibrationHit.thickness_calibratedAt
#print axioms Hilbert16.CleanRoom.CalibrationControl.power_offset_rejected_start
#print axioms Hilbert16.CleanRoom.CalibrationControl.power_offset_accepted_hit
#print axioms Hilbert16.CleanRoom.CalibrationControl.inner_offset_rejected_start
#print axioms Hilbert16.CleanRoom.CalibrationControl.inner_offset_accepted_hit
#print axioms Hilbert16.CleanRoom.CalibrationControl.start_reference_fails
#print axioms Hilbert16.CleanRoom.CalibrationControl.hit_reference_holds
