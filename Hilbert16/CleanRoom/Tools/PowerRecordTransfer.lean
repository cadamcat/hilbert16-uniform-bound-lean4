import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.PhysicalFloor
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.CorrectedReferenceWidth
import Hilbert16.CleanRoom.Tools.ReferenceFloorTransfer
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.EliminationNumerics.Basic
/-! # Calibrated widths under power-small changes of records

The reference is taken at the desired physical point. Fixed logarithmic
jet losses on a power ball are absorbed by asking for a higher power of
accuracy in the record correction. The log comparison of the width
then persists on the corrected records.
Sources: `05-elimination.tex:388–401,508–526,649–651`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Real Hilbert16.Blueprint Hilbert16.EliminationNumerics
open scoped Topology

/-- Once a room power and a requested comparison power are fixed, a
record displacement of a sufficiently high power gives the requested
accuracy for a logarithm with bounded positive jets. -/
theorem LogJetBound.power_record_error {n : ℕ} {r : ℕ → ℝ}
    {x y : ℕ → Space n} {f : Space n → ℝ} {c C : ℝ} {p A q : ℕ}
    (hc : 0 < c) (_hC : 0 ≤ C) (room : p < A) (accuracy : q < A)
    (pos : ∀ a, 0 < r a) (lim : Tendsto r atTop (𝓝 0))
    (jets : LogJetBound (fun a => ball (x a) (c * r a ^ p)) r 1 f)
    (diff : ∀ᶠ a in atTop, ∀ z ∈ ball (x a) (c * r a ^ p), DifferentiableAt ℝ f z)
    (shift : ∀ᶠ a in atTop, dist (y a) (x a) ≤ C * r a ^ A) :
    ∀ᶠ a in atTop, |f (y a) - f (x a)| ≤ r a ^ q := by
  obtain ⟨K,hK,N,bound⟩ := jets
  have entry := eventually_logLoss_mul_pow_le lim pos 0 (A-p) (by omega) C (c/2) (by positivity)
  simp only [pow_zero, one_mul] at entry
  have small := eventually_logLoss_mul_pow_le lim pos N (A-q) (by omega) (K*C) 1 one_pos
  filter_upwards [bound,diff,shift,entry,small] with a hb hd hs he hm
  have radial : r a ^ A = r a ^ (A-p) * r a ^ p := by
    rw [← pow_add]; congr 1; omega
  have accurate : r a ^ A = r a ^ (A-q) * r a ^ q := by
    rw [← pow_add]; congr 1; omega
  have rp : 0 < r a ^ p := pow_pos (pos a) _
  have insideY : y a ∈ ball (x a) (c * r a ^ p) := by
    rw [mem_ball]
    calc dist (y a) (x a) ≤ C * r a ^ A := hs
      _ = (C * r a ^ (A-p)) * r a ^ p := by rw [radial]; ring
      _ ≤ (c/2) * r a ^ p := mul_le_mul_of_nonneg_right he rp.le
      _ < c * r a ^ p := mul_lt_mul_of_pos_right (by linarith) rp
  have insideX : x a ∈ ball (x a) (c * r a ^ p) := mem_ball_self (mul_pos hc rp)
  have der : ∀ z ∈ ball (x a) (c * r a ^ p), ‖fderiv ℝ f z‖ ≤ K * (1 + |log (r a)|)^N := by
    intro z hz
    simpa only [norm_iteratedFDeriv_one] using hb z hz 1 le_rfl le_rfl
  have step := Convex.norm_image_sub_le_of_norm_fderiv_le hd der
    (convex_ball (x a) (c * r a ^ p)) insideX insideY
  rw [Real.norm_eq_abs, ← dist_eq_norm] at step
  calc |f (y a) - f (x a)| ≤ K * (1 + |log (r a)|)^N * dist (y a) (x a) := step
    _ ≤ K * (1 + |log (r a)|)^N * (C * r a ^ A) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (K*C * ((1 + |log (r a)|)^N * r a ^ (A-q))) * r a ^ q := by rw [accurate]; ring
    _ ≤ r a ^ q := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hm (pow_pos (pos a) q).le

/-- A fixed finite linear combination of logarithms, including the
logarithm of a unit, has the same power-small error. -/
theorem power_record_logarithms {n m : ℕ} {r : ℕ → ℝ}
    {x y : ℕ → Space n} {c C : ℝ} {p A q : ℕ}
    (a : Space m) (u : Fin m → Space n → ℝ)
    (hc : 0 < c) (hC : 0 ≤ C) (room : p < A) (accuracy : q < A)
    (pos : ∀ i, 0 < r i) (lim : Tendsto r atTop (𝓝 0))
    (jets : ∀ j, a j ≠ 0 → LogJetBound (fun i => ball (x i) (c * r i ^ p)) r 1 (u j))
    (smooth : ∀ᶠ i in atTop, ∀ z ∈ ball (x i) (c * r i ^ p), ∀ j, ContDiffAt ℝ 1 (u j) z)
    (shift : ∀ᶠ i in atTop, dist (y i) (x i) ≤ C * r i ^ A) :
    ∀ᶠ i in atTop, |(∑ j, a j * u j (y i)) - ∑ j, a j * u j (x i)| ≤ r i ^ q := by
  apply (LogJetBound.linear a u smooth jets).power_record_error hc hC room accuracy pos lim _ shift
  filter_upwards [smooth] with i hi z hz
  exact DifferentiableAt.fun_sum fun j _ => (hi z hz j).differentiableAt one_ne_zero |>.const_mul (a j)

namespace FloorPlan

open Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {W : PacketRegimeWitness P.core} {source : RootCertificate P W}
  {X I V : Endpoint source} {R R' : FloorPlan I} {B : Segment X I V} {δ : NumericalWidth}

/-- A bounded additive log error suffices for transfer of the numerical
floor comparison on the same clock, including convergence to zero. -/
theorem realizes_after_log_record_error (realizes : R.Realizes B δ)
    (clock : R'.extension.subsequence = R.extension.subsequence)
    (error : ∀ᶠ a in atTop, |log (R'.value a) - log (R.value a)| ≤ 1) : R'.Realizes B δ := by
  obtain ⟨lim,c,K,hc,hK,cmp⟩ := realizes
  have upper : ∀ᶠ a in atTop, R'.value a ≤ exp 1 * R.value a := by
    filter_upwards [error] with a he
    rw [abs_le] at he
    have h : log (R'.value a) ≤ 1 + log (R.value a) := by linarith [he.2]
    have e := exp_le_exp.mpr h
    rwa [exp_log (R'.positive a), exp_add, exp_log (R.positive a)] at e
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using lim.const_mul (exp 1))
    (Eventually.of_forall fun a => (R'.positive a).le) upper,
    c/2,2*K,by positivity,by positivity,?_⟩
  filter_upwards [cmp,error,lim.eventually (gt_mem_nhds (exp_pos (-2)))] with a hr he small
  have logSmall : log (R.value a) < -2 := (log_lt_iff_lt_exp (R.positive a)).mpr small
  rw [abs_le] at he
  have logSmall' : log (R'.value a) < 0 := by linarith [he.2]
  rw [abs_of_neg (by linarith : log (R.value a) < 0)] at hr
  rw [clock, abs_of_neg logSmall']
  constructor <;> linarith [hr.1,hr.2,he.1,he.2]

end FloorPlan

namespace CorrectedReferenceWidth

/-- The saturated counterexample has an absolute displacement that
exceeds every constant multiple of every positive power of its width. -/
theorem free_correction_exceeds_power (A : ℕ) (hA : 1 ≤ A) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ a in atTop, C * (numerical oldFlag).value a ^ A < newFlag.scale a 2 - oldFlag.scale a 2 := by
  have top : Tendsto parameter atTop atTop := by
    apply ((tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_mul_atTop
      (by norm_num : 0 < (2 : ℝ)⁻¹)).congr
    intro a
    change (2 : ℝ)⁻¹ * exp ((a : ℝ) + 1) = exp ((a : ℝ) + 1) / 2
    ring
  filter_upwards [(tendsto_exp_atTop.comp top).eventually_ge_atTop C] with a large
  have eq : newFlag.scale a 2 - oldFlag.scale a 2 = exp (-parameter a) := by
    change (before a + exp (-parameter a)) - before a = _
    ring
  have w : (numerical oldFlag).value a = exp (-exp (exp (2 * parameter a))) := rfl
  have wpow : (numerical oldFlag).value a ^ A ≤ (numerical oldFlag).value a := by
    simpa only [pow_one] using pow_le_pow_of_le_one ((numerical oldFlag).positive a).le ((numerical oldFlag).small a) hA
  rw [eq]
  calc C * (numerical oldFlag).value a ^ A ≤ C * (numerical oldFlag).value a := mul_le_mul_of_nonneg_left wpow hC
    _ ≤ exp (parameter a) * (numerical oldFlag).value a := mul_le_mul_of_nonneg_right large ((numerical oldFlag).positive a).le
    _ < exp (-parameter a) := by
      rw [w, ← exp_add]
      apply exp_lt_exp.mpr
      linarith [add_one_le_exp (2 * parameter a), add_one_le_exp (exp (2 * parameter a))]

end CorrectedReferenceWidth

#print axioms LogJetBound.power_record_error
#print axioms power_record_logarithms
#print axioms FloorPlan.realizes_after_log_record_error
#print axioms CorrectedReferenceWidth.free_correction_exceeds_power

end Hilbert16.CleanRoom
