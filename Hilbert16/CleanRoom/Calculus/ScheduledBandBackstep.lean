import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BoundedHistoryRates
import Hilbert16.CleanRoom.Calculus.EnteringReadyWindows
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.Targets
/-! # The uniform backstep for a single-band comparison

The left vertical is a safe column on a fixed interval. The
logarithm there is at most a third of its value on the target
column. All numerical comparisons are ready from this vertical
onwards, including the actual start of the response.
Source: `02-flags.tex:501–508`, `03-separation.tex:149–172,435–499`,
`04-calculus.tex:46–77,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

def bandSpan : ℝ := 2 * Real.log 3 + 1

theorem bandSpan_pos : 0 < bandSpan := by
  unfold bandSpan
  linarith [Real.log_pos (show (1 : ℝ) < 3 by norm_num)]

private theorem log_third (P : FreePath F) (j : Fin m) {a u : ℝ}
    (length : a + 2 * Real.log 3 ≤ u)
    (positive : ∀ t ∈ Icc a u, 1 < P.referenceLog j t)
    (lower : ∀ t ∈ Icc a u, P.referenceLog j t ≤ 2 * P.rate j t) :
    3 * P.referenceLog j a ≤ P.referenceLog j u := by
  have before : a < u := by linarith [Real.log_pos (show (1 : ℝ) < 3 by norm_num)]
  let f := P.referenceLog j
  have diff : Differentiable ℝ f := (P.referenceLog_smooth j).differentiable (by simp)
  have nonzero (t) (ht : t ∈ Icc a u) : f t ≠ 0 := (zero_lt_one.trans (positive t ht)).ne'
  let g (t : ℝ) := Real.log (f t)
  have logDiff (t) (ht : t ∈ Icc a u) : DifferentiableAt ℝ g t := (diff t).log (nonzero t ht)
  obtain ⟨t, ht, slope⟩ := exists_deriv_eq_slope g before
    (fun t ht => (logDiff t ht).continuousAt.continuousWithinAt)
    (fun t ht => (logDiff t (Ioo_subset_Icc_self ht)).differentiableWithinAt)
  have mem := Ioo_subset_Icc_self ht
  have gt := zero_lt_one.trans (positive t mem)
  have ratio : deriv g t = P.rate j t / f t :=
    ((diff t).hasDerivAt.log (nonzero t mem)).deriv
  have half : (1 / 2 : ℝ) ≤ deriv g t := by
    rw [ratio, le_div_iff₀ gt]
    change 1 / 2 * P.referenceLog j t ≤ P.rate j t
    linarith [lower t mem]
  rw [slope, le_div_iff₀ (sub_pos.mpr before)] at half
  have start := zero_lt_one.trans (positive a (left_mem_Icc.mpr before.le))
  have finish := zero_lt_one.trans (positive u (right_mem_Icc.mpr before.le))
  rw [← Real.log_le_log_iff (by positivity) finish, Real.log_mul (by norm_num) start.ne']
  change Real.log 3 + g a ≤ g u
  linarith

theorem safeLeftColumn (regime : PacketRegimeWitness C) (O : FlagPacketResponse A seed)
    (rates : CommonFar A A.threshold)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (short : R.safeIntervalLength ≤ 1) {H : RateThreshold m} (common : CommonFar A H) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ i u, (A.test i).geometry.commonStart + bandSpan + 3 < u → gate.Ready (A.test i).path u →
        ∃ a : ℝ, (O.family.test i).geometry.commonStart < a ∧ u - bandSpan ≤ a ∧ a < u ∧
          SafeColumn (O.evaluation i) O.bounds.threshold O.bounds.constant a ∧
          (∀ j, 3 * (O.family.test i).path.referenceLog j a ≤ (O.family.test i).path.referenceLog j u) ∧
          ∀ t, a ≤ t → H.Ready (A.test i).path t := by
  obtain ⟨L, cl, lower⟩ := boundedFamily_rateLower regime A
  let W : RateThreshold m := ⟨H.comparisons ++ L.comparisons ++ O.threshold.comparisons ++
    O.bounds.threshold.comparisons⟩
  have cw : CommonFar A W := by
    intro e he
    simp only [W, List.mem_append] at he
    rcases he with ((h | h) | h) | h
    · exact common e h
    · exact cl e h
    · obtain ⟨d, hd, eq⟩ := O.threshold_expressions e h
      rw [eq]
      exact rates d hd
    · obtain ⟨d, hd, eq⟩ := O.bounds.threshold_expressions e h
      obtain ⟨x, hx, same⟩ := O.family_threshold_expressions d hd
      rw [eq, same]
      exact rates x hx
  obtain ⟨gate, named, windows⟩ := controlledFamily_ready_entering_window_of_explicit A
    (LeftSlack.blockShape_of_saturated regime.flag_saturated) explicit bandSpan_pos.le cw
  refine ⟨gate, named, fun i u past ready => ?_⟩
  let v := u - bandSpan
  have window (t) (ht : v ≤ t) := windows i u past ready t ht
  have cut : (A.test i).workingAnchor - R.backstep < v := by
    rw [← (A.test i).geometry_backstep]
    unfold v
    linarith
  have response := (O.full_forward_ray i v cut
    (fun d hd => window v le_rfl d (List.mem_append_left _ (List.mem_append_right _ hd))) true).1
  rw [Complex.ofReal_re, (O.family.test i).geometry.common_start] at response
  obtain ⟨a, ha, safe⟩ := O.bounds.safe_columns i v response
    (fun t ht => (O.ready_iff i _ _).mpr (fun d hd => window t ht.1 d (List.mem_append_right _ hd)))
  have gap : a + 2 * Real.log 3 ≤ u := by
    have le := ha.2
    unfold v bandSpan at le
    linarith
  refine ⟨a, response.trans_le ha.1, ha.1, by linarith [Real.log_pos (show (1 : ℝ) < 3 by norm_num)],
    safe, fun j => ?_, fun t ht d hd => window t (ha.1.trans ht) d
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hd)))⟩
  rw [← (O.same_inputs i).2.1]
  apply log_third _ j gap
  · intro t ht
    apply (A.test i).geometry.reference_positive true j j
    rw [(A.test i).geometry.common_start, (A.test i).geometry_backstep]
    exact cut.trans_le (ha.1.trans ht.1)
  · intro t ht
    exact lower i t (cut.trans_le (ha.1.trans ht.1)) (fun d hd => window t (ha.1.trans ht.1) d
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hd)))) j

#print axioms safeLeftColumn

end Hilbert16.CleanRoom.Route
