import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalState
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveInfiniteRatioClocks
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.TerminalModels.AdditiveActionCoordinate
import Hilbert16.TerminalModels.BoundedActionInverse
/-! # Actual physical endpoints of a multiplicative additive middle -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAMiddlePhysicalOuter (A : ℝ) (x : Space a) : ℝ :=
  (C.layout x).1 * boundedActionCoordinate
    ((C.layout x).2.2.1, ((C.layout x).2.1 / A) / (C.layout x).1)

theorem additiveA_original_action_monotone {x : Space a} (hx : x ∈ K.domain) :
    StrictMonoOn (action (C.layout x).1 (C.layout x).2.2.1) (Ici (C.layout x).1) := by
  have h := additiveAAction_admitted C hx
  have hγ : |(C.layout x).2.2.1 * (C.layout x).1| ≤ (C.layout x).1 / 2 := by
    rw [abs_mul, abs_of_pos h.1]
    nlinarith only [mul_lt_mul_of_pos_right h.2.1 h.1, h.1]
  exact strictMonoOn_additiveAction _ _ h.1 hγ

/-- The middle endpoints lie strictly inside the old physical interval.
The right endpoint has old action Q/A and the exact new outer action.
Source: 10-terminal.tex:316–330,890–945; 11-counting.tex:724–778. -/
theorem additiveAMiddlePhysicalOuter_spec {x : Space a} (hx : x ∈ K.domain)
    (A : ℝ) (hA : 1 < A)
    (hmiddle : additiveMiddleInner A (C.layout x).1 <
      additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1) :
    additiveMiddleInner A (C.layout x).1 < additiveAMiddlePhysicalOuter C A x ∧
      additiveAMiddlePhysicalOuter C A x < C.outerEndpoint x ∧
      action (C.layout x).1 (C.layout x).2.2.1 (additiveAMiddlePhysicalOuter C A x) =
        (C.layout x).2.1 / A ∧
      action (additiveMiddleInner A (C.layout x).1) (additiveMiddleDelta A (C.layout x).2.2.1)
        (additiveAMiddlePhysicalOuter C A x) =
        additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 := by
  have h := additiveAAction_admitted C hx
  have hApos := zero_lt_one.trans hA
  have hmono := additiveA_original_action_monotone C hx
  have hleft : (C.layout x).1 < A * (C.layout x).1 := by nlinarith only [hA, h.1]
  have hcut : action (C.layout x).1 (C.layout x).2.2.1 (A * (C.layout x).1) <
      (C.layout x).2.1 / A := by
    have heq : A * (C.layout x).1 / (C.layout x).1 = A := mul_div_cancel_right₀ A h.1.ne'
    dsimp only [action]
    rw [heq]
    dsimp only [additiveMiddleInner, additiveMiddleOuter] at hmiddle
    linarith only [hmiddle]
  have hqaction : action (C.layout x).1 (C.layout x).2.2.1 (C.layout x).1 = (C.layout x).1 := by
    simp [action, h.1.ne']
  have hqQ : (C.layout x).1 < (C.layout x).2.1 / A := by
    have hh := hmono (show (C.layout x).1 ∈ Ici (C.layout x).1 from le_refl ((C.layout x).1))
      (show A * (C.layout x).1 ∈ Ici (C.layout x).1 from hleft.le) hleft
    rw [hqaction] at hh
    exact hh.trans hcut
  have hratio : 1 ≤ ((C.layout x).2.1 / A) / (C.layout x).1 :=
    (le_div_iff₀ h.1).mpr (by simpa only [one_mul] using hqQ.le)
  have hp := boundedActionCoordinate_spec
    ((C.layout x).2.2.1, ((C.layout x).2.1 / A) / (C.layout x).1)
    ⟨h.2.1, by linarith only [hratio]⟩
  have hge : (C.layout x).1 ≤ additiveAMiddlePhysicalOuter C A x := by
    have hy := boundedActionCoordinate_ge_one _ _ h.2.1 hratio
    change _ ≤ (C.layout x).1 * _
    nlinarith only [mul_le_mul_of_nonneg_left hy h.1.le]
  have ha : action (C.layout x).1 (C.layout x).2.2.1 (additiveAMiddlePhysicalOuter C A x) =
      (C.layout x).2.1 / A := by
    have hy : additiveAMiddlePhysicalOuter C A x / (C.layout x).1 =
        boundedActionCoordinate ((C.layout x).2.2.1, ((C.layout x).2.1 / A) / (C.layout x).1) := by
      dsimp only [additiveAMiddlePhysicalOuter]
      field_simp [h.1.ne']
    dsimp only [action]
    rw [hy]
    have hroot := congrArg (fun u : ℝ => (C.layout x).1 * u) hp.2.1
    dsimp only at hroot
    have hcancel : (C.layout x).1 * (((C.layout x).2.1 / A) / (C.layout x).1) =
        (C.layout x).2.1 / A := by field_simp [h.1.ne']
    rw [hcancel] at hroot
    dsimp only [additiveAMiddlePhysicalOuter]
    nlinarith only [hroot]
  have hstrict : A * (C.layout x).1 < additiveAMiddlePhysicalOuter C A x := by
    by_contra! hn
    have hb := hmono.monotoneOn hge hleft.le hn
    rw [ha] at hb
    exact (not_lt_of_ge hb) hcut
  have hQpos : 0 < (C.layout x).2.1 := by
    have hQ : 4 * (C.layout x).1 < (C.layout x).2.1 := ((C.admitted x).mp hx).2.1
    linarith only [hQ, h.1]
  have hright : additiveAMiddlePhysicalOuter C A x < C.outerEndpoint x := by
    by_contra! hn
    have hb := hmono.monotoneOn (C.endpoint x hx).1.le hge hn
    have he : action (C.layout x).1 (C.layout x).2.2.1 (C.outerEndpoint x) = (C.layout x).2.1 :=
      (C.endpoint x hx).2
    rw [he, ha] at hb
    exact (not_lt_of_ge hb) (div_lt_self hQpos hA)
  exact ⟨hstrict, hright, ha,
    additiveMiddleOuter_action A _ _ _ _ hApos h.1 (h.1.trans_le hge) ha⟩

theorem additiveA_original_action_bounds {x : Space a} (hx : x ∈ K.domain) {w : ℝ}
    (hw : (C.layout x).1 < w) :
    w / 2 ≤ action (C.layout x).1 (C.layout x).2.2.1 w ∧
      action (C.layout x).1 (C.layout x).2.2.1 w ≤ 3 * w / 2 := by
  have h := additiveAAction_admitted C hx
  have hγ : |(C.layout x).2.2.1 * (C.layout x).1| ≤ (C.layout x).1 / 2 := by
    rw [abs_mul, abs_of_pos h.1]
    nlinarith only [mul_lt_mul_of_pos_right h.2.1 h.1, h.1]
  exact (additive_action_endpoint_bounds _ _ _ h.1 hw hγ).2

/-- A fixed sufficiently large cut leaves an entire doubled interval
after the right middle endpoint in the reverse damped orientation.
All points and comparisons belong to the original physical interval. -/
theorem additiveAMiddlePhysicalOuter_bounds {x : Space a} (hx : x ∈ K.domain)
    (A : ℝ) (hA : 8 ≤ A)
    (hmiddle : additiveMiddleInner A (C.layout x).1 <
      additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1) :
    (2 / 3 : ℝ) * ((C.layout x).2.1 / A) ≤ additiveAMiddlePhysicalOuter C A x ∧
      2 * additiveAMiddlePhysicalOuter C A x ≤ C.outerEndpoint x := by
  have hAone : 1 < A := by linarith only [hA]
  have hApos := zero_lt_one.trans hAone
  have hq := (additiveAAction_admitted C hx).1
  have hcut : (C.layout x).1 < A * (C.layout x).1 := by nlinarith only [hAone, hq]
  have hp := additiveAMiddlePhysicalOuter_spec C hx A hAone hmiddle
  have hqw : (C.layout x).1 < additiveAMiddlePhysicalOuter C A x := hcut.trans hp.1
  have hwb := additiveA_original_action_bounds C hx hqw
  rw [hp.2.2.1] at hwb
  have hpb := additiveA_original_action_bounds C hx (C.endpoint x hx).1
  have he : action (C.layout x).1 (C.layout x).2.2.1 (C.outerEndpoint x) = (C.layout x).2.1 :=
    (C.endpoint x hx).2
  rw [he] at hpb
  have hprod := (le_div_iff₀ hApos).mp hwb.1
  constructor <;> nlinarith only [hwb.2, hprod, hpb.2, hA, hq.trans hqw]

/-- The actual middle right endpoint diverges on the original infinite
ratio sequence, with the fixed multiplicative cut retained. -/
theorem additiveAMiddlePhysicalOuter_tendsto_atTop (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (ratio : Filter.Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1)
      Filter.atTop Filter.atTop)
    (A : ℝ) (hA : 8 ≤ A)
    (hmiddle : ∀ᶠ n in Filter.atTop, additiveMiddleInner A (C.layout (sequence n)).1 <
      additiveMiddleOuter A (C.layout (sequence n)).1 (C.layout (sequence n)).2.1
        (C.layout (sequence n)).2.2.1) :
    Filter.Tendsto (fun n => additiveAMiddlePhysicalOuter C A (sequence n)) Filter.atTop Filter.atTop := by
  have hQ := (additive_infinite_ratio_clock_margins
    (fun n => (C.layout (sequence n)).1) (fun n => (C.layout (sequence n)).2.1)
    C.threshold C.threshold_large (fun n => ((C.admitted _).mp (admitted n)).1) ratio).1
  apply Filter.tendsto_atTop_mono' Filter.atTop ?_
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2 / 3)
      (hQ.atTop_div_const (by linarith only [hA] : 0 < A)))
  filter_upwards [hmiddle] with n hn
  exact (additiveAMiddlePhysicalOuter_bounds C (admitted n) A hA hn).1

end Hilbert16.RawPackets
