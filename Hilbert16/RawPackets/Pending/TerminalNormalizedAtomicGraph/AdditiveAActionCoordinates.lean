import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.LocalProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFiniteEndpoint
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.BoundedActionPhysicalField
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Actual damped additive action coordinates in both orientations -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

def additiveAActionReverse (S : AdditiveASpec) : Bool := decide (S.sign ≠ -1)

theorem additiveAActionOrientation (S : AdditiveASpec) :
    actionOrientation (additiveAActionReverse S) = -S.sign := by
  rcases S.sign_choice with h | h <;> simp [additiveAActionReverse, actionOrientation, h]

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAActionLength (x : Space a) : ℝ := (C.layout x).2.1 - (C.layout x).1

def additiveAActionPoint (x : Space a) (s : ℝ) : ℝ :=
  actionPhysicalClock (C.layout x).1 ((C.layout x).2.2.1 * (C.layout x).1)
    (additiveAActionLength C x) (additiveAActionReverse S) s

def additiveAActionTime (x : Space a) (s : ℝ) : ℝ :=
  if S.sign = -1 then (additiveAActionPoint C x s - (C.layout x).1) /
    (C.outerEndpoint x - (C.layout x).1)
  else (C.outerEndpoint x - additiveAActionPoint C x s) /
    (C.outerEndpoint x - (C.layout x).1)

def additiveAActionState (x : Space a) (s : ℝ) : ℝ :=
  K.solution x (additiveAActionTime C x s)

theorem additiveAAction_admitted {x : Space a} (hx : x ∈ K.domain) :
    0 < (C.layout x).1 ∧ |(C.layout x).2.2.1| < 1 / 4 ∧
      0 < additiveAActionLength C x := by
  have h := (C.admitted x).mp hx
  have hq0 : C.threshold < (C.layout x).1 := h.1
  have hQ0 : 4 * (C.layout x).1 < (C.layout x).2.1 := h.2.1
  have hq : 0 < (C.layout x).1 := by linarith [C.threshold_large]
  exact ⟨hq, h.2.2.1.trans
    ((C.amplitude_small.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)),
    by dsimp [additiveAActionLength]; linarith only [hQ0, hq]⟩

theorem additiveAActionPoint_final {x : Space a} (hx : x ∈ K.domain) :
    (C.layout x).1 * boundedActionTime
      ((C.layout x).2.2.1, additiveAActionLength C x / (C.layout x).1) 1 = C.outerEndpoint x := by
  have h := additiveAAction_admitted C hx
  have heq : 1 + additiveAActionLength C x / (C.layout x).1 =
      (C.layout x).2.1 / (C.layout x).1 := by
    dsimp only [additiveAActionLength]
    field_simp [h.1.ne']
    <;> ring
  simpa only [boundedActionTime, boundedActionArgument, mul_one, heq,
    additiveAFiniteEndpoint] using additiveAFiniteEndpoint_original C x hx

/-- The action inverse stays on the original physical interval in either
orientation. Source: 10-terminal.tex:333–347. -/
theorem additiveAActionPoint_mem {x : Space a} (hx : x ∈ K.domain) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    additiveAActionPoint C x s ∈ Icc (C.layout x).1 (C.outerEndpoint x) := by
  have h := additiveAAction_admitted C hx
  have htime := actionClock_mem (additiveAActionReverse S) hs
  have hδ : (C.layout x).2.2.1 * (C.layout x).1 / (C.layout x).1 =
      (C.layout x).2.2.1 := mul_div_cancel_right₀ _ h.1.ne'
  have hlo := (actionPhysicalClock_bounds (C.layout x).1
    ((C.layout x).2.2.1 * (C.layout x).1) (additiveAActionLength C x)
    (additiveAActionReverse S) s h.1 h.2.2.le (by rw [hδ]; exact h.2.1) hs).1
  refine ⟨hlo, ?_⟩
  rw [← additiveAActionPoint_final C hx]
  dsimp only [additiveAActionPoint, actionPhysicalClock]
  rw [hδ]
  exact mul_le_mul_of_nonneg_left
    (AdditiveBActionNormalization.time_monotone _ _ h.2.1 (div_nonneg h.2.2.le h.1.le)
      htime (right_mem_Icc.mpr zero_le_one) htime.2) h.1.le

theorem additiveAActionTime_mem {x : Space a} (hx : x ∈ K.domain) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : additiveAActionTime C x s ∈ Icc (0 : ℝ) 1 := by
  have hw := additiveAActionPoint_mem C hx hs
  have hd := sub_pos.mpr (C.endpoint x hx).1
  unfold additiveAActionTime
  split_ifs
  · exact ⟨div_nonneg (sub_nonneg.mpr hw.1) hd.le,
      (div_le_one hd).mpr (sub_le_sub_right hw.2 _)⟩
  · exact ⟨div_nonneg (sub_nonneg.mpr hw.2) hd.le,
      (div_le_one hd).mpr (sub_le_sub_left hw.1 _)⟩

theorem additiveAActionTime_physical {x : Space a} (hx : x ∈ K.domain) (s : ℝ) :
    (if S.sign = -1 then (C.layout x).1 + additiveAActionTime C x s *
      (C.outerEndpoint x - (C.layout x).1)
    else C.outerEndpoint x - additiveAActionTime C x s *
      (C.outerEndpoint x - (C.layout x).1)) = additiveAActionPoint C x s := by
  have he : (C.layout x).1 < C.outerEndpoint x := (C.endpoint x hx).1
  have hd : C.outerEndpoint x - (C.layout x).1 ≠ 0 := (sub_pos.mpr he).ne'
  unfold additiveAActionTime
  split_ifs <;> rw [div_mul_cancel₀ _ hd] <;> ring

/-- The old time change is increasing in both damped orientations, with
the physical endpoint divisor retained. Source: 10-terminal.tex:333–347. -/
theorem additiveAActionTime_derivative {x : Space a} (hx : x ∈ K.domain) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (additiveAActionTime C x)
      (additiveAActionLength C x * additiveAActionPoint C x s /
        (additiveAActionPoint C x s + (C.layout x).2.2.1 * (C.layout x).1) /
        (C.outerEndpoint x - (C.layout x).1)) s := by
  have h := additiveAAction_admitted C hx
  have hp := hasDerivAt_actionPhysicalClock (C.layout x).1
    ((C.layout x).2.2.1 * (C.layout x).1) (additiveAActionLength C x)
    (additiveAActionReverse S) s h.1 h.2.2.le
    (by simpa only [mul_div_cancel_right₀ _ h.1.ne'] using h.2.1) hs
  change HasDerivAt (additiveAActionPoint C x) _ s at hp
  rw [additiveAActionOrientation] at hp
  change HasDerivAt (fun t => if S.sign = -1 then
    (additiveAActionPoint C x t - (C.layout x).1) / (C.outerEndpoint x - (C.layout x).1)
    else (C.outerEndpoint x - additiveAActionPoint C x t) / (C.outerEndpoint x - (C.layout x).1)) _ s
  rcases S.sign_choice with hsign | hsign
  · simpa only [hsign, ite_true, neg_neg, one_mul, additiveAActionPoint]
      using (hp.sub_const (C.layout x).1).div_const (C.outerEndpoint x - (C.layout x).1)
  · have ht := (hp.const_sub (C.outerEndpoint x)).div_const
      (C.outerEndpoint x - (C.layout x).1)
    simpa only [hsign, show (1 : ℝ) ≠ -1 by norm_num, ite_false,
      neg_mul, one_mul, neg_div, neg_neg, additiveAActionPoint] using ht

end Hilbert16.RawPackets
