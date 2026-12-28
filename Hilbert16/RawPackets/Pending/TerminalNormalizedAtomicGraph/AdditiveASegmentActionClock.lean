import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.LocalProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalSegmentField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleProfiles
import Hilbert16.TerminalModels.AdditiveActionCoordinate
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.BoundedActionPhysicalField
import Hilbert16.TerminalModels.BoundedActionPhysicalTies
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Exact action clocks on physical additive subintervals -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

def additiveASegmentActionLength (q δ lo hi : ℝ) : ℝ :=
  additiveAction lo (δ * q) hi - lo

def additiveASegmentActionPoint (S : AdditiveASpec) (q δ lo hi : ℝ) (s : ℝ) : ℝ :=
  actionPhysicalClock lo (δ * q) (additiveASegmentActionLength q δ lo hi) (additiveAActionReverse S) s

/-- Moving the physical inner endpoint preserves the small logarithmic
coefficient and gives a strictly positive actual segment action.
Source: 10-terminal.tex:319–347,890–945. -/
theorem additiveASegmentAction_data (q δ lo hi : ℝ) (hq : 0 < q)
    (hδ : |δ| < 1 / 4) (hqlo : q ≤ lo) (hlohi : lo < hi) :
    0 < lo ∧ |δ * q / lo| < 1 / 4 ∧ 0 < additiveASegmentActionLength q δ lo hi := by
  have hlo := hq.trans_le hqlo
  have hγ : |δ * q| < lo / 4 := by
    rw [abs_mul, abs_of_pos hq]
    nlinarith only [mul_lt_mul_of_pos_right hδ hq, hqlo]
  have hd : |δ * q / lo| < 1 / 4 := by
    rw [abs_div, abs_of_pos hlo]
    exact (div_lt_iff₀ hlo).mpr (by linarith only [hγ])
  have hb := additive_action_length_bounds lo (δ * q) hi hlo hlohi.le
    (by linarith only [hγ, hlo] : |δ * q| ≤ lo / 2)
  exact ⟨hlo, hd, by dsimp only [additiveASegmentActionLength]; linarith only [hb.1, hlohi]⟩

theorem additiveASegmentAction_final (q δ lo hi : ℝ) (hq : 0 < q)
    (hδ : |δ| < 1 / 4) (hqlo : q ≤ lo) (hlohi : lo < hi) :
    lo * boundedActionTime (δ * q / lo, additiveASegmentActionLength q δ lo hi / lo) 1 = hi := by
  have h := additiveASegmentAction_data q δ lo hi hq hδ hqlo hlohi
  have he := boundedActionTime_physical lo (δ * q) hi (additiveASegmentActionLength q δ lo hi)
    h.1 hlohi.le h.2.1 h.2.2.ne'
  change boundedActionTime _ (additiveASegmentActionLength q δ lo hi /
    additiveASegmentActionLength q δ lo hi) = hi / lo at he
  rw [div_self h.2.2.ne'] at he
  rw [he, mul_div_cancel₀ _ h.1.ne']

/-- The normalized action clock stays on the actual chosen physical
subinterval in either damped orientation. -/
theorem additiveASegmentActionPoint_mem (S : AdditiveASpec) (q δ lo hi : ℝ)
    (hq : 0 < q) (hδ : |δ| < 1 / 4) (hqlo : q ≤ lo) (hlohi : lo < hi)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    additiveASegmentActionPoint S q δ lo hi s ∈ Icc lo hi := by
  have h := additiveASegmentAction_data q δ lo hi hq hδ hqlo hlohi
  have ht := actionClock_mem (additiveAActionReverse S) hs
  refine ⟨(actionPhysicalClock_bounds lo (δ * q) _ _ s h.1 h.2.2.le h.2.1 hs).1, ?_⟩
  calc
    additiveASegmentActionPoint S q δ lo hi s ≤ lo * boundedActionTime
        (δ * q / lo, additiveASegmentActionLength q δ lo hi / lo) 1 :=
      mul_le_mul_of_nonneg_left
        (AdditiveBActionNormalization.time_monotone _ _ h.2.1 (div_nonneg h.2.2.le h.1.le)
          ht (right_mem_Icc.mpr zero_le_one) ht.2) h.1.le
    _ = hi := additiveASegmentAction_final q δ lo hi hq hδ hqlo hlohi

theorem additiveASegmentActionPoint_endpoints (S : AdditiveASpec) (q δ lo hi : ℝ)
    (hq : 0 < q) (hδ : |δ| < 1 / 4) (hqlo : q ≤ lo) (hlohi : lo < hi) :
    additiveASegmentActionPoint S q δ lo hi 0 = (if S.sign = -1 then lo else hi) ∧
      additiveASegmentActionPoint S q δ lo hi 1 = (if S.sign = -1 then hi else lo) := by
  have h := additiveASegmentAction_data q δ lo hi hq hδ hqlo hlohi
  have hzero : lo * boundedActionTime (δ * q / lo,
      additiveASegmentActionLength q δ lo hi / lo) 0 = lo := by
    simp only [boundedActionTime, boundedActionArgument, mul_zero, add_zero,
      boundedActionCoordinate_one _ h.2.1, mul_one]
  have hone := additiveASegmentAction_final q δ lo hi hq hδ hqlo hlohi
  rcases S.sign_choice with hs | hs <;>
    simp [additiveASegmentActionPoint, actionPhysicalClock, additiveAActionReverse,
      actionClock, hs, hzero, hone, show (1 : ℝ) ≠ -1 by norm_num]

/-- The segment action is an exact difference of old actions. Reanchoring
subtracts the old logarithmic constant and keeps the same damping product.
Source: 10-terminal.tex:319–347,890–945. -/
theorem additiveASegmentActionLength_difference (q δ lo hi : ℝ)
    (hq : 0 < q) (hlo : 0 < lo) (hhi : 0 < hi) :
    additiveASegmentActionLength q δ lo hi = action q δ hi - action q δ lo := by
  have hlog : Real.log (hi / lo) = Real.log (hi / q) - Real.log (lo / q) := by
    rw [Real.log_div hhi.ne' hlo.ne', Real.log_div hhi.ne' hq.ne', Real.log_div hlo.ne' hq.ne']
    ring
  simp only [additiveASegmentActionLength, additiveAction, action, hlog]
  ring

end Hilbert16.RawPackets
