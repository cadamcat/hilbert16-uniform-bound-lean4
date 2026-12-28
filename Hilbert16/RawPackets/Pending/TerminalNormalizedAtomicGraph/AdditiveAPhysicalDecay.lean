import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalState
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ScalarDampedDecay
/-! # Quantitative decay on actual additive physical subintervals -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

def additiveASegmentPoint (S : AdditiveASpec) (lo hi t : ℝ) : ℝ :=
  if S.sign = -1 then lo + t * (hi - lo) else hi - t * (hi - lo)

theorem additiveASegmentPoint_mem (S : AdditiveASpec) (lo hi : ℝ) (hlo : lo ≤ hi)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : additiveASegmentPoint S lo hi t ∈ Icc lo hi := by
  have hd := sub_nonneg.mpr hlo
  have hlow := mul_nonneg ht.1 hd
  have hhigh := mul_le_of_le_one_left hd ht.2
  unfold additiveASegmentPoint
  split_ifs <;> constructor <;> linarith only [hlow, hhigh]

theorem additiveASegmentPoint_derivative (S : AdditiveASpec) (lo hi t : ℝ) :
    HasDerivAt (additiveASegmentPoint S lo hi) (-S.sign * (hi - lo)) t := by
  unfold additiveASegmentPoint
  rcases S.sign_choice with h | h
  · simpa only [h, ite_true, neg_neg, one_mul, zero_add, id_eq] using
      ((hasDerivAt_id t).mul_const (hi - lo)).const_add lo
  · simpa only [h, show (1 : ℝ) ≠ -1 by norm_num, ite_false, neg_mul, one_mul, id_eq] using
      ((hasDerivAt_id t).mul_const (hi - lo)).const_sub hi

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveAPhysical_damping_lower {x : Space a} (hx : x ∈ K.domain) {w : ℝ}
    (hw : (C.layout x).1 ≤ w) :
    (3 / 4 : ℝ) ≤ 1 + (C.layout x).2.2.1 * (C.layout x).1 / w := by
  have h := additiveAAction_admitted C hx
  have hwpos := h.1.trans_le hw
  have hδ := (abs_lt.mp h.2.1).1
  have hγ := mul_le_mul_of_nonneg_right hδ.le h.1.le
  have hγw : -(1 / 4 : ℝ) * w ≤ (C.layout x).2.2.1 * (C.layout x).1 := by
    linarith only [hγ, hw]
  have hdiv := (le_div_iff₀ hwpos).mpr hγw
  linarith only [hdiv]

/-- The state at the damped end of any actual old physical subinterval
has an exponential initial bound and forcing of order 1/lo. The interval
lies in the ORIGINAL working tube. Source: 10-terminal.tex:316–330,973–1029. -/
theorem additiveAPhysical_segment_decay
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    {x : Space a} (hx : x ∈ K.domain) (lo hi : ℝ)
    (hqlo : (C.layout x).1 ≤ lo) (hlohi : lo < hi) (hhip : hi ≤ C.outerEndpoint x) :
    |additiveAPhysicalState C x (additiveASegmentPoint S lo hi 1)| ≤
      S.stateRadius * Real.exp (-(3 / 4 : ℝ) * (hi - lo)) + 4 * S.field.bound / (3 * lo) := by
  have hq := (additiveAAction_admitted C hx).1
  have hlo := hq.trans_le hqlo
  have hd : 0 < hi - lo := sub_pos.mpr hlohi
  let w := additiveASegmentPoint S lo hi
  let z := fun t : ℝ => additiveAPhysicalState C x (w t)
  let damping := fun t : ℝ => (hi - lo) *
    (1 + (C.layout x).2.2.1 * (C.layout x).1 / w t)
  let forcing := fun t : ℝ => (-S.sign) * (hi - lo) * additiveAPhysicalForcing C x (w t) / w t
  have hw (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : w t ∈ Icc (C.layout x).1 (C.outerEndpoint x) := by
    have hp := additiveASegmentPoint_mem S lo hi hlohi.le ht
    exact ⟨hqlo.trans hp.1, hp.2.trans hhip⟩
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt z (-damping t * z t + forcing t) t := by
    have h := (additiveAPhysicalState_derivative C hx (hw t ht)).comp t
      (additiveASegmentPoint_derivative S lo hi t)
    apply h.congr_deriv
    dsimp only [z, damping, forcing]
    rcases S.sign_choice with hs | hs <;> rw [hs] <;> ring
  have hdam (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (3 / 4 : ℝ) * (hi - lo) ≤ damping t := by
    have h := mul_le_mul_of_nonneg_left (additiveAPhysical_damping_lower C hx (hw t ht).1) hd.le
    dsimp only [damping]
    linarith only [h]
  have hforce (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |forcing t| ≤ (hi - lo) * S.field.bound / lo := by
    have hp := additiveASegmentPoint_mem S lo hi hlohi.le ht
    have hwt : 0 < w t := hlo.trans_le hp.1
    have hsign : |S.sign| = 1 := by rcases S.sign_choice with h | h <;> simp [h]
    dsimp only [forcing]
    rw [abs_div, abs_mul, abs_mul, abs_neg, hsign, one_mul, abs_of_pos hd, abs_of_pos hwt]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (additiveAPhysicalForcing_bound C working hx (hw t ht)) hd.le) hwt.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hd.le S.field.bound_positive.le) hlo hp.1)
  have hstart : |z 0| ≤ S.stateRadius :=
    (C.trajectory_room x hx _ (additiveAPhysicalTime_mem C hx (hw 0 (by norm_num)))).le
  have h := scalar_damped_decay_bound z damping forcing 0 1 ((3 / 4 : ℝ) * (hi - lo))
    ((hi - lo) * S.field.bound / lo) S.stateRadius
    (mul_pos (by norm_num) hd)
    (div_nonneg (mul_nonneg hd.le S.field.bound_positive.le) hlo.le)
    S.stateRadius_positive.le hder hdam hforce hstart
    1 (by norm_num)
  have heq : ((hi - lo) * S.field.bound / lo) / ((3 / 4 : ℝ) * (hi - lo)) =
      4 * S.field.bound / (3 * lo) := by field_simp
  simpa only [z, w, sub_zero, mul_one, heq, neg_mul] using h

end Hilbert16.RawPackets
