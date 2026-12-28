import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SlowLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Endpoints
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.InverseRatio
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SideSources
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # Signed slow limits on the two outer additive passages

Each exponent keeps its original endpoint. The opposite-end contribution
vanishes by its signed power and the original bounded amplitude; the old
amplitude vector need not converge.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

/-- The slow vector of an original action segment, with each signed
power anchored at its own endpoint. -/
def actionSegmentSlow (x : Space a) (s r : ℝ) : Space S.slow.count :=
  fun i => if S.slow.exponent i < 0 then
    slowProfiles S.slow (C.layout x).1 (C.layout x).2.1 (additiveBActionPoint C x s)
      (C.layout x).2.2.2.1 i
  else slowProfiles S.slow (C.layout x).1 (C.layout x).2.1 (additiveBActionPoint C x r)
    (C.layout x).2.2.2.1 i

private theorem bounded_slow_mul_zero (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (i : Fin S.slow.count) (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => (C.layout (x n)).2.2.2.1 i * f n) atTop (𝓝 (0 : ℝ)) := by
  apply bdd_le_mul_tendsto_zero' C.amplitude _ hf
  exact Eventually.of_forall fun n =>
    (norm_le_pi_norm ((C.layout (x n)).2.2.2.1) i).trans
      ((C.admitted _).mp (hx n)).2.2.2.1.le

/-- The initial side retains exactly the negative-exponent part of the
selected original slow limit, for every fixed first strip. -/
theorem multiplicative_left_slow_tendsto (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1)
      atTop atTop) (c : ℝ) (hc : 1 < c) (T : ℝ) (χ : Space S.slow.count)
    (hχ : Tendsto (fun n => middleSlow C (x n) T) atTop (𝓝 χ)) :
    Tendsto (fun n => actionSegmentSlow C (x n) T
      (multiplicativeLeftCut (C.layout (x n)).1 (C.layout (x n)).2.2.1 c))
      atTop (𝓝 (negativeSlowPart S.slow χ)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  by_cases hi : S.slow.exponent i < 0
  · simp only [negativeSlowPart, if_pos hi]
    apply ((tendsto_pi_nhds.mp hχ) i).congr'
    exact Eventually.of_forall fun n => by
      rcases hl : C.layout (x n) with ⟨q, Q, δ, χₙ, e, d, z, η⟩
      simp only [middleSlow, actionSegmentSlow, hl, hi, if_true]
  · simp only [negativeSlowPart, if_neg hi]
    have hr : 0 < (S.slow.exponent i : ℝ) := by
      have hn : 0 ≤ (S.slow.exponent i : ℝ) := by exact_mod_cast le_of_not_gt hi
      have hz : (S.slow.exponent i : ℝ) ≠ 0 := by exact_mod_cast S.slow.nonzero i
      exact lt_of_le_of_ne hn hz.symm
    have hbase : Tendsto (fun n => c * ((C.layout (x n)).1 / (C.layout (x n)).2.1))
        atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_def, inv_div, mul_zero] using
        (tendsto_inv_atTop_zero.comp hratio).const_mul c
    have hpower : Tendsto (fun n => (c * ((C.layout (x n)).1 /
        (C.layout (x n)).2.1)) ^ (S.slow.exponent i : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [Real.zero_rpow hr.ne'] using hbase.rpow_const (Or.inr hr.le)
    apply (bounded_slow_mul_zero C x hx i _ hpower).congr'
    exact Eventually.of_forall fun n => by
      simp only [actionSegmentSlow, if_neg hi, slowProfiles,
        multiplicative_left_point C (hx n) c hc, mul_div_assoc, hi, if_false,
        Real.rpow_eq_pow]

/-- The right multiplicative physical endpoint is infinitely far from
the original inner clock on the same selected sequence. -/
theorem multiplicative_right_point_div_inner_large
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1)
      atTop atTop) (c : ℝ) (hc : 1 < c) :
    Tendsto (fun n => additiveBActionPoint C (x n)
      (multiplicativeRightCut (C.layout (x n)).1 (C.layout (x n)).2.1
        (C.layout (x n)).2.2.1 c) / (C.layout (x n)).1) atTop atTop := by
  have hcpos : 0 < c := zero_lt_one.trans hc
  have hp := multiplicative_right_point_ratio_tendsto C x hx hratio c hc
  have hh := (hratio.atTop_div_const hcpos).atTop_mul_pos zero_lt_one hp
  apply hh.congr'
  exact Eventually.of_forall fun n => by
    have hm := additiveB_admitted_action_ratio C (hx n)
    have hQ : 0 < (C.layout (x n)).2.1 := by
      have hh := (lt_div_iff₀ hm.1).mp hm.2.2
      linarith only [hh, hm.1]
    dsimp only
    field_simp [hm.1.ne', hQ.ne', hcpos.ne']

/-- The final side retains exactly the positive-exponent part of the
selected original slow limit, for every fixed final strip. -/
theorem multiplicative_right_slow_tendsto (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1)
      atTop atTop) (c : ℝ) (hc : 1 < c) (T : ℝ) (χ : Space S.slow.count)
    (hχ : Tendsto (fun n => middleSlow C (x n) T) atTop (𝓝 χ)) :
    Tendsto (fun n => actionSegmentSlow C (x n)
      (multiplicativeRightCut (C.layout (x n)).1 (C.layout (x n)).2.1
        (C.layout (x n)).2.2.1 c) (additiveBActionLength C (x n) - T))
      atTop (𝓝 (positiveSlowPart S.slow χ)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  by_cases hi : S.slow.exponent i < 0
  · simp only [positiveSlowPart, if_pos hi]
    have hr : 0 < -(S.slow.exponent i : ℝ) := neg_pos.mpr (by exact_mod_cast hi)
    have hlarge := multiplicative_right_point_div_inner_large C x hx hratio c hc
    have hp : Tendsto (fun n => (additiveBActionPoint C (x n)
        (multiplicativeRightCut (C.layout (x n)).1 (C.layout (x n)).2.1
          (C.layout (x n)).2.2.1 c) / (C.layout (x n)).1) ^ (S.slow.exponent i : ℝ))
        atTop (𝓝 (0 : ℝ)) := by
      simpa only [neg_neg, Function.comp_def] using (tendsto_rpow_neg_atTop hr).comp hlarge
    apply (bounded_slow_mul_zero C x hx i _ hp).congr'
    exact Eventually.of_forall fun n => by
      simp only [actionSegmentSlow, if_pos hi, slowProfiles, hi, if_true, Real.rpow_eq_pow]
  · simp only [positiveSlowPart, if_neg hi]
    apply ((tendsto_pi_nhds.mp hχ) i).congr'
    exact Eventually.of_forall fun n => by
      rcases hl : C.layout (x n) with ⟨q, Q, δ, χₙ, e, d, z, η⟩
      simp only [middleSlow, actionSegmentSlow, hl, hi, if_false]

end Hilbert16.RawPackets.AdditiveBActionNormalization
