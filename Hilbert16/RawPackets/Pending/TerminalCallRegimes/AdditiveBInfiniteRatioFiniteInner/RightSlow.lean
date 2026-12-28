import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControlBounds
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ActionIncrement
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightScalars
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBProfileFractions
/-! # A cut-independent signed slow limit on the right fraction

The positive coordinates retain the original endpoint profile limit.
Negative coordinates decay at the growing physical inner endpoint.
Source: 10-terminal.tex:540–555,973–1029; 11-counting.tex:734–767.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

def positiveSlow (A : SlowProfileList) (χ : Space A.count) : Space A.count :=
  fun i => if A.exponent i < 0 then 0 else χ i

theorem positiveSlow_norm (A : SlowProfileList) (χ : Space A.count) :
    ‖positiveSlow A χ‖ ≤ ‖χ‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg χ)).mpr
  intro i
  dsimp only [positiveSlow]
  split_ifs
  · simp only [norm_zero]; exact norm_nonneg χ
  · exact norm_le_pi_norm χ i

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def rightSlow (x : Space a) (k : ℕ) (T : ℝ) : Space S.slow.count :=
  stripSlow C x (rightStart C x k) (rightActionLength C x k T)

/-- The actual right slow tuple factors through the original independent
initial amplitudes and the original signed endpoint controls. -/
theorem rightSlow_factor {x : Space a} (hx : x ∈ K.domain) (k : ℕ) {T : ℝ}
    (hfit : T ≤ additiveBActionLength C x) :
    rightSlow C x k T = fun i => if S.slow.exponent i < 0 then
      (C.layout x).2.2.2.1 i *
        (additiveBActionPoint C x (rightStart C x k) / (C.layout x).1) ^ (S.slow.exponent i : ℝ)
    else endpointSlow C x i *
      (additiveBActionPoint C x (additiveBActionLength C x - T) /
        additiveBActionPoint C x (additiveBActionLength C x)) ^ (S.slow.exponent i : ℝ) := by
  have hq := (additiveB_admitted_action_ratio C hx).1
  have hQ : 0 < (C.layout x).2.1 := by
    have h := ((C.admitted _).mp hx).2.1
    change 4 * (C.layout x).1 < (C.layout x).2.1 at h
    linarith only [hq, h]
  have hp := action_point_positive C hx (action_length_positive C hx).le
  have hw := action_point_positive C hx (sub_nonneg.mpr hfit)
  have hr := additiveB_slow_profile_reanchor S.slow (C.layout x).1 (C.layout x).2.1
    (C.layout x).1 (additiveBActionPoint C x (additiveBActionLength C x))
    (additiveBActionPoint C x (additiveBActionLength C x - T)) (C.layout x).2.2.2.1 hq hQ hq hp hw
  have hsum : rightStart C x k + rightActionLength C x k T = additiveBActionLength C x - T := by
    unfold rightActionLength
    ring
  ext i
  by_cases hi : S.slow.exponent i < 0
  · simp only [rightSlow, stripSlow, hsum, hi, ite_true, slowProfiles, Real.rpow_eq_pow]
  · have hh := congrFun hr i
    simp only [slowProfiles, hi, ite_false, Real.rpow_eq_pow] at hh
    simp only [rightSlow, stripSlow, hsum, hi, ite_false, endpointSlow, slowProfiles, Real.rpow_eq_pow]
    exact hh

/-- One selected original endpoint limit determines the right slow limit
for every fixed terminal cut, without requiring a large old inner clock. -/
theorem rightSlow_tendsto (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hL : Tendsto (fun n => additiveBActionLength C (x n)) atTop atTop)
    (hr : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop)
    {χ₀ χ₁ : Space S.slow.count}
    (hχ₀ : Tendsto (fun n => (C.layout (x n)).2.2.2.1) atTop (𝓝 χ₀))
    (hχ₁ : Tendsto (fun n => endpointSlow C (x n)) atTop (𝓝 χ₁))
    (k : ℕ) (hk : 0 < k) (T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun n => rightSlow C (x n) k T) atTop (𝓝 (positiveSlow S.slow χ₁)) := by
  have hratio := right_physical_ratio_large C x hx hr k hk
  have htrim := infinite_ratio_trimmed_point_tendsto C x hx hL T hT
  apply tendsto_pi_nhds.mpr
  intro i
  by_cases hi : S.slow.exponent i < 0
  · have hh : 0 < -(S.slow.exponent i : ℝ) := by exact_mod_cast neg_pos.mpr hi
    have hpow : Tendsto (fun n => (additiveBActionPoint C (x n) (rightStart C (x n) k) /
        (C.layout (x n)).1) ^ (S.slow.exponent i : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [neg_neg, Function.comp_apply] using! (tendsto_rpow_neg_atTop hh).comp hratio
    have hlim := (tendsto_pi_nhds.mp hχ₀ i).mul hpow
    simp only [mul_zero] at hlim
    simp only [positiveSlow, hi, ite_true, ite_false]
    apply hlim.congr'
    filter_upwards [hL.eventually_ge_atTop T] with n hn
    simpa only [positiveSlow, hi, ite_true] using (congrFun (rightSlow_factor C (hx n) k hn) i).symm
  · have hpow := htrim.rpow_const (p := (S.slow.exponent i : ℝ)) (Or.inl one_ne_zero)
    have hlim := (tendsto_pi_nhds.mp hχ₁ i).mul hpow
    simp only [Real.one_rpow, mul_one] at hlim
    simp only [positiveSlow, hi, ite_true, ite_false]
    apply hlim.congr'
    filter_upwards [hL.eventually_ge_atTop T] with n hn
    simpa only [positiveSlow, hi, ite_false] using (congrFun (rightSlow_factor C (hx n) k hn) i).symm

end Hilbert16.RawPackets.AdditiveBActionNormalization
