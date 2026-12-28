import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.FractionGeometry
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionTime
/-! # The actual right amplitude of a fixed central fraction

Its signed power is bounded because the new action endpoint is comparable
to the original outer clock. The omitted action tail tends to infinity.
Source: 06-additive.tex:146–168; 10-terminal.tex:1002–1005;
11-counting.tex:734–750.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

private theorem bounded_signed_power (v B r : ℝ) (hv : 0 < v)
    (hupper : v ≤ B) (hlower : v⁻¹ ≤ B) : v ^ r ≤ B ^ |r| := by
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr]
    exact Real.rpow_le_rpow hv.le hupper hr
  · have hr : r ≤ 0 := (lt_of_not_ge hr).le
    rw [abs_of_nonpos hr]
    calc
      v ^ r = v⁻¹ ^ (-r) := by simpa using Real.rpow_neg_eq_inv_rpow v (-r)
      _ ≤ B ^ (-r) := Real.rpow_le_rpow (inv_nonneg.mpr hv.le) hlower (neg_nonneg.mpr hr)

/-- The full independent right amplitude of the reanchored central call
tends to zero for every fixed fraction and fixed positive endpoint cut. -/
theorem central_right_tendsto_zero {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hL : Tendsto (fun n => additiveBActionLength C (x n)) atTop atTop)
    (M : ℝ) (hqM : ∀ᶠ n in atTop, (C.layout (x n)).1 ≤ M)
    (k : ℕ) (hk : 2 ≤ k) (T : ℝ) (hT : 0 < T) :
    Tendsto (fun n => (reanchoredLayout C (x n) T
      (additiveBActionLength C (x n) / (k : ℝ) - T)).2.2.2.2.2.1)
      atTop (𝓝 0) := by
  have hlarge := hL.eventually_ge_atTop (10 * (k : ℝ) * (M + T + 1))
  have hk₂ : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkp : 0 < (k : ℝ) := by linarith only [hk₂]
  have hexp : Tendsto (fun n => Real.exp (-additiveBActionLength C (x n) / 2))
      atTop (𝓝 0) := by
    convert Real.tendsto_exp_neg_atTop_nhds_zero.comp (hL.atTop_div_const (by norm_num : (0 : ℝ) < 2)) using 1
    funext n
    apply congrArg Real.exp
    dsimp only [Function.comp_apply]
    ring
  apply tendsto_pi_nhds.mpr
  intro i
  have hdecay : Tendsto (fun n => C.amplitude * (3 * (k : ℝ)) ^ |(S.rightPower i : ℝ)| *
      Real.exp (-additiveBActionLength C (x n) / 2)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hexp
  apply squeeze_zero_norm' (a := fun n => C.amplitude * (3 * (k : ℝ)) ^ |(S.rightPower i : ℝ)| *
    Real.exp (-additiveBActionLength C (x n) / 2)) ?_ hdecay
  filter_upwards [hqM, hlarge] with n hnM hnL
  let L := additiveBActionLength C (x n)
  let v := additiveBActionPoint C (x n) T
  let R := v + (L / (k : ℝ) - T)
  have hgeom := central_fraction_geometry C (hx n) M T k hnM hT hk hnL
  change T ≤ L / (k : ℝ) ∧ L / (k : ℝ) ≤ L - T ∧ 4 * v < R ∧
    0 < R / (C.layout (x n)).2.1 ∧ R / (C.layout (x n)).2.1 ≤ 2 / (k : ℝ) ∧
    (R / (C.layout (x n)).2.1)⁻¹ ≤ 3 * (k : ℝ) ∧ L / 2 ≤ L - L / (k : ℝ) at hgeom
  have hpow := bounded_signed_power (R / (C.layout (x n)).2.1) (3 * (k : ℝ))
    (S.rightPower i : ℝ) hgeom.2.2.2.1
    (hgeom.2.2.2.2.1.trans (by
      apply (div_le_iff₀ hkp).mpr
      nlinarith only [hk₂])) hgeom.2.2.2.2.2.1
  have ha := (additiveB_action_point_spec _ _ T (additiveB_admitted_action_ratio C (hx n)).1
    (additiveB_admitted_action_ratio C (hx n)).2.1 hT.le).2
  change action _ _ v = (C.layout (x n)).1 + T at ha
  have htail : (C.layout (x n)).2.1 - action (C.layout (x n)).1
      (C.layout (x n)).2.2.1 v - (R - v) = L - L / (k : ℝ) := by
    rw [ha]
    dsimp only [R, L, additiveBActionLength]
    ring
  have hw : (1 : ℝ) ≤ S.right.weight i := by exact_mod_cast S.right.positive i
  have hLp : 0 < L := action_length_positive C (hx n)
  have he : Real.exp (-(S.right.weight i : ℝ) * (L - L / (k : ℝ))) ≤ Real.exp (-L / 2) :=
    Real.exp_le_exp.mpr (by nlinarith only [hgeom.2.2.2.2.2.2, hw, hLp])
  have hd : |(C.layout (x n)).2.2.2.2.2.1 i| ≤ C.amplitude :=
    (norm_le_pi_norm _ i).trans (((C.admitted _).mp (hx n)).2.2.2.2.2.1.le)
  change |(C.layout (x n)).2.2.2.2.2.1 i * Real.rpow (R / (C.layout (x n)).2.1)
    (S.rightPower i : ℝ) * Real.exp (-(S.right.weight i : ℝ) *
      ((C.layout (x n)).2.1 - action (C.layout (x n)).1 (C.layout (x n)).2.2.1 v - (R - v)))| ≤ _
  simp only [Real.rpow_eq_pow]
  rw [htail, abs_mul, abs_mul, Real.abs_exp,
    abs_of_pos (Real.rpow_pos_of_pos hgeom.2.2.2.1 _)]
  exact mul_le_mul (mul_le_mul hd hpow (Real.rpow_nonneg hgeom.2.2.2.1.le _)
    C.amplitude_positive.le) he (Real.exp_pos _).le
    (mul_nonneg C.amplitude_positive.le (Real.rpow_nonneg (by positivity) _))

end Hilbert16.RawPackets.AdditiveBActionNormalization
