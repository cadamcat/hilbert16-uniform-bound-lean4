import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.PowerEnvelope
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ProfileGeometry
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Uniform fast-profile tails on the original additive interval

The envelope uses the distance from each endpoint. Its constants depend on
the fixed charges, powers and admitted amplitudes, and not on the old clock
ratio or a later finite derivative request.
Source: 06-additive.tex:146–168; 10-terminal.tex:1002–1005.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels

private theorem charged_power_envelope (e v r t weight amp B : ℝ)
    (hv : 0 < v) (ht : 0 ≤ t) (hw : 1 ≤ weight) (hamp : 0 ≤ amp)
    (he : |e| ≤ amp) (hb : v ^ r * Real.exp (-t) ≤ B * Real.exp (-t / 2)) :
    |e * v ^ r * Real.exp (-weight * t)| ≤ amp * B * Real.exp (-t / 2) := by
  have hexp : Real.exp (-weight * t) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (by nlinarith only [hw, ht])
  calc
    |e * v ^ r * Real.exp (-weight * t)| = |e| * (v ^ r * Real.exp (-weight * t)) := by
      rw [abs_mul, abs_mul, Real.abs_exp, abs_of_pos (Real.rpow_pos_of_pos hv r)]
      ring
    _ ≤ amp * (v ^ r * Real.exp (-t)) :=
      mul_le_mul he (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hv.le _))
        (mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_pos _).le) hamp
    _ ≤ amp * (B * Real.exp (-t / 2)) := mul_le_mul_of_nonneg_left hb hamp
    _ = amp * B * Real.exp (-t / 2) := by ring

/-- Both original fast tuples have exponential tails uniformly over the
whole admitted domain, including arbitrary large clock ratios. The signed
power corrections and logarithmic coefficients remain unchanged. -/
theorem additiveB_unbounded_profile_bounds
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ K.domain,
      ∀ u ∈ Icc (0 : ℝ) (additiveBActionLength C x),
        let (q, Q, δ, _, e, d, _, _) := C.layout x
        let v := additiveBActionPoint C x u
        ‖additiveLeftProfiles S.left S.leftPower q δ v e‖ ≤ A * Real.exp (-u / 2) ∧
        ‖additiveRightProfiles S.right S.rightPower q Q δ v d‖ ≤
          A * Real.exp (-(additiveBActionLength C x - u) / 2) := by
  choose B hB hleft using fun j : Fin S.left.count => endpoint_power_envelope (S.leftPower j : ℝ)
  choose D hD hright using fun j : Fin S.right.count => endpoint_power_envelope (S.rightPower j : ℝ)
  let M := (∑ j, B j) + (∑ j, D j) + 1
  have hBs : 0 ≤ ∑ j, B j := Finset.sum_nonneg fun j _ => (hB j).le
  have hDs : 0 ≤ ∑ j, D j := Finset.sum_nonneg fun j _ => (hD j).le
  have hM : 0 < M := by dsimp [M]; linarith only [hBs, hDs]
  have hBM (j : Fin S.left.count) : B j ≤ M := by
    have hh : B j ≤ ∑ i, B i :=
      Finset.single_le_sum (fun i _ => (hB i).le) (Finset.mem_univ j)
    dsimp [M]
    linarith only [hh, hDs]
  have hDM (j : Fin S.right.count) : D j ≤ M := by
    have hh : D j ≤ ∑ i, D i :=
      Finset.single_le_sum (fun i _ => (hD i).le) (Finset.mem_univ j)
    dsimp [M]
    linarith only [hh, hBs]
  refine ⟨C.amplitude * M, mul_pos C.amplitude_positive hM, ?_⟩
  intro x hx u hu
  have hr := original_profile_ratio_bounds C hx hu
  have hm := additiveB_admitted_action_ratio C hx
  have had := (C.admitted x).mp hx
  have he0 : ‖(C.layout x).2.2.2.2.1‖ ≤ C.amplitude := had.2.2.2.2.1.le
  have hd0 : ‖(C.layout x).2.2.2.2.2.1‖ ≤ C.amplitude := had.2.2.2.2.2.1.le
  have hs := (additiveB_action_point_spec _ _ u hm.1 hm.2.1 hu.1).2
  change action _ _ (additiveBActionPoint C x u) = (C.layout x).1 + u at hs
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  simp only [hl] at hr he0 hd0 hs ⊢
  simp only [additiveBActionLength, hl] at hu hr ⊢
  constructor
  · apply (pi_norm_le_iff_of_nonneg
      (mul_nonneg (mul_nonneg C.amplitude_positive.le hM.le) (Real.exp_pos _).le)).mpr
    intro j
    change |additiveLeftProfiles S.left S.leftPower q δ (additiveBActionPoint C x u) e j| ≤ _
    unfold additiveLeftProfiles
    rw [hs, add_sub_cancel_left]
    have hw : (1 : ℝ) ≤ S.left.weight j := by exact_mod_cast S.left.positive j
    have he : |e j| ≤ C.amplitude := (norm_le_pi_norm e j).trans he0
    have hh := charged_power_envelope (e j) _ (S.leftPower j : ℝ) u _ C.amplitude (B j)
      hr.1.1 hu.1 hw C.amplitude_positive.le he (hleft j u _ hu.1 hr.1.1 hr.1.2.1 hr.1.2.2)
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hBM j) C.amplitude_positive.le) (Real.exp_pos _).le)
  · apply (pi_norm_le_iff_of_nonneg
      (mul_nonneg (mul_nonneg C.amplitude_positive.le hM.le) (Real.exp_pos _).le)).mpr
    intro j
    change |additiveRightProfiles S.right S.rightPower q Q δ (additiveBActionPoint C x u) d j| ≤ _
    unfold additiveRightProfiles
    rw [hs, show Q - (q + u) = Q - q - u by ring]
    have hw : (1 : ℝ) ≤ S.right.weight j := by exact_mod_cast S.right.positive j
    have he : |d j| ≤ C.amplitude := (norm_le_pi_norm d j).trans hd0
    have hh := charged_power_envelope (d j) _ (S.rightPower j : ℝ) (Q - q - u) _ C.amplitude (D j)
      hr.2.1 (sub_nonneg.mpr hu.2) hw C.amplitude_positive.le he
      (hright j (Q - q - u) _ (sub_nonneg.mpr hu.2) hr.2.1 hr.2.2.1 hr.2.2.2)
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hDM j) C.amplitude_positive.le) (Real.exp_pos _).le)

end Hilbert16.RawPackets.AdditiveBActionNormalization
