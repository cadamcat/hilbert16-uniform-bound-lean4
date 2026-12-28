import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
/-! # Fixed independent profile margins after a reciprocal-clock cut -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

theorem mixed_damped_rate_lower (S : MixedSpec) (hdamp : S.damped = true) (c : ℝ) :
    (∀ j, S.fastLower ≤ S.left.rate c j) ∧ (∀ j, S.fastLower ≤ S.right.rate c j) := by
  constructor
  · intro j
    have hj := (S.damped_rates hdamp).1 j
    simpa only [MixedRateList.rate,hj.1,Rat.cast_zero,zero_mul,add_zero] using
      S.fast_rates.1 j hj.2.2
  · intro j
    have hj := (S.damped_rates hdamp).2 j
    simpa only [MixedRateList.rate,hj.1,Rat.cast_zero,zero_mul,add_zero] using
      S.fast_rates.2 j hj.2.2

theorem mixedProfiles_norm_of_elapsed_action (R : MixedRateList) (L W t A σ : ℝ)
    (e : Space R.count) (hA : 0 ≤ A) (hσ : 0 ≤ σ)
    (rates : ∀ j, σ ≤ R.rate (W/L) j) (elapsed : A ≤ L*t) :
    ‖mixedProfiles R L W t e‖ ≤ ‖e‖*Real.exp (-σ*A) := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))).mpr
  intro j
  have hh : σ*A ≤ R.rate (W/L) j*(L*t) :=
    mul_le_mul (rates j) elapsed hA (hσ.trans (rates j))
  have he : Real.exp (-R.rate (W/L) j*L*t) ≤ Real.exp (-σ*A) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    ‖mixedProfiles R L W t e j‖ = ‖e j‖*Real.exp (-R.rate (W/L) j*L*t) := by
      simp only [mixedProfiles,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    _ ≤ ‖e j‖*Real.exp (-σ*A) := mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ ≤ ‖e‖*Real.exp (-σ*A) := mul_le_mul_of_nonneg_right (norm_le_pi_norm e j) (Real.exp_nonneg _)

/-- A fixed cut makes BOTH original damped endpoint amplitudes small on
every admitted independent argument, uniformly in the clock ratio.
Source: 08-mixed.tex:3–39,54–65; 10-terminal.tex:890–945,973–1029. -/
theorem mixed_damped_reciprocal_cut_profiles {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hdamp : S.damped = true) (A : ℝ) (hA : 0 ≤ A)
    {x : Space a} (hx : x ∈ K.domain) :
    ‖mixedProfiles S.left (C.layout x).1 (C.layout x).2.1
      (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) (C.layout x).2.2.1‖ ≤
        C.amplitude*Real.exp (-S.fastLower*A) ∧
    ‖mixedProfiles S.right (C.layout x).1 (C.layout x).2.1
      (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) (C.layout x).2.2.2.1‖ ≤
        C.amplitude*Real.exp (-S.fastLower*A) := by
  obtain ⟨hL,hW,_,_,_,_,_,he,hd,_⟩ := (C.admitted _).mp hx
  have hcut := mixedReciprocalCut_bounds A _ _ hA hL hW
  have rates := mixed_damped_rate_lower S hdamp ((C.layout x).2.1/(C.layout x).1)
  constructor
  · exact (mixedProfiles_norm_of_elapsed_action S.left _ _ _ A S.fastLower _ hA
      S.fastLower_positive.le rates.1 hcut.2.1).trans
        (mul_le_mul_of_nonneg_right he.le (Real.exp_nonneg _))
  · exact (mixedProfiles_norm_of_elapsed_action S.right _ _ _ A S.fastLower _ hA
      S.fastLower_positive.le rates.2 hcut.2.1).trans
        (mul_le_mul_of_nonneg_right hd.le (Real.exp_nonneg _))

end Hilbert16.RawPackets
