import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowHolomorphic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.StableRealField
/-! # The original state room for bounded-length mixed forcing -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

theorem mixedDampedSlowForcing_re (S : MixedSpec)
    (x : Space (2 + mixedDampedParameterCount S)) :
    (mixedDampedSlowForcing S (complexify x)).re =
      mixedDampedLength S x * S.field.realValue (mixedDampedSourceArgument Real.exp S x) := by
  rw [mixedDampedSlowForcing, mixedDampedSourceArgument_complexify]
  change (((mixedDampedLength S x : ℝ) : ℂ) *
    S.field.value (complexify (mixedDampedSourceArgument Real.exp S x))).re = _
  rw [Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

/-- The original larger field box contains the full state disk at every
nonnegative finite length. No smaller stable-source radius is used.
Source: 08-mixed.tex:3–39; 10-terminal.tex:973–1029,1085–1105. -/
theorem mixed_damped_broad_room (S : MixedSpec) (hdamp : S.damped = true)
    (L : ℝ) (hL : 0 ≤ L) (e : Space S.left.count) (d : Space S.right.count)
    (η : Space S.ordinaryDimension) (he : ‖e‖ < S.profileRadius) (hd : ‖d‖ < S.profileRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (t z : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hz : |z| < S.stateRadius) :
    complexify (stableSlowArgument (mixedDampedParameter S L e d η) t z) ∈ mixedDampedSlowDomain S := by
  have hleft (j : Fin S.left.count) : 0 ≤ (S.left.intercept j : ℝ) * L + (S.left.slope j : ℝ) * 0 := by
    have hi : (0 : ℝ) < (S.left.intercept j : ℝ) := by exact_mod_cast ((S.damped_rates hdamp).1 j).2.1
    simpa only [mul_zero, add_zero] using mul_nonneg hi.le hL
  have hright (j : Fin S.right.count) : 0 ≤ (S.right.intercept j : ℝ) * L + (S.right.slope j : ℝ) * 0 := by
    have hi : (0 : ℝ) < (S.right.intercept j : ℝ) := by exact_mod_cast ((S.damped_rates hdamp).2 j).2.1
    simpa only [mul_zero, add_zero] using mul_nonneg hi.le hL
  have hprofiles (R : MixedRateList) (s : ℝ) (v : Space R.count) :
      (fun j => v j * Real.exp (-(R.intercept j : ℝ) * L * s)) = mixedFiniteProfiles R L 0 s v := by
    funext j
    simp [mixedFiniteProfiles, neg_mul]
  change mixedDampedSourceArgument Complex.exp S (complexify _) ∈ S.field.domain
  rw [mixedDampedSourceArgument_complexify]
  change complexify (mixedDampedSourceArgument Real.exp S
    (Fin.append ![t, z] (mixedDampedParameter S L e d η))) ∈ S.field.domain
  rw [mixedDampedSourceArgument_slow, Hilbert16.TerminalAnnuli.complexify_append,
    Hilbert16.TerminalAnnuli.complexify_append, Hilbert16.TerminalAnnuli.complexify_append]
  apply S.larger_room
  · rw [norm_complexify, hprofiles]
    exact (mixedFiniteProfiles_norm_le S.left L 0 t e hleft ht.1).trans_lt he
  · rw [norm_complexify, hprofiles]
    exact (mixedFiniteProfiles_norm_le S.right L 0 (1 - t) d hright (sub_nonneg.mpr ht.2)).trans_lt hd
  · rw [S.damped_center hdamp]
    have hzero : (⟨z, 0⟩ : ℂ) - ((0 : ℝ) : ℂ) = (z : ℂ) := by
      apply Complex.ext <;> simp
    rw [hzero]
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hz
  · rwa [norm_complexify_sub]

/-- Independent original mixed arguments retain the exact damping and
bounded forcing before any fast-time graph tie.
Source: 08-mixed.tex:3–39; 10-terminal.tex:846–945,1085–1105. -/
theorem mixed_damped_original_broad_field {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hdamp : S.damped = true)
    (x : Space a) (hx : x ∈ K.domain) (t z : ℝ) (hstate : (x, t, z) ∈ K.stateDomain) :
    K.field (x, t, z) = -(C.layout x).2.1 * z +
      (mixedDampedSlowForcing S (complexify (stableSlowArgument (mixedDampedSlowParameters C x) t z))).re := by
  rw [C.field_identity x t z hstate hx, hdamp, if_pos rfl, mixedDampedSlowForcing_re,
    mixed_damped_left_profiles S hdamp, mixed_damped_right_profiles S hdamp]
  simp only [mixedDampedSlowParameters, stableSlowArgument, mixedDampedLength_slow,
    mixedDampedSourceArgument_slow]
  rfl

end Hilbert16.RawPackets
