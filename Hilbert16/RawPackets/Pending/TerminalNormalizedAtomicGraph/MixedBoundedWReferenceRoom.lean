import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWHolomorphic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.HolomorphicStableRoom
import Hilbert16.TerminalModels.StableRealField
/-! # Original analytic room for bounded-clock mixed reference states -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

theorem mixedBoundedWReference_state (S : MixedSpec) (v W t : ℝ) (hW : 0 ≤ W) (ht : 0 ≤ t)
    (hv : |v - S.stateCenter| < S.stateRadius) :
    |(if S.damped then Real.exp (-W*t) else 1) * v - S.stateCenter| < S.stateRadius := by
  cases h : S.damped
  · simpa only [h, Bool.false_eq_true, ite_false, one_mul] using hv
  · have hv0 : |v| < S.stateRadius := by simpa only [S.damped_center h, sub_zero] using hv
    have he : Real.exp (-W*t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hW) ht)
    have hz := (mul_le_of_le_one_right (abs_nonneg v) he).trans_lt hv0
    simpa only [h, ite_true, S.damped_center h, sub_zero, abs_mul,
      abs_of_pos (Real.exp_pos _), mul_comm] using hz

/-- The full compact reference path, with the original NONZERO slow
amplitudes, stays in the old larger analytic box. This also covers W=0.
Source: 08-mixed.tex:3–39; 10-terminal.tex:973–1029,1085–1105. -/
theorem mixedBoundedWReference_room (S : MixedSpec) (rates : MixedBoundedWRateData S)
    (v W : ℝ) (hW : 0 ≤ W) (e : Space S.left.count) (d : Space S.right.count)
    (η : Space S.ordinaryDimension) (he : ‖e‖ < S.profileRadius) (hd : ‖d‖ < S.profileRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) (hv : |v - S.stateCenter| < S.stateRadius)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    complexSlowArgument (complexify (mixedBoundedWFieldParameter S 0 0 (mixedBoundedWParameter S W e d η)))
      (t : ℂ) 0 ∈ mixedBoundedWDomain S v := by
  have hpure : complexify (mixedBoundedWSourceArgument Real.exp S v true
      (mixedBoundedWPack S t 0 0 0 (mixedBoundedWParameter S W e d η))) ∈ S.field.domain := by
    rw [mixedBoundedWSourceArgument_pack, Hilbert16.TerminalAnnuli.complexify_append,
      Hilbert16.TerminalAnnuli.complexify_append, Hilbert16.TerminalAnnuli.complexify_append]
    simp only [ite_true, add_zero]
    apply S.larger_room
    · rw [norm_complexify]
      exact (mixedBoundedWProfiles_pure_norm S.left W t e hW ht.1
        (fun j => (rates.1 j).1) (fun j => (rates.1 j).2)).trans_lt he
    · rw [norm_complexify]
      exact (mixedBoundedWProfiles_pure_norm S.right W (1-t) d hW (sub_nonneg.mpr ht.2)
        (fun j => (rates.2.1 j).1) (fun j => (rates.2.1 j).2)).trans_lt hd
    · let z : ℝ := (if S.damped then Real.exp (-W*t) else 1) * v
      have hdiff : (⟨z, 0⟩ : ℂ) - (S.stateCenter : ℂ) = ((z - S.stateCenter : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      change ‖(⟨z, 0⟩ : ℂ) - (S.stateCenter : ℂ)‖ < S.stateRadius
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
      exact mixedBoundedWReference_state S v W t hW ht.1 hv
    · rwa [norm_complexify_sub]
  have hpoint : complexSlowArgument
      (complexify (mixedBoundedWFieldParameter S 0 0 (mixedBoundedWParameter S W e d η))) (t : ℂ) 0 =
      complexify (mixedBoundedWPack S t 0 0 0 (mixedBoundedWParameter S W e d η)) := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · fin_cases j <;> rfl
    · simp [complexSlowArgument, mixedBoundedWPack, complexify]
  have heq : mixedBoundedWSourceArgument Real.exp S v false
      (mixedBoundedWPack S t 0 0 0 (mixedBoundedWParameter S W e d η)) =
      mixedBoundedWSourceArgument Real.exp S v true
        (mixedBoundedWPack S t 0 0 0 (mixedBoundedWParameter S W e d η)) := by
    rw [mixedBoundedWSourceArgument_pack, mixedBoundedWSourceArgument_pack]
    simp only [Bool.false_eq_true, ite_false, ite_true]
  constructor <;> rw [hpoint, mixedBoundedWSourceArgument_complexify]
  · rwa [heq]
  · exact hpure

end Hilbert16.RawPackets
