import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWHolomorphic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.StableRealField
/-! # Exact original mixed fields in bounded-clock gauge coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

theorem mixedBoundedWGauge_inverse (S : MixedSpec) (W t z : ℝ) :
    (if S.damped then Real.exp (-W*t) else 1) *
      ((if S.damped then Real.exp (W*t) else 1) * z) = z := by
  cases h : S.damped
  · simp [h]
  · simp only [h, ite_true]
    rw [show -W*t = -(W*t) by ring, Real.exp_neg, ← mul_assoc,
      inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]

def mixedBoundedWActualArguments {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (v : ℝ) (x : Space a) (t z : ℝ) : MixedBoundedWPoint S ℝ :=
  mixedBoundedWPack S t ((if S.damped then Real.exp ((C.layout x).2.1*t) else 1)*z-v)
    (mixedBoundedWFastProfiles S.left (C.layout x).1 t (C.layout x).2.2.1)
    (mixedBoundedWFastProfiles S.right (C.layout x).1 (1-t) (C.layout x).2.2.2.1)
    (mixedBoundedWParameters C x)

theorem mixedBoundedWValue_re (S : MixedSpec) (v : ℝ) (x : MixedBoundedWPoint S ℝ) :
    (mixedBoundedWValue S v (complexify x)).re =
      (if S.damped then Real.exp (mixedBoundedWClock S x * mixedBoundedWTime S x) else 1) *
        (S.field.realValue (mixedBoundedWSourceArgument Real.exp S v false x) -
          S.field.realValue (mixedBoundedWSourceArgument Real.exp S v true x)) := by
  unfold mixedBoundedWValue
  rw [mixedBoundedWSourceArgument_complexify, mixedBoundedWSourceArgument_complexify]
  have he : (if S.damped then Complex.exp (mixedBoundedWClock S (complexify x) *
      mixedBoundedWTime S (complexify x)) else 1) =
      ((if S.damped then Real.exp (mixedBoundedWClock S x * mixedBoundedWTime S x) else 1 : ℝ) : ℂ) := by
    cases h : S.damped <;> simp [h, mixedBoundedWClock, mixedBoundedWTime, complexify, Complex.ofReal_exp]
  rw [he, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
  rfl

theorem mixedBoundedWActualArguments_source {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (rates : MixedBoundedWRateData S)
    (v : ℝ) (x : Space a) (hx : x ∈ K.domain) (t z : ℝ) :
    mixedBoundedWSourceArgument Real.exp S v false (mixedBoundedWActualArguments C v x t z) =
      Fin.append (Fin.append (Fin.append (mixedProfiles S.left (C.layout x).1 (C.layout x).2.1 t (C.layout x).2.2.1)
        (mixedProfiles S.right (C.layout x).1 (C.layout x).2.1 (1-t) (C.layout x).2.2.2.1))
          (fun _ : Fin 1 => z)) (C.layout x).2.2.2.2.2 := by
  have hL : (C.layout x).1 ≠ 0 := ((C.admitted x).mp hx).1.ne'
  rw [mixedBoundedWActualArguments, mixedBoundedWParameters, mixedBoundedWSourceArgument_pack]
  simp only [Bool.false_eq_true, ite_false]
  rw [show v + ((if S.damped then Real.exp ((C.layout x).2.1*t) else 1)*z-v) =
    (if S.damped then Real.exp ((C.layout x).2.1*t) else 1)*z by ring]
  rw [mixedBoundedWProfiles_actual _ _ _ _ _ hL (fun j => (rates.1 j).1),
    mixedBoundedWProfiles_actual _ _ _ _ _ hL (fun j => (rates.2.1 j).1), mixedBoundedWGauge_inverse]

theorem mixedBoundedWPure_original_zero (S : MixedSpec) (rates : MixedBoundedWRateData S)
    (W t z : ℝ) (e : Space S.left.count) (d : Space S.right.count) (η : Space S.ordinaryDimension)
    (hW : 0 ≤ W) (ht : t ∈ Icc (0 : ℝ) 1) (he : ‖e‖ < S.profileRadius)
    (hd : ‖d‖ < S.profileRadius) (hz : |z-S.stateCenter| < S.stateRadius)
    (hη : ‖η-S.parameterCenter‖ < S.parameterRadius) :
    S.field.realValue (Fin.append (Fin.append (Fin.append
      (mixedBoundedWProfiles Real.exp S.left W t 0 e)
      (mixedBoundedWProfiles Real.exp S.right W (1-t) 0 d)) (fun _ : Fin 1 => z)) η) = 0 := by
  have hE : ‖complexify (mixedBoundedWProfiles Real.exp S.left W t 0 e)‖ < S.profileRadius := by
    rw [norm_complexify]
    exact (mixedBoundedWProfiles_pure_norm _ _ _ _ hW ht.1
      (fun j => (rates.1 j).1) (fun j => (rates.1 j).2)).trans_lt he
  have hH : ‖complexify (mixedBoundedWProfiles Real.exp S.right W (1-t) 0 d)‖ < S.profileRadius := by
    rw [norm_complexify]
    exact (mixedBoundedWProfiles_pure_norm _ _ _ _ hW (sub_nonneg.mpr ht.2)
      (fun j => (rates.2.1 j).1) (fun j => (rates.2.1 j).2)).trans_lt hd
  have hzC : ‖(z : ℂ) - (S.stateCenter : ℂ)‖ < S.stateRadius := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hz
  have hηC : ‖complexify η-complexify S.parameterCenter‖ < S.parameterRadius := by rwa [norm_complexify_sub]
  have hzero := S.fast_vanishing _ _ (z : ℂ) (complexify η) hE hH hzC hηC
    (fun j hj => by
      change ((mixedBoundedWProfiles (𝕜 := ℝ) Real.exp S.left W t 0 e j : ℝ) : ℂ) = 0
      rw [mixedBoundedWProfiles_pure_fast _ _ _ _ rates.2.2.1 j hj, Complex.ofReal_zero])
    (fun j hj => by
      change ((mixedBoundedWProfiles (𝕜 := ℝ) Real.exp S.right W (1-t) 0 d j : ℝ) : ℂ) = 0
      rw [mixedBoundedWProfiles_pure_fast _ _ _ _ rates.2.2.2 j hj, Complex.ofReal_zero])
  change (S.field.value (complexify _)).re = 0
  rw [Hilbert16.TerminalAnnuli.complexify_append, Hilbert16.TerminalAnnuli.complexify_append,
    Hilbert16.TerminalAnnuli.complexify_append]
  exact congrArg Complex.re hzero

/-- The original independent mixed field is exactly the bounded-clock
gauge forcing with its large length prefactor. Pure-profile subtraction
uses the structural vanishing identity throughout the original box.
Source: 10-terminal.tex:846–945,973–1029,1085–1105. -/
theorem mixed_bounded_W_original_field_identity {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (rates : MixedBoundedWRateData S) (v : ℝ)
    (x : Space a) (hx : x ∈ K.domain) (t z : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : |z-S.stateCenter| < S.stateRadius) (hstate : (x,t,z) ∈ K.stateDomain) :
    K.field (x,t,z) = (if S.damped then -(C.layout x).2.1*z else 0) +
      (C.layout x).1 * (if S.damped then Real.exp (-(C.layout x).2.1*t) else 1) *
        (mixedBoundedWValue S v (complexify (mixedBoundedWActualArguments C v x t z))).re := by
  rw [mixedBoundedWValue_re, mixedBoundedWActualArguments_source C rates v x hx]
  have hzero : S.field.realValue (mixedBoundedWSourceArgument Real.exp S v true
      (mixedBoundedWActualArguments C v x t z)) = 0 := by
    rw [mixedBoundedWActualArguments, mixedBoundedWParameters, mixedBoundedWSourceArgument_pack]
    simp only [ite_true]
    rw [show v + ((if S.damped then Real.exp ((C.layout x).2.1*t) else 1)*z-v) =
      (if S.damped then Real.exp ((C.layout x).2.1*t) else 1)*z by ring,
      mixedBoundedWGauge_inverse]
    obtain ⟨_, hW, _, _, _, _, _, he, hd, _, hη⟩ := (C.admitted x).mp hx
    exact mixedBoundedWPure_original_zero S rates _ t z _ _ _ hW.le ht
      (he.trans C.amplitude_small) (hd.trans C.amplitude_small) hz (hη.trans C.parameterSlack_small)
  rw [hzero, sub_zero, C.field_identity x t z hstate hx]
  have hcoords : mixedBoundedWClock S (mixedBoundedWActualArguments C v x t z) = (C.layout x).2.1 ∧
      mixedBoundedWTime S (mixedBoundedWActualArguments C v x t z) = t := by
    simp [mixedBoundedWClock, mixedBoundedWTime, mixedBoundedWActualArguments,
      mixedBoundedWPack, mixedBoundedWFieldParameter, mixedBoundedWParameters, mixedBoundedWParameter]
  rw [hcoords.1,hcoords.2]
  rw [mul_assoc, mixedBoundedWGauge_inverse]
  rfl

/-- The constructed bounded field keeps the exact original generator,
with every independent coefficient and amplitude still present.
Source: 10-terminal.tex:846–945,973–1029,1085–1105. -/
theorem MixedBoundedWFieldRoom.original_field {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (rates : MixedBoundedWRateData S) {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (x : Space a) (hx : x ∈ K.domain) (t z : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : |z-S.stateCenter| < S.stateRadius) (hstate : (x,t,z) ∈ K.stateDomain) :
    K.field (x,t,z) = (if S.damped then -(C.layout x).2.1*z else 0) +
      (C.layout x).1 * (if S.damped then Real.exp (-(C.layout x).2.1*t) else 1) *
        R.field.realValue (mixedBoundedWActualArguments C v x t z) := by
  have hvalue : R.field.realValue (mixedBoundedWActualArguments C v x t z) =
      (mixedBoundedWValue S v (complexify (mixedBoundedWActualArguments C v x t z))).re :=
    congrArg Complex.re (congrFun R.value _)
  rw [hvalue]
  exact mixed_bounded_W_original_field_identity C rates v x hx t z ht hz hstate

end Hilbert16.RawPackets
