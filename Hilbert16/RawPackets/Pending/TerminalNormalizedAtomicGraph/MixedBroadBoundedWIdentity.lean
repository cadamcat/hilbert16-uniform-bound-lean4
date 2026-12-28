import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
/-! # Bounded-clock gauge identities on the broad mixed field -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

/-- The actual source argument identity requires a nonzero length, but
does not require the new initial state to lie in the old input box.
Source: 10-terminal.tex:846–945,973–1029,1085–1105. -/
theorem mixedBoundedWActualArguments_broad_source
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    (rates : MixedBoundedWRateData S) (v : ℝ) (x : Space a)
    (hL : (C.layout x).1 ≠ 0) (t z : ℝ) :
    mixedBoundedWSourceArgument Real.exp S v false (mixedBoundedWActualArguments C v x t z) =
      mixedFiniteArgument S (C.layout x,t,z-S.stateCenter) := by
  rw [mixedBoundedWActualArguments,mixedBoundedWParameters,mixedBoundedWSourceArgument_pack]
  simp only [Bool.false_eq_true,ite_false]
  rw [show v + ((if S.damped then Real.exp ((C.layout x).2.1*t) else 1)*z-v) =
    (if S.damped then Real.exp ((C.layout x).2.1*t) else 1)*z by ring]
  rw [mixedBoundedWProfiles_actual _ _ _ _ _ hL (fun j => (rates.1 j).1),
    mixedBoundedWProfiles_actual _ _ _ _ _ hL (fun j => (rates.2.1 j).1),mixedBoundedWGauge_inverse,
    mixedProfiles_eq_finite _ _ _ _ _ hL,mixedProfiles_eq_finite _ _ _ _ _ hL]
  simp only [mixedFiniteArgument,sub_add_cancel]

/-- The broad undamped generator is the exact independent gauge field.
All amplitude and coefficient copies remain independent; only their
original larger-box bounds are used in the pure-profile subtraction.
Source: 10-terminal.tex:846–945,973–1029,1085–1105. -/
theorem MixedBoundedWFieldRoom.broad_undamped_field
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    (rates : MixedBoundedWRateData S) (hdamp : S.damped = false) {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (x : Space a) (hL : (C.layout x).1 ≠ 0) (hW : 0 ≤ (C.layout x).2.1)
    (he : ‖(C.layout x).2.2.1‖ < S.profileRadius)
    (hd : ‖(C.layout x).2.2.2.1‖ < S.profileRadius)
    (hη : ‖(C.layout x).2.2.2.2.2-S.parameterCenter‖ < S.parameterRadius)
    (t z : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hz : |z-S.stateCenter| < S.stateRadius) :
    mixedFiniteField S (C.layout x,t,z-S.stateCenter) =
      (C.layout x).1*R.field.realValue (mixedBoundedWActualArguments C v x t z) := by
  have hvalue : R.field.realValue (mixedBoundedWActualArguments C v x t z) =
      (mixedBoundedWValue S v (complexify (mixedBoundedWActualArguments C v x t z))).re :=
    congrArg Complex.re (congrFun R.value _)
  rw [hvalue,mixedBoundedWValue_re,mixedBoundedWActualArguments_broad_source C rates v x hL]
  have hzero : S.field.realValue (mixedBoundedWSourceArgument Real.exp S v true
      (mixedBoundedWActualArguments C v x t z)) = 0 := by
    rw [mixedBoundedWActualArguments,mixedBoundedWParameters,mixedBoundedWSourceArgument_pack]
    simp only [ite_true,hdamp,Bool.false_eq_true,ite_false,one_mul]
    rw [show v+(z-v) = z by ring]
    exact mixedBoundedWPure_original_zero S rates _ t z _ _ _ hW ht he hd hz hη
  simp only [hzero,sub_zero,hdamp,Bool.false_eq_true,ite_false,one_mul,
    mixedFiniteField,zero_add]

end Hilbert16.RawPackets
