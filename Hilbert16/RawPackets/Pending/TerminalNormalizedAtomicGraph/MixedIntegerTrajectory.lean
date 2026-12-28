import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerOriginalField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
/-! # Original gauge trajectories solve the exact integer-charge field -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

def mixedIntegerGaugeTrajectory {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (v : ℝ) (x : Space a) (t : ℝ) : ℝ :=
  (if S.damped then Real.exp ((C.layout x).2.1*t) else 1)*K.solution x t-v

/-- The whole original gauge trajectory satisfies the exact rescaled
one-rate equation. Only the old trajectory room is used here; the old
input and its fast amplitudes need not fit a new numerical source room.
Source: 10-terminal.tex:846–945,973–1029,1085–1105. -/
theorem mixedIntegerGaugeTrajectory_derivative {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (rates : MixedBoundedWRateData S) {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) (x : Space a) (hx : x ∈ K.domain) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (mixedIntegerGaugeTrajectory C v x)
      (N.clock (C.layout x).1 * (R.integerSpec N).field.realValue
        (mixedIntegerOriginalArguments C N v x t (K.solution x t))) t := by
  have hv : N.clock (C.layout x).1 * (R.integerSpec N).field.realValue
      (mixedIntegerOriginalArguments C N v x t (K.solution x t)) =
      (C.layout x).1 * R.field.realValue (mixedBoundedWActualArguments C v x t (K.solution x t)) := by
    change N.clock _ * (R.integerField N).realValue _ = _
    rw [R.integerField_realValue, mixedIntegerOriginalArguments_gauge]
    calc N.clock (C.layout x).1 * ((N.scale : ℝ)*R.field.realValue
          (mixedBoundedWActualArguments C v x t (K.solution x t))) =
        ((N.scale : ℝ)*N.clock (C.layout x).1)*R.field.realValue
          (mixedBoundedWActualArguments C v x t (K.solution x t)) := by ring
      _ = _ := by rw [N.scale_mul_clock]
  rw [hv]
  have hd := K.solution_derivative x hx t ht
  have hf := R.original_field C rates x hx t (K.solution x t) ht
    (C.trajectory_room x hx t ht) (K.solution_room x hx t ht)
  unfold mixedIntegerGaugeTrajectory
  cases h : S.damped
  · simp only [h, Bool.false_eq_true, ite_false, zero_add, mul_one] at hf
    rw [hf] at hd
    simpa only [h, Bool.false_eq_true, ite_false, one_mul] using hd.sub_const v
  · have he : HasDerivAt (fun s => Real.exp ((C.layout x).2.1*s))
        (Real.exp ((C.layout x).2.1*t)*(C.layout x).2.1) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (C.layout x).2.1).exp
    have hexp : Real.exp ((C.layout x).2.1*t)*Real.exp (-(C.layout x).2.1*t) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 1 <;> congr 1 <;> ring
    simp only [h, ite_true] at hf
    have hder := (he.mul hd).sub_const v
    have hid : Real.exp ((C.layout x).2.1*t)*(C.layout x).2.1*K.solution x t +
        Real.exp ((C.layout x).2.1*t)*K.field (x,t,K.solution x t) =
        (C.layout x).1*R.field.realValue (mixedBoundedWActualArguments C v x t (K.solution x t)) := by
      rw [hf]
      calc _ = ((C.layout x).1*R.field.realValue
          (mixedBoundedWActualArguments C v x t (K.solution x t))) *
          (Real.exp ((C.layout x).2.1*t)*Real.exp (-(C.layout x).2.1*t)) := by ring
        _ = _ := by rw [hexp, mul_one]
    rw [hid] at hder
    simpa only [h, ite_true, Pi.mul_apply] using hder

end Hilbert16.RawPackets
