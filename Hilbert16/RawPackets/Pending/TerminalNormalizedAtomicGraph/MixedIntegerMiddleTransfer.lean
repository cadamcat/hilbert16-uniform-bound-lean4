import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Exact mixed state reconstruction and the same-source middle transfer -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

def mixedIntegerGaugeInverse (S : MixedSpec) (W v t y : ℝ) : ℝ :=
  (if S.damped then Real.exp (-W*t) else 1)*(v+y)

theorem mixedIntegerGaugeInverse_original {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (v : ℝ) (x : Space a) (t : ℝ) :
    mixedIntegerGaugeInverse S (C.layout x).2.1 v t (mixedIntegerGaugeTrajectory C v x t) = K.solution x t := by
  cases h : S.damped
  · simp [mixedIntegerGaugeInverse,mixedIntegerGaugeTrajectory,h]
  · simp only [mixedIntegerGaugeInverse,mixedIntegerGaugeTrajectory,h,ite_true,add_sub_cancel]
    rw [← mul_assoc,← Real.exp_add]
    ring_nf
    simp

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
  (N : MixedChargeNormalization S) (Q : MixedIntegerSource R N)

def mixedIntegerMiddleReconstruction (A : ℝ) (x : Space a) (s : ℝ) : ℝ :=
  mixedIntegerGaugeInverse S (C.layout x).2.1 v (layerMiddleTime (A/N.clock (C.layout x).1) s)
    (Q.room.kernel.solution (mixedIntegerArguments C R N A x) s)

/-- The whole source flow reconstructs the actual original state on the
middle interval throughout the common independent old domain.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixed_integer_middle_reconstruction_identity (rates : MixedBoundedWRateData S)
    (A : ℝ) (hA : 0 ≤ A) (x : Space a) (hx : x ∈ K.domain)
    (hcut : 2*A ≤ N.clock (C.layout x).1)
    (hnew : mixedIntegerArguments C R N A x ∈ Q.room.kernel.domain) :
    EqOn (mixedIntegerMiddleReconstruction C R N Q A x)
      (fun s => K.solution x (layerMiddleTime (A/N.clock (C.layout x).1) s)) (Icc (0 : ℝ) 1) := by
  intro s hs
  unfold mixedIntegerMiddleReconstruction
  rw [mixed_integer_middle_flow_identity C R N Q rates A hA x hx hcut hnew hs]
  exact mixedIntegerGaugeInverse_original C v x _

/-- The SAME selected source transfer gives the exact old state at the
end of the middle interval, before any terminal ordinary operation.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixed_integer_middle_transfer_identity (rates : MixedBoundedWRateData S)
    (A : ℝ) (hA : 0 ≤ A) (x : Space a) (hx : x ∈ K.domain)
    (hcut : 2*A ≤ N.clock (C.layout x).1)
    (hnew : mixedIntegerArguments C R N A x ∈ Q.room.kernel.domain) :
    mixedIntegerGaugeInverse S (C.layout x).2.1 v (1-A/N.clock (C.layout x).1)
      (Q.room.kernel.transfer (mixedIntegerArguments C R N A x)) =
        K.solution x (1-A/N.clock (C.layout x).1) := by
  have h := mixed_integer_middle_reconstruction_identity C R N Q rates A hA x hx hcut hnew
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  rw [Q.room.kernel.transfer_identity _ hnew]
  have ht : layerMiddleTime (A/N.clock (C.layout x).1) 1 = 1-A/N.clock (C.layout x).1 := by
    unfold layerMiddleTime
    ring
  simpa only [mixedIntegerMiddleReconstruction,ht] using h

end Hilbert16.RawPackets
