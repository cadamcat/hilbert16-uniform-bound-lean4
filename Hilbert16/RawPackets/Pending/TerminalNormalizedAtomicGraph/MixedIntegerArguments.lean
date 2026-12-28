import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
/-! # Actual middle arguments and quantitative integer-profile bounds -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

def mixedIntegerArguments {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)}
    (R : MixedBoundedWFieldRoom S v ξ) (N : MixedChargeNormalization S) (A : ℝ) (x : Space a) :
    LayerPoint (R.integerSpec N) :=
  (layerEquiv N.left.count N.right.count (mixedIntegerOrdinaryCount S)).symm
    (N.clock (C.layout x).1-2*A,
      layerProfiles N.left A 1 (mixedPositiveAmplitudes S.left (C.layout x).2.2.1),
      layerProfiles N.right A 1 (mixedPositiveAmplitudes S.right (C.layout x).2.2.2.1),
      mixedIntegerGaugeTrajectory C v x (A/N.clock (C.layout x).1),
      mixedIntegerParameter (A/N.clock (C.layout x).1) (mixedBoundedWParameters C x))

/-- Original independent amplitude bounds give the SAME exponential
margin for both integer-charge middle profiles.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixed_integer_profiles_bound {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S)
    (A : ℝ) (hA : 0 ≤ A) (x : Space a) (hx : x ∈ K.domain) :
    ‖layerProfiles N.left A 1 (mixedPositiveAmplitudes S.left (C.layout x).2.2.1)‖ ≤
      C.amplitude*Real.exp (-A) ∧
    ‖layerProfiles N.right A 1 (mixedPositiveAmplitudes S.right (C.layout x).2.2.2.1)‖ ≤
      C.amplitude*Real.exp (-A) := by
  obtain ⟨_,_,_,_,_,_,_,he,hd,_,_⟩ := (C.admitted x).mp hx
  exact ⟨(layerProfiles_norm_le_exponential _ _ _ hA).trans
    (mul_le_mul_of_nonneg_right ((mixedPositiveAmplitudes_norm _ _).trans he.le) (Real.exp_nonneg _)),
    (layerProfiles_norm_le_exponential _ _ _ hA).trans
    (mul_le_mul_of_nonneg_right ((mixedPositiveAmplitudes_norm _ _).trans hd.le) (Real.exp_nonneg _))⟩

end Hilbert16.RawPackets
