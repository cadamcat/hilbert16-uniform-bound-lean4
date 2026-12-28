import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerStateAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerStateFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Three-stage endpoint composition with the same integer source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
  (N : MixedChargeNormalization S) (Q : MixedIntegerSource R N)

def mixedIntegerSeriesLeft (A : ℝ) (x : Space a) : Space a :=
  mixedEndpointArguments C (A/N.clock (C.layout x).1) true x (C.layout x).2.2.2.2.1

def mixedIntegerSeriesArguments (A : ℝ) (L : BoundedAnalyticOperation a) (x : Space a) : LayerPoint (R.integerSpec N) :=
  mixedIntegerStateArguments C R N A x (L.value (mixedIntegerSeriesLeft C N A x))

def mixedIntegerSeriesMiddle (A : ℝ) (L : BoundedAnalyticOperation a) (x : Space a) : ℝ :=
  Q.room.kernel.transfer (mixedIntegerSeriesArguments C R N A L x)+v

def mixedIntegerSeriesRight (A : ℝ) (L : BoundedAnalyticOperation a) (x : Space a) : Space a :=
  mixedEndpointArguments C (A/N.clock (C.layout x).1) false x (mixedIntegerSeriesMiddle C R N Q A L x)

def mixedIntegerSeriesTransfer (A : ℝ) (op : Bool → BoundedAnalyticOperation a) (x : Space a) : ℝ :=
  (op false).value (mixedIntegerSeriesRight C R N Q A (op true) x)

end Hilbert16.RawPackets
