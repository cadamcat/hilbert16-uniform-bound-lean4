import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
/-! # Independent middle arguments with a supplied incoming state -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
  (N : MixedChargeNormalization S)

/-- The incoming state is independent of the old kernel solution; all
old bounded coefficient copies remain in the shifted ordinary tuple.
Source: 10-terminal.tex:846–945,973–1029; 11-counting.tex:724–778. -/
def mixedIntegerStateArguments (A : ℝ) (x : Space a) (z : ℝ) : LayerPoint (R.integerSpec N) :=
  (layerEquiv N.left.count N.right.count (mixedIntegerOrdinaryCount S)).symm
    (N.clock (C.layout x).1-2*A,
      layerProfiles N.left A 1 (mixedPositiveAmplitudes S.left (C.layout x).2.2.1),
      layerProfiles N.right A 1 (mixedPositiveAmplitudes S.right (C.layout x).2.2.2.1),z-v,
      mixedIntegerParameter (A/N.clock (C.layout x).1) (mixedBoundedWParameters C x))

theorem mixedIntegerStateArguments_layout (A : ℝ) (x : Space a) (z : ℝ) :
    (layerEquiv N.left.count N.right.count (mixedIntegerOrdinaryCount S))
      (mixedIntegerStateArguments C R N A x z) =
    (N.clock (C.layout x).1-2*A,
      layerProfiles N.left A 1 (mixedPositiveAmplitudes S.left (C.layout x).2.2.1),
      layerProfiles N.right A 1 (mixedPositiveAmplitudes S.right (C.layout x).2.2.2.1),z-v,
      mixedIntegerParameter (A/N.clock (C.layout x).1) (mixedBoundedWParameters C x)) :=
  (layerEquiv _ _ _).apply_symm_apply _

theorem mixedIntegerStateArguments_layerArgs (A : ℝ) (x : Space a) (z s w : ℝ) :
    layerArgs (R.integerSpec N) (mixedIntegerStateArguments C R N A x z) s w =
      mixedIntegerMiddleArguments C N A x s w := by
  have h := mixedIntegerStateArguments_layout C R N A x z
  have hq := congrArg Prod.fst h
  have he := congrArg (fun u => u.2.1) h
  have hh := congrArg (fun u => u.2.2.1) h
  have hp := congrArg (fun u => u.2.2.2.2) h
  change layerRate N.left.count N.right.count (mixedIntegerOrdinaryCount S) (mixedIntegerStateArguments C R N A x z) = _ at hq
  change layerLeft N.left.count N.right.count (mixedIntegerOrdinaryCount S) (mixedIntegerStateArguments C R N A x z) = _ at he
  change layerRight N.left.count N.right.count (mixedIntegerOrdinaryCount S) (mixedIntegerStateArguments C R N A x z) = _ at hh
  change layerParam N.left.count N.right.count (mixedIntegerOrdinaryCount S) (mixedIntegerStateArguments C R N A x z) = _ at hp
  change mixedIntegerPack S s
    (layerProfiles N.left (layerRate N.left.count N.right.count (mixedIntegerOrdinaryCount S) (mixedIntegerStateArguments C R N A x z)) s
      (layerLeft N.left.count N.right.count (mixedIntegerOrdinaryCount S) (mixedIntegerStateArguments C R N A x z)))
    (layerProfiles N.right (layerRate N.left.count N.right.count (mixedIntegerOrdinaryCount S) (mixedIntegerStateArguments C R N A x z)) (1-s)
      (layerRight N.left.count N.right.count (mixedIntegerOrdinaryCount S) (mixedIntegerStateArguments C R N A x z))) w
    (layerParam N.left.count N.right.count (mixedIntegerOrdinaryCount S) (mixedIntegerStateArguments C R N A x z)) = _
  rw [hq,he,hh,hp]
  rfl

end Hilbert16.RawPackets
