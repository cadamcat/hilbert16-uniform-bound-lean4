import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerActualCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleTransfer
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Actual source calls retain whole middle identities on one open old domain -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {N : MixedChargeNormalization S} {sequence : ℕ → Space a}
  {ξ : Space (mixedBoundedWParameterCount S)}

def MixedIntegerActualCall.WholeMiddle (V : MixedIntegerActualCall C N sequence ξ) : Prop :=
  IsOpen (mixedIntegerCommonDomain C V.fieldRoom N V.source V.cut) ∧
  AnalyticOnNhd ℝ (mixedIntegerArguments C V.fieldRoom N V.cut) (mixedIntegerCutDomain C N V.cut) ∧
  (∀ᶠ n in atTop, sequence n ∈ mixedIntegerCommonDomain C V.fieldRoom N V.source V.cut) ∧
  ∀ x ∈ mixedIntegerCommonDomain C V.fieldRoom N V.source V.cut,
    EqOn (V.source.room.kernel.solution (mixedIntegerArguments C V.fieldRoom N V.cut x))
      (fun s => mixedIntegerGaugeTrajectory C V.center x
        (layerMiddleTime (V.cut/N.clock (C.layout x).1) s)) (Icc (0 : ℝ) 1) ∧
    EqOn (mixedIntegerMiddleReconstruction C V.fieldRoom N V.source V.cut x)
      (fun s => K.solution x (layerMiddleTime (V.cut/N.clock (C.layout x).1) s)) (Icc (0 : ℝ) 1) ∧
    mixedIntegerGaugeInverse S (C.layout x).2.1 V.center (1-V.cut/N.clock (C.layout x).1)
      (V.source.room.kernel.transfer (mixedIntegerArguments C V.fieldRoom N V.cut x)) =
        K.solution x (1-V.cut/N.clock (C.layout x).1)

/-- The actual source call's whole gauge flow, old-state reconstruction
and endpoint transfer agree on one OPEN independent old domain containing
an actual sequence tail. The SAME source and cut are retained throughout.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_integer_actual_whole_middle (V : MixedIntegerActualCall C N sequence ξ)
    (admitted : ∀ n, sequence n ∈ K.domain) (rates : MixedBoundedWRateData S) : V.WholeMiddle := by
  refine ⟨mixedIntegerCommonDomain_open C V.fieldRoom N V.source V.cut V.cut_positive,
    mixed_integer_arguments_analytic C V.fieldRoom N V.cut V.cut_positive,?_,?_⟩
  · filter_upwards [V.admitted,V.residual_large.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hq
    exact ⟨⟨admitted n,sub_pos.mp hq⟩,hn⟩
  · intro x hx
    exact ⟨mixed_integer_middle_flow_identity C V.fieldRoom N V.source rates V.cut V.cut_positive.le
        x hx.1.1 hx.1.2.le hx.2,
      mixed_integer_middle_reconstruction_identity C V.fieldRoom N V.source rates V.cut V.cut_positive.le
        x hx.1.1 hx.1.2.le hx.2,
      mixed_integer_middle_transfer_identity C V.fieldRoom N V.source rates V.cut V.cut_positive.le
        x hx.1.1 hx.1.2.le hx.2⟩

end Hilbert16.RawPackets
