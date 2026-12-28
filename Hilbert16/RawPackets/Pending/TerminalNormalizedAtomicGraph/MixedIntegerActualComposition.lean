import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointCompositionIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerActualCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerActualMiddleFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCompositeRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerEndpointOperations
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleTransfer
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripOperation
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Actual full mixed compositions on one open old independent domain -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {N : MixedChargeNormalization S} {sequence : ℕ → Space a}
  {ξ : Space (mixedBoundedWParameterCount S)}

def MixedIntegerActualCall.FullComposition (V : MixedIntegerActualCall C N sequence ξ) : Prop :=
  ∃ (σ : ℕ → ℕ), StrictMono σ ∧
    ∃ op : Bool → BoundedAnalyticOperation (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))),
      MixedEndpointRealizes C N V.cut op ∧
      (∀ left : Bool,
        (mixedEquiv S.left.count S.right.count S.ordinaryDimension (op left).center).1 = V.cut*(N.scale : ℝ) ∧
        (mixedEquiv S.left.count S.right.count S.ordinaryDimension (op left).center).2.1 = 0) ∧
      Tendsto (fun n => mixedLeftOperationArguments C N V.cut (sequence (σ n))) atTop (𝓝 (op true).center) ∧
      Tendsto (fun n => mixedRightOperationArguments C N V.fieldRoom V.source V.cut (op true) (sequence (σ n)))
        atTop (𝓝 (op false).center) ∧
      Nonempty (LargeTerminalCallRoom V.source.call
        (fun n => mixedIntegerCompositeArguments C N V.fieldRoom V.cut (op true) (sequence (σ n)))) ∧
      IsOpen (mixedIntegerCompositeDomain C N V.fieldRoom V.source V.cut op) ∧
      AnalyticOnNhd ℝ (mixedLeftOperationArguments C N V.cut)
        (mixedIntegerCompositeDomain C N V.fieldRoom V.source V.cut op) ∧
      AnalyticOnNhd ℝ (mixedIntegerCompositeArguments C N V.fieldRoom V.cut (op true))
        (mixedIntegerCompositeDomain C N V.fieldRoom V.source V.cut op) ∧
      AnalyticOnNhd ℝ (mixedIntegerCompositeMiddle C N V.fieldRoom V.source V.cut (op true))
        (mixedIntegerCompositeDomain C N V.fieldRoom V.source V.cut op) ∧
      AnalyticOnNhd ℝ (mixedRightOperationArguments C N V.fieldRoom V.source V.cut (op true))
        (mixedIntegerCompositeDomain C N V.fieldRoom V.source V.cut op) ∧
      AnalyticOnNhd ℝ (mixedIntegerCompositeTransfer C N V.fieldRoom V.source V.cut op)
        (mixedIntegerCompositeDomain C N V.fieldRoom V.source V.cut op) ∧
      (∀ᶠ n in atTop, sequence (σ n) ∈ mixedIntegerCompositeDomain C N V.fieldRoom V.source V.cut op) ∧
      (∀ x ∈ mixedIntegerCompositeDomain C N V.fieldRoom V.source V.cut op,
        x ∈ mixedIntegerCommonDomain C V.fieldRoom N V.source V.cut ∧
        (∀ left : Bool, mixedStripOrdinaryArguments C N V.cut left x ∈ ball (op left).center (op left).radius) ∧
        mixedIntegerCompositeArguments C N V.fieldRoom V.cut (op true) x = mixedIntegerArguments C V.fieldRoom N V.cut x ∧
        mixedRightOperationArguments C N V.fieldRoom V.source V.cut (op true) x = mixedStripOrdinaryArguments C N V.cut false x ∧
        K.transfer x = mixedIntegerCompositeTransfer C N V.fieldRoom V.source V.cut op x) ∧
      ∀ word x, x ∈ mixedIntegerCompositeDomain C N V.fieldRoom V.source V.cut op →
        independentJet word (mixedIntegerCompositeTransfer C N V.fieldRoom V.source V.cut op) x =
          independentJet word K.transfer x

/-- The actual endpoint operations construct a full sequential formula
for the old transfer and EVERY old independent jet on one OPEN domain
containing the selected tail. The SAME source, cut and integer charge
retain their independent chamber for the NEW composed source arguments.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_integer_actual_full_composition (V : MixedIntegerActualCall C N sequence ξ)
    (whole : V.WholeMiddle) (endpoints : V.EndpointOperations) : V.FullComposition := by
  obtain ⟨σ,hσ,op,hop,hroom,htail⟩ := endpoints
  have hrealizes : MixedEndpointRealizes C N V.cut op := fun left => (hop left).2.2.2.1
  have hmiddle := fun x hx => (whole.2.2.2 x hx).2.2
  have hid := fun {x : Space a}
    (hx : x ∈ mixedIntegerCompositeDomain C N V.fieldRoom V.source V.cut op) =>
      mixed_integer_composition_domain_original C N V.fieldRoom V.source V.cut V.cut_positive
        op hrealizes hmiddle hx
  have hnewtail : ∀ᶠ n in atTop,
      sequence (σ n) ∈ mixedIntegerCompositeDomain C N V.fieldRoom V.source V.cut op := by
    filter_upwards [htail] with n hn
    exact mixed_integer_composition_domain_admitted C N V.fieldRoom V.source V.cut V.cut_positive
      op hrealizes hmiddle hn.1 hn.2
  have hargs : (fun n => mixedIntegerArguments C V.fieldRoom N V.cut (sequence (σ n))) =ᶠ[atTop]
      (fun n => mixedIntegerCompositeArguments C N V.fieldRoom V.cut (op true) (sequence (σ n))) :=
    hnewtail.mono fun n hn => (hid hn).2.2.1.symm
  have hleft : (fun n => mixedStripOrdinaryArguments C N V.cut true (sequence (σ n))) =ᶠ[atTop]
      (fun n => mixedLeftOperationArguments C N V.cut (sequence (σ n))) :=
    hnewtail.mono fun n hn =>
      (mixedLeftOperationArguments_original C N V.cut _ hn.1.1.1.1).symm
  have hright : (fun n => mixedStripOrdinaryArguments C N V.cut false (sequence (σ n))) =ᶠ[atTop]
      (fun n => mixedRightOperationArguments C N V.fieldRoom V.source V.cut (op true) (sequence (σ n))) :=
    hnewtail.mono fun n hn => (hid hn).2.2.2.1.symm
  obtain ⟨ha,hb,hc,hd,he⟩ := mixed_integer_composition_analytic C N V.fieldRoom V.source V.cut op
  refine ⟨σ,hσ,op,hrealizes,fun left => ⟨(hop left).1,(hop left).2.1⟩,
    (hop true).2.2.1.congr' hleft,(hop false).2.2.1.congr' hright,?_,
    mixedIntegerCompositeDomain_open C N V.fieldRoom V.source V.cut op,
    ha,hb,hc,hd,he,hnewtail,fun _ hx => hid hx,?_⟩
  · exact hroom.map fun room => mixedIntegerRoomOfEventuallyEq V.source _ _ hargs room
  · intro word x hx
    exact mixed_integer_composition_old_jets C N V.fieldRoom V.source V.cut V.cut_positive
      op hrealizes hmiddle word hx

end Hilbert16.RawPackets
