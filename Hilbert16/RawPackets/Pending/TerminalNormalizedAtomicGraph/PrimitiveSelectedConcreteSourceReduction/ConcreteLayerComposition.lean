import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseComplexFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseEndpointOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerEndpointOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerOrdinaryComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedReconstruction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerSourceEndpointLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerSourceRoomTransport
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteLayerLibrary
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteLayerTransfer
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Original large layer inputs construct three ordinary endpoint operations -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- The original layer family constructs its source-backed full transfer
using only the same normalized middle kernel and three bounded ordinary
operations. All actual operation arguments converge to their centers;
the transfer and argument identities hold on one open old domain.
Source: 07-regular.tex:68–81; 10-terminal.tex:846–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem layer_large_clock_forward_ordinary_composition {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (working : (PrimitiveCertificate.layer S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ (η : Space S.ordinaryDimension)
        (W : Set (ComplexSpace (S.ordinaryDimension + 3)))
        (V : ComplexSpace (S.ordinaryDimension + 3) → ℂ)
        (R : LayerRectifiedFieldRoom S η W V) (Q : LayerRectifiedSource R) (v A : ℝ)
        (op : Bool → BoundedAnalyticOperation
          (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))
        (B : BoundedAnalyticOperation (S.ordinaryDimension + 2)),
        PrimitiveLibraryForwardPlanSources Q.library ∧
        0 < A ∧
        (∀ left : Bool,
          (layerEquiv S.left.count S.right.count S.ordinaryDimension (op left).center).1 = 0 ∧
          Tendsto (fun n => layerStripOrdinaryArguments C A left (sequence (σ n)))
            atTop (𝓝 (op left).center) ∧
          ∀ x ∈ K.domain, A ≤ (C.layout x).1 →
            layerStripOrdinaryArguments C A left x ∈ ball (op left).center (op left).radius →
            (op left).value (layerStripOrdinaryArguments C A left x) =
              K.solution x (layerStripTime A left (C.layout x).1⁻¹ 1)) ∧
        Nonempty (LargeTerminalCallRoom Q.call
          (fun n => layerRectifiedArguments C R v A (sequence (σ n)))) ∧
        Tendsto (fun n => layerRectifiedEndpointArguments C R Q v A (sequence (σ n)))
          atTop (𝓝 B.center) ∧
        IsOpen (layerRectifiedOrdinaryDomain C R Q v A op B) ∧
        (∀ᶠ n in atTop, sequence (σ n) ∈ layerRectifiedOrdinaryDomain C R Q v A op B) ∧
        ∀ x ∈ layerRectifiedOrdinaryDomain C R Q v A op B,
          layerRectifiedCompositeArguments C R v A (op true) x = layerRectifiedArguments C R v A x ∧
          layerRectifiedOrdinaryMiddle C R Q v A (op true) B x =
            B.value (layerRectifiedEndpointArguments C R Q v A x) ∧
          layerStripStateArguments C A false x
            (layerRectifiedOrdinaryMiddle C R Q v A (op true) B x) =
              layerStripOrdinaryArguments C A false x ∧
          K.transfer x = layerRectifiedOrdinaryTransfer C R Q v A op B x := by
  obtain ⟨σ, hσ, η, v, A, U, ε, Φ, W, V, d, hη, hU, hbase, hε, hΦ, hinit, hode,
    hW, hline, hV, hreal, hd, hVB, hVD, R, Q, hQ, hA, hmargin, hprofiles, hclock, hparam,
    w, hw, hinput, ⟨room⟩, ⟨op, hop, hopen, htail, hfull⟩,
    hcommonOpen, hanalytic, hcommon, hidentity⟩ :=
    layer_large_clock_forward_full_transfer C working sequence admitted large
  obtain ⟨τ, hτ, B, hcenter, hB, hlimit⟩ := layer_rectified_source_endpoint_operation R Q v
    hU hε hΦ hreal (fun n => layerRectifiedArguments C R v A (sequence (σ n)))
    (fun n => layerRectifiedParameter (C.layout (sequence (σ n))).2.2.2.2
      (A / (C.layout (sequence (σ n))).1))
    (hcommon.mono fun _ hn => hn.2) hparam
  refine ⟨σ ∘ τ, hσ.comp hτ, η, W, V, R, Q, v, A, op, B, hQ, hA, ?_,
    ⟨layerRectifiedCallRoomSubsequence Q _ room τ hτ.tendsto_atTop⟩, hlimit,
    layerRectifiedOrdinaryDomain_open C R Q v A hA op B, ?_, ?_⟩
  · intro left
    exact ⟨(hop left).1, (hop left).2.1.comp hτ.tendsto_atTop, (hop left).2.2.1⟩
  · filter_upwards [hτ.tendsto_atTop.eventually htail,
      hlimit.eventually (ball_mem_nhds _ B.radius_positive)] with n hn hb
    exact ⟨hn, hb⟩
  · intro x hx
    have hc := hx.1.1.1
    have hAq : A ≤ (C.layout x).1 := (show A ≤ 2 * A by linarith).trans hc.1.2.le
    exact layer_rectified_ordinary_composition C R Q v A op B Φ hB x hc.1.1
      ((hop true).2.2.1 x hc.1.1 hAq hx.1.1.2)
      ((hop false).2.2.1 x hc.1.1 hAq hx.1.2.2) (hidentity x hc).2

/-- Project the concrete plans on the same selected library. -/
theorem layer_large_clock_concrete_ordinary_composition {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (working : (PrimitiveCertificate.layer S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ (η : Space S.ordinaryDimension)
        (W : Set (ComplexSpace (S.ordinaryDimension + 3)))
        (V : ComplexSpace (S.ordinaryDimension + 3) → ℂ)
        (R : LayerRectifiedFieldRoom S η W V) (Q : LayerRectifiedSource R) (v A : ℝ)
        (op : Bool → BoundedAnalyticOperation
          (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))
        (B : BoundedAnalyticOperation (S.ordinaryDimension + 2)),
        PrimitiveLibraryConcretePlanSources Q.library ∧
        0 < A ∧
        (∀ left : Bool,
          (layerEquiv S.left.count S.right.count S.ordinaryDimension (op left).center).1 = 0 ∧
          Tendsto (fun n => layerStripOrdinaryArguments C A left (sequence (σ n)))
            atTop (𝓝 (op left).center) ∧
          ∀ x ∈ K.domain, A ≤ (C.layout x).1 →
            layerStripOrdinaryArguments C A left x ∈ ball (op left).center (op left).radius →
            (op left).value (layerStripOrdinaryArguments C A left x) =
              K.solution x (layerStripTime A left (C.layout x).1⁻¹ 1)) ∧
        Nonempty (LargeTerminalCallRoom Q.call
          (fun n => layerRectifiedArguments C R v A (sequence (σ n)))) ∧
        Tendsto (fun n => layerRectifiedEndpointArguments C R Q v A (sequence (σ n)))
          atTop (𝓝 B.center) ∧
        IsOpen (layerRectifiedOrdinaryDomain C R Q v A op B) ∧
        (∀ᶠ n in atTop, sequence (σ n) ∈ layerRectifiedOrdinaryDomain C R Q v A op B) ∧
        ∀ x ∈ layerRectifiedOrdinaryDomain C R Q v A op B,
          layerRectifiedCompositeArguments C R v A (op true) x = layerRectifiedArguments C R v A x ∧
          layerRectifiedOrdinaryMiddle C R Q v A (op true) B x =
            B.value (layerRectifiedEndpointArguments C R Q v A x) ∧
          layerStripStateArguments C A false x
            (layerRectifiedOrdinaryMiddle C R Q v A (op true) B x) =
              layerStripOrdinaryArguments C A false x ∧
          K.transfer x = layerRectifiedOrdinaryTransfer C R Q v A op B x := by
  obtain ⟨σ, hσ, η, W, V, R, Q, v, A, op, B, forward, remainder⟩ :=
    layer_large_clock_forward_ordinary_composition C working sequence admitted large
  exact ⟨σ, hσ, η, W, V, R, Q, v, A, op, B, forward.concretePlans, remainder⟩

#print axioms layer_large_clock_forward_ordinary_composition

end Hilbert16.RawPackets
