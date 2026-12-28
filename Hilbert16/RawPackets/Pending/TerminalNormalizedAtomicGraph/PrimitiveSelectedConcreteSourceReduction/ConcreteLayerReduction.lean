import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerGraphRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerOrdinaryComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteLayerComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteLayerLibrary
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Complete divergent layer reductions from the original independent inputs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- Original admitted layer arguments with a divergent clock construct
one finite regular graph, every requested old independent jet, and the
same actual normalized source library and independent chamber. The residual
clock is retained as a divergent graph coordinate.
Source: 07-regular.tex:68–81; 10-terminal.tex:846–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem layer_large_clock_forwardPlan_source_reduction {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (working : (PrimitiveCertificate.layer S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 1 ∧
      (∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) := by
  obtain ⟨σ, hσ, η, W, V, F, Q, v, A, op, B, hQ, hA, hop, ⟨room⟩, hB, hopen, htail, hid⟩ :=
    layer_large_clock_forward_ordinary_composition C working sequence admitted large
  let identities := fun x (hx : x ∈ layerRectifiedOrdinaryDomain C F Q v A op B) =>
    And.intro (hid x hx).1 (And.intro (hid x hx).2.2.1 (hid x hx).2.2.2)
  let rewriting := layerRectifiedKernelRewriting C F Q v A hA op B identities words
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  have hbase (n : ℕ) : sequence (σ (n + N)) ∈ layerRectifiedOrdinaryDomain C F Q v A op B :=
    hN (n + N) (by omega)
  let z : ℕ → Space (a + rewriting.extra) := fun n =>
    Fin.append (sequence (σ (n + N))) (rewriting.graph.branch (sequence (σ (n + N))))
  have harg (n : ℕ) : (layerRectifiedGraphCall (a := a) Q).arguments (z n) =
      layerRectifiedArguments C F v A (sequence (σ (n + N))) := by
    change (layerRectifiedGraphCall Q).arguments (Fin.append (sequence (σ (n + N)))
      (terminalExplicitBranch (layerRectifiedSourceExpressions C v A (op true))
        (sequence (σ (n + N))))) = _
    rw [layerRectifiedGraphCall_arguments, layerRectifiedSourceExpressions_eval C F]
    exact (hid _ (hbase n)).1
  have hclock : Tendsto (fun n => layerRectifiedArguments C F v A (sequence (σ n))
      (0 : Fin (LayerRectifiedArity S))) atTop atTop := room.regime
  let k : Fin (a + rewriting.extra) := (0 : Fin (LayerRectifiedArity S)).natAdd a
  have hcoord (n : ℕ) : z n k =
      layerRectifiedArguments C F v A (sequence (σ (n + N))) 0 := by
    change (layerRectifiedGraphCall Q).arguments (z n) (0 : Fin (LayerRectifiedArity S)) = _
    exact congrFun (harg n) (0 : Fin (LayerRectifiedArity S))
  have hdiv : Tendsto (fun n => |z n k|) atTop atTop :=
    (tendsto_abs_atTop_atTop.comp (hclock.comp (tendsto_add_atTop_nat N))).congr'
      (Eventually.of_forall fun n => congrArg abs (hcoord n).symm)
  let reduction : KernelBoundaryReduction K words sequence := {
    subsequence := fun n => σ (n + N)
    strictMono := fun i j hij => hσ (Nat.add_lt_add_right hij N)
    rewriting := rewriting
    admissible := hbase
    alternative := Or.inr ⟨{ coordinate := k, diverges := hdiv }⟩ }
  let graphRoom := layerRectifiedGraphCallRoom Q z
    (fun n => layerRectifiedArguments C F v A (sequence (σ n))) room
    (fun n => n + N) (tendsto_add_atTop_nat N) harg
  refine ⟨reduction, rfl, ?_, ?_⟩
  · intro j
    exact hQ
  · intro j
    change Nonempty (TerminalCallSequenceRegime (layerRectifiedGraphCall Q) z)
    exact ⟨.large graphRoom⟩

/-- Project the concrete plans on the same selected library. -/
theorem layer_large_clock_concretePlan_source_reduction {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (working : (PrimitiveCertificate.layer S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 1 ∧
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) := by
  obtain ⟨R, count, forward, regimes⟩ :=
    layer_large_clock_forwardPlan_source_reduction C working sequence admitted large words
  exact ⟨R, count, fun j => (forward j).concretePlans, regimes⟩

#print axioms layer_large_clock_forwardPlan_source_reduction

end Hilbert16.RawPackets
