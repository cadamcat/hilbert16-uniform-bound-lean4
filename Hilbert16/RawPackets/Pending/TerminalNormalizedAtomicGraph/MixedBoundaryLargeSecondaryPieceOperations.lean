import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryPieceClocks
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Four ordinary secondary flow operations on one common subsequence -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

/-- One compact choice supplies all four finite incoming tuples and
whole reference trajectories. The resulting operations have independent
doubled analytic balls and contain every selected actual argument.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789. -/
theorem MixedBoundaryLargeSecondaryCallData.piece_operations {T : MixedBoundaryLargeEndpointData F}
    (B : MixedBoundaryLargeSecondaryCallData T) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ F : (Bool × Bool) → MixedFiniteFlowOperation D.referenceCertificate,
      (∀ i, Tendsto (fun n => T.secondaryPieceArguments B.cutData.cut
        (B.subsequence (σ n)) i.1 i.2) atTop (𝓝 (F i).operation.center)) ∧
      ∀ n i, T.secondaryPieceArguments B.cutData.cut (B.subsequence (σ n)) i.1 i.2 ∈
        ball (F i).operation.center (F i).operation.radius := by
  obtain ⟨M,N,hbox⟩ := B.piece_box
  let point := fun n (i : Bool × Bool) => T.secondaryPieceArguments B.cutData.cut (B.subsequence n) i.1 i.2
  let compactPoint := D.referenceCertificate.layout.symm '' mixedFiniteParameterBox D.spec M N C.amplitude T.bound C.parameterSlack
  have hB : IsCompact compactPoint :=
    (mixedFiniteParameterBox_compact D.spec M N C.amplitude T.bound C.parameterSlack).image D.referenceCertificate.layout.symm.continuous
  let box : Set ((Bool × Bool) → MixedPoint D.spec) := Set.pi univ (fun _ => compactPoint)
  have hc : IsCompact box := isCompact_univ_pi fun _ => hB
  have inside (n : ℕ) : point n ∈ box := by
    intro i _
    exact ⟨D.referenceCertificate.layout (point n i),hbox n i.1 i.2,D.referenceCertificate.layout.symm_apply_apply _⟩
  obtain ⟨ξ,hξ,σ,hσ,hconv⟩ := hc.tendsto_subseq inside
  have conv (i : Bool × Bool) : Tendsto (fun n => point (σ n) i) atTop (𝓝 (ξ i)) :=
    tendsto_pi_nhds.mp hconv i
  have make (i : Bool × Bool) : ∃ F : MixedFiniteFlowOperation D.referenceCertificate, F.operation.center = ξ i := by
    let z := fun n => T.secondaryPieceState B.cutData.cut (B.subsequence (σ n)) i.1 i.2
    apply mixed_finite_extended_flow_operation D.referenceCertificate M N C.amplitude T.bound C.parameterSlack T.bound
      C.amplitude_small C.parameterSlack_small T.bound_positive.le T.bound_small
      (fun n => point (σ n) i) (ξ i) (conv i) (fun n => hbox (σ n) i.1 i.2)
      z (fun n => T.secondaryPiece_initial B.cutData.cut (B.subsequence (σ n)) i.1 i.2)
    · intro n t ht
      exact (T.secondaryPiece_path B.cutData.cut B.cutData.positive.le
        (B.subsequence (σ n)) i.1 i.2 (B.tail (σ n) i.1).1.le t ht).2.1
    · intro n t ht
      exact (T.secondaryPiece_path B.cutData.cut B.cutData.positive.le
        (B.subsequence (σ n)) i.1 i.2 (B.tail (σ n) i.1).1.le t ht).1
  choose F hF using make
  have hevent : ∀ᶠ n in atTop, ∀ i,
      point (σ n) i ∈ ball (F i).operation.center (F i).operation.radius := by
    apply eventually_all.mpr
    intro i
    rw [hF i]
    exact (conv i).eventually (ball_mem_nhds _ (F i).operation.radius_positive)
  obtain ⟨start,hstart⟩ := eventually_atTop.mp hevent
  refine ⟨fun n => σ (n+start),fun _ _ h => hσ (Nat.add_lt_add_right h start),F,?_,?_⟩
  · intro i
    rw [hF i]
    exact (conv i).comp (tendsto_add_atTop_nat start)
  · intro n i
    exact hstart (n+start) (by omega) i

end Hilbert16.RawPackets
