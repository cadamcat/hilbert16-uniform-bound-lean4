import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryPieceClocks
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryPieces
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Four ordinary secondary flow operations on one common subsequence -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates}

/-- One compact choice supplies all four finite incoming tuples and
whole reference trajectories. The resulting operations have independent
doubled analytic balls and contain every selected actual argument.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789. -/
theorem MixedZeroSlopeSecondaryCallData.piece_operations {D : MixedZeroSlopeEndpointData U}
    (T : MixedZeroSlopeSecondaryCallData D) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ F : (Bool × Bool) → MixedFiniteFlowOperation C,
      (∀ i, Tendsto (fun n => D.secondaryPieceArguments T.cutData.cut
        (T.subsequence (σ n)) i.1 i.2) atTop (𝓝 (F i).operation.center)) ∧
      ∀ n i, D.secondaryPieceArguments T.cutData.cut (T.subsequence (σ n)) i.1 i.2 ∈
        ball (F i).operation.center (F i).operation.radius := by
  obtain ⟨M,N,hbox⟩ := T.piece_box
  let point := fun n (i : Bool × Bool) => D.secondaryPieceArguments T.cutData.cut (T.subsequence n) i.1 i.2
  let B := C.layout.symm '' mixedFiniteParameterBox S M N C.amplitude D.bound C.parameterSlack
  have hB : IsCompact B :=
    (mixedFiniteParameterBox_compact S M N C.amplitude D.bound C.parameterSlack).image C.layout.symm.continuous
  let box : Set ((Bool × Bool) → Space a) := Set.pi univ (fun _ => B)
  have hc : IsCompact box := isCompact_univ_pi fun _ => hB
  have inside (n : ℕ) : point n ∈ box := by
    intro i _
    exact ⟨C.layout (point n i),hbox n i.1 i.2,C.layout.symm_apply_apply _⟩
  obtain ⟨ξ,hξ,σ,hσ,hconv⟩ := hc.tendsto_subseq inside
  have conv (i : Bool × Bool) : Tendsto (fun n => point (σ n) i) atTop (𝓝 (ξ i)) :=
    tendsto_pi_nhds.mp hconv i
  have make (i : Bool × Bool) : ∃ F : MixedFiniteFlowOperation C, F.operation.center = ξ i := by
    let z := fun n => D.secondaryPieceState T.cutData.cut (T.subsequence (σ n)) i.1 i.2
    apply mixed_finite_extended_flow_operation C M N C.amplitude D.bound C.parameterSlack D.bound
      C.amplitude_small C.parameterSlack_small D.bound_positive.le D.bound_small
      (fun n => point (σ n) i) (ξ i) (conv i) (fun n => hbox (σ n) i.1 i.2)
      z (fun n => D.secondaryPiece_initial T.cutData.cut (T.subsequence (σ n)) i.1 i.2)
    · intro n t ht
      exact (D.secondaryPiece_path T.cutData.cut T.cutData.positive.le
        (T.subsequence (σ n)) i.1 i.2 (T.tail (σ n) i.1).1.le t ht).2.1
    · intro n t ht
      exact (D.secondaryPiece_path T.cutData.cut T.cutData.positive.le
        (T.subsequence (σ n)) i.1 i.2 (T.tail (σ n) i.1).1.le t ht).1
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
