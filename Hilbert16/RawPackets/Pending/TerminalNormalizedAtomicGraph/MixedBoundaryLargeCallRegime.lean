import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliarySelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCallAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The literal normalized auxiliary coordinate certifies the source regime -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryLargeSource D limit)

namespace MixedBoundaryLargeSource

/-- Both actual source clocks diverge and their zero-ratio regime uses
the retained OLD-domain coordinate, without imposing ties on independent
source arguments. Source: 08-mixed.tex:41–65; 11-counting.tex:724–750,838–871. -/
theorem middle_large_regime (Q : MixedBoundaryLargeAuxiliary F)
    (cut : ∀ n, F.shift (sequence (F.index (Q.subsequence n))) < 1/2) :
    TerminalLargeClockRegime F.middleCall
      (fun n => F.middleAnchor (sequence (F.index (Q.subsequence n)))) := by
  let x := fun n => sequence (F.index (Q.subsequence n))
  let z := fun n => F.middleAnchor (x n)
  have hL (n : ℕ) := (F.middleCall_clocks (x n)).1
  have hW (n : ℕ) := (F.middleCall_clocks (x n)).2
  have hratio (n : ℕ) :
      F.middleCall.primitive.model.clock 1 (F.middleCall.arguments (z n)) /
        F.middleCall.primitive.model.clock 0 (F.middleCall.arguments (z n)) =
      (D.arguments (x n)).2.1/(D.arguments (x n)).1 := by
    rw [hL,hW]
    exact mixedReciprocalMiddle_ratio _ _ _ (cut n)
  have ratio : Tendsto
      (fun n => F.middleCall.primitive.model.clock 1 (F.middleCall.arguments (z n)) /
        F.middleCall.primitive.model.clock 0 (F.middleCall.arguments (z n))) atTop (𝓝 0) :=
    (F.ratio_limit.comp Q.strictMono.tendsto_atTop).congr'
      (Eventually.of_forall fun n => (hratio n).symm)
  change Tendsto (fun n => F.middleCall.primitive.model.clock 0 (F.middleCall.arguments (z n))) atTop atTop ∧
    Tendsto (fun n => F.middleCall.primitive.model.clock 1 (F.middleCall.arguments (z n))) atTop atTop ∧
    (false = false → Tendsto
      (fun n => F.middleCall.primitive.model.clock 1 (F.middleCall.arguments (z n)) /
        F.middleCall.primitive.model.clock 0 (F.middleCall.arguments (z n))) atTop (𝓝 0)) ∧ _ ∧ _
  refine ⟨?_,?_,fun _ => ratio,Or.inl ⟨0,ratio⟩,?_⟩
  · exact (F.middle_length_large.comp Q.strictMono.tendsto_atTop).congr'
      (Eventually.of_forall fun n => (hL n).symm)
  · exact (F.middle_second_large.comp Q.strictMono.tendsto_atTop).congr'
      (Eventually.of_forall fun n => (hW n).symm)
  · intro _
    refine ⟨(((0 : Fin 1).natAdd a).castAdd
      (1+(1+(D.spec.left.count+(D.spec.right.count+(1+D.spec.ordinaryDimension)))))),?_⟩
    intro n
    have actual : D.largeAuxiliaryGraph.branch (x n) 0 =
        max (D.arguments (x n)).1 (D.arguments (x n)).2.1 /
          min (D.arguments (x n)).1 (D.arguments (x n)).2.1 := by
      simpa only [MixedBoundaryLargeAuxiliary.anchors,Fin.append_right] using (Q.actual n).2.1
    exact (F.middleAnchor_auxiliary _).trans
      (actual.trans ((mixedReciprocalMiddle_max_min _ _ _ (cut n)).symm.trans
        (congrArg₂ (fun L W : ℝ => max L W/min L W) (hL n).symm (hW n).symm)))

end MixedBoundaryLargeSource
end Hilbert16.RawPackets
