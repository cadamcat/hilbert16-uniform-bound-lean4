import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Actual undamped large-call regimes with their auxiliary coordinate -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}

/-- The new source's slope is the actual limiting ratio. The actual
max/min coordinate remains an independent ambient coordinate in the
unbalanced case, with its original regular graph tie.
Source: 08-mixed.tex:41–65; 11-counting.tex:724–750,838–871. -/
theorem mixed_undamped_middle_large_regime (U : MixedUndampedPreparedSource C V limit r rates)
    (Q : MixedAuxiliaryRegimeSelection C (sequence ∘ V.subsequence))
    (cut : ∀ n, mixedReciprocalCut U.cut (C.layout (sequence (V.subsequence (Q.subsequence n)))).1
      (C.layout (sequence (V.subsequence (Q.subsequence n)))).2.1 < 1/2) :
    TerminalLargeClockRegime U.middleCall
      (fun n => mixedUndampedMiddleAnchor C U.cut Q.swapped (sequence (V.subsequence (Q.subsequence n)))) := by
  let x := fun n => sequence (V.subsequence (Q.subsequence n))
  let z := fun n => mixedUndampedMiddleAnchor C U.cut Q.swapped (x n)
  have hL (n : ℕ) := (U.middleCall_clocks Q.swapped (x n)).1
  have hW (n : ℕ) := (U.middleCall_clocks Q.swapped (x n)).2
  have hratio (n : ℕ) :
      U.middleCall.primitive.model.clock 1 (U.middleCall.arguments (z n)) /
        U.middleCall.primitive.model.clock 0 (U.middleCall.arguments (z n)) =
      (C.layout (x n)).2.1/(C.layout (x n)).1 := by
    rw [hL,hW]
    exact mixedReciprocalMiddle_ratio _ _ _ (cut n)
  have ratio : Tendsto
      (fun n => U.middleCall.primitive.model.clock 1 (U.middleCall.arguments (z n)) /
        U.middleCall.primitive.model.clock 0 (U.middleCall.arguments (z n))) atTop (𝓝 r) :=
    (U.ratio_limit.comp Q.strictMono.tendsto_atTop).congr'
      (Eventually.of_forall fun n => (hratio n).symm)
  change Tendsto (fun n => U.middleCall.primitive.model.clock 0 (U.middleCall.arguments (z n))) atTop atTop ∧
    Tendsto (fun n => U.middleCall.primitive.model.clock 1 (U.middleCall.arguments (z n))) atTop atTop ∧
    (false = false → Tendsto
      (fun n => U.middleCall.primitive.model.clock 1 (U.middleCall.arguments (z n)) /
        U.middleCall.primitive.model.clock 0 (U.middleCall.arguments (z n))) atTop (𝓝 r)) ∧ _ ∧ _
  refine ⟨?_,?_,fun _ => ratio,Or.inl ⟨r,ratio⟩,?_⟩
  · exact (U.middle_length_large.comp Q.strictMono.tendsto_atTop).congr'
      (Eventually.of_forall fun n => (hL n).symm)
  · exact (U.middle_second_large.comp Q.strictMono.tendsto_atTop).congr'
      (Eventually.of_forall fun n => (hW n).symm)
  · intro unbalanced
    have unbalanced' :
        Tendsto (fun n => (C.layout (x n)).2.1/(C.layout (x n)).1) atTop (𝓝 0) ∨
        Tendsto (fun n => (C.layout (x n)).2.1/(C.layout (x n)).1) atTop atTop :=
      unbalanced.imp (fun h => h.congr' (Eventually.of_forall hratio))
        (fun h => h.congr' (Eventually.of_forall hratio))
    rcases Q.regime with ⟨s,hs,hr⟩ | ⟨_,actual,_⟩
    · rcases unbalanced' with hz | hi
      · exact (hs.ne' (tendsto_nhds_unique hr hz)).elim
      · exact (not_tendsto_atTop_of_tendsto_nhds hr hi).elim
    · refine ⟨(((0 : Fin 1).natAdd a).castAdd
        (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))),?_⟩
      intro n
      exact (mixedUndampedMiddleAnchor_auxiliary C U.cut Q.swapped _).trans
        ((actual n).trans ((mixedReciprocalMiddle_max_min _ _ _ (cut n)).symm.trans
          (congrArg₂ (fun L W : ℝ => max L W/min L W) (hL n).symm (hW n).symm)))

end Hilbert16.RawPackets
