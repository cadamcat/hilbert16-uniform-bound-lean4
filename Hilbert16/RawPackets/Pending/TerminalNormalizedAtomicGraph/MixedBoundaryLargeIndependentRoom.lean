import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliarySelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCallAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCallRegime
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedConeMargins
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeCone
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The same shifted source has an independent large-call chamber -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryLargeSource D limit)

namespace MixedBoundaryLargeSource

/-- Four affine clock faces and an ordinary ball test the source's FULL
independent arguments. All margins are fixed and eventually positive.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871. -/
theorem middle_independent_room (Q : MixedBoundaryLargeAuxiliary F)
    (cone : MixedUndampedSlopeCone F.source)
    (cut : ∀ n, F.shift (sequence (F.index (Q.subsequence n))) < 1/2)
    (ξ : MixedPoint D.spec) (ε : ℝ) (hε : 0 < ε)
    (converges : Tendsto (fun n => F.source.primitive.model.withoutClocks
      (F.arguments (sequence (F.index (Q.subsequence n))))) atTop (𝓝 ξ))
    (ball : ∀ y : MixedPoint D.spec, ‖F.source.primitive.model.withoutClocks y-ξ‖ < ε →
      0 < ((mixedEquiv _ _ _) y).1 → 0 < ((mixedEquiv _ _ _) y).2.1 →
      cone.lower < ((mixedEquiv _ _ _) y).2.1/((mixedEquiv _ _ _) y).1 →
      ((mixedEquiv _ _ _) y).2.1/((mixedEquiv _ _ _) y).1 < cone.upper →
      y ∈ F.source.room.kernel.domain) :
    Nonempty (LargeTerminalCallRoom F.middleCall
      (fun n => F.middleAnchor (sequence (F.index (Q.subsequence n))))) := by
  let x := fun n => sequence (F.index (Q.subsequence n))
  let z := fun n => F.middleAnchor (x n)
  let L := fun n => F.middleCall.primitive.model.clock 0 (F.middleCall.arguments (z n))
  let W := fun n => F.middleCall.primitive.model.clock 1 (F.middleCall.arguments (z n))
  have hl (n : ℕ) := (F.middleCall_clocks (x n)).1
  have hw (n : ℕ) := (F.middleCall_clocks (x n)).2
  have largeL : Tendsto L atTop atTop :=
    (F.middle_length_large.comp Q.strictMono.tendsto_atTop).congr'
      (Eventually.of_forall fun n => (hl n).symm)
  have largeW : Tendsto W atTop atTop :=
    (F.middle_second_large.comp Q.strictMono.tendsto_atTop).congr'
      (Eventually.of_forall fun n => (hw n).symm)
  have positive (n : ℕ) : 0 < L n := by
    rw [show L n = _ from hl n]
    have ht : mixedReciprocalCut F.cut (D.arguments (x n)).1 (D.arguments (x n)).2.1 < 1/2 := cut n
    exact mul_pos (D.arguments_positive (Q.admitted n)).1 (by linarith only [ht])
  have ratio : Tendsto (fun n => W n/L n) atTop (𝓝 0) := by
    apply (F.ratio_limit.comp Q.strictMono.tendsto_atTop).congr'
    apply Eventually.of_forall
    intro n
    exact (mixedReciprocalMiddle_ratio _ _ _ (cut n)).symm.trans
      (congrArg₂ (fun W L : ℝ => W/L) (hw n).symm (hl n).symm)
  obtain ⟨lower,upper⟩ := cone.affine_margins L W positive largeL largeW ratio
  refine ⟨{ ordinaryLimit := ξ
            radius := ε
            radius_positive := hε
            ordinary_converges := ?_
            constraintCount := 4
            coefficient := ![![(1 : ℝ),0],![0,1],![-cone.lower,1],![cone.upper,-1]]
            lower := fun _ => 0
            admitted := ?_
            margin := ?_
            regime := F.middle_large_regime Q cut }⟩
  · exact converges.congr' (Eventually.of_forall fun n =>
      congrArg F.source.primitive.model.withoutClocks (F.middleCall_arguments _).symm)
  · intro y hy hc
    have clock0 : F.middleCall.primitive.model.clock 0 y =
        ((mixedEquiv D.spec.left.count D.spec.right.count D.spec.ordinaryDimension) y).1 := rfl
    have clock1 : F.middleCall.primitive.model.clock 1 y =
        ((mixedEquiv D.spec.left.count D.spec.right.count D.spec.ordinaryDimension) y).2.1 := rfl
    have h0 : 0 < ((mixedEquiv _ _ _) y).1 := by simpa [Fin.sum_univ_two,clock0,clock1] using hc 0
    have h1 : 0 < ((mixedEquiv _ _ _) y).2.1 := by simpa [Fin.sum_univ_two,clock0,clock1] using hc 1
    have h2 : 0 < -cone.lower*((mixedEquiv _ _ _) y).1+((mixedEquiv _ _ _) y).2.1 := by
      simpa [Fin.sum_univ_two,clock0,clock1] using hc 2
    have h3 : 0 < cone.upper*((mixedEquiv _ _ _) y).1-((mixedEquiv _ _ _) y).2.1 := by
      simpa [Fin.sum_univ_two,sub_eq_add_neg,clock0,clock1] using hc 3
    exact ball y hy h0 h1 ((lt_div_iff₀ h0).mpr (by linarith only [h2]))
      ((div_lt_iff₀ h0).mpr (by linarith only [h3]))
  · intro i
    refine ⟨1,zero_lt_one,?_⟩
    fin_cases i
    · simpa [Fin.sum_univ_two,L] using largeL.eventually_ge_atTop 1
    · simpa [Fin.sum_univ_two,W] using largeW.eventually_ge_atTop 1
    · simpa [Fin.sum_univ_two,L,W] using lower.eventually_ge_atTop 1
    · simpa [Fin.sum_univ_two,L,W,sub_eq_add_neg] using upper.eventually_ge_atTop 1


end MixedBoundaryLargeSource
end Hilbert16.RawPackets
