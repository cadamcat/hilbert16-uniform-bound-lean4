import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedConeMargins
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleRegime
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeCone
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Four affine faces give the actual independent undamped call room -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}

/-- The full independent cone and ordinary ball have fixed positive
margins along the same actual anchors. Positivity, slope faces and
ordinary arguments are tested independently of every graph equation.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_undamped_middle_independent_call_room
    (U : MixedUndampedPreparedSource C V limit r rates)
    (Q : MixedAuxiliaryRegimeSelection C (sequence ∘ V.subsequence))
    (D : MixedUndampedSlopeCone U.source)
    (cut : ∀ n, mixedReciprocalCut U.cut (C.layout (sequence (V.subsequence (Q.subsequence n)))).1
      (C.layout (sequence (V.subsequence (Q.subsequence n)))).2.1 < 1/2)
    (ξ : MixedPoint S) (ε : ℝ) (hε : 0 < ε)
    (converges : Tendsto (fun n => U.source.primitive.model.withoutClocks
      (mixedUndampedMiddleArguments (S := S) C U.cut (sequence (V.subsequence (Q.subsequence n))))) atTop (𝓝 ξ))
    (ball : ∀ y : MixedPoint S, ‖U.source.primitive.model.withoutClocks y-ξ‖ < ε →
      0 < ((mixedEquiv _ _ _) y).1 → 0 < ((mixedEquiv _ _ _) y).2.1 →
      D.lower < ((mixedEquiv _ _ _) y).2.1/((mixedEquiv _ _ _) y).1 →
      ((mixedEquiv _ _ _) y).2.1/((mixedEquiv _ _ _) y).1 < D.upper →
      y ∈ U.source.room.kernel.domain) :
    Nonempty (LargeTerminalCallRoom U.middleCall
      (fun n => mixedUndampedMiddleAnchor C U.cut Q.swapped (sequence (V.subsequence (Q.subsequence n))))) := by
  let x := fun n => sequence (V.subsequence (Q.subsequence n))
  let z := fun n => mixedUndampedMiddleAnchor C U.cut Q.swapped (x n)
  let L := fun n => U.middleCall.primitive.model.clock 0 (U.middleCall.arguments (z n))
  let W := fun n => U.middleCall.primitive.model.clock 1 (U.middleCall.arguments (z n))
  have hl (n : ℕ) := (U.middleCall_clocks Q.swapped (x n)).1
  have hw (n : ℕ) := (U.middleCall_clocks Q.swapped (x n)).2
  have largeL : Tendsto L atTop atTop :=
    (U.middle_length_large.comp Q.strictMono.tendsto_atTop).congr'
      (Eventually.of_forall fun n => (hl n).symm)
  have largeW : Tendsto W atTop atTop :=
    (U.middle_second_large.comp Q.strictMono.tendsto_atTop).congr'
      (Eventually.of_forall fun n => (hw n).symm)
  have positive (n : ℕ) : 0 < L n := by
    rw [show L n = _ from hl n]
    exact mul_pos ((C.admitted _).mp (Q.admitted n)).1 (by linarith only [cut n])
  have ratio : Tendsto (fun n => W n/L n) atTop (𝓝 r) := by
    apply (U.ratio_limit.comp Q.strictMono.tendsto_atTop).congr'
    apply Eventually.of_forall
    intro n
    exact (mixedReciprocalMiddle_ratio _ _ _ (cut n)).symm.trans
      (congrArg₂ (fun W L : ℝ => W/L) (hw n).symm (hl n).symm)
  obtain ⟨lower,upper⟩ := D.affine_margins L W positive largeL largeW ratio
  refine ⟨{ ordinaryLimit := ξ
            radius := ε
            radius_positive := hε
            ordinary_converges := ?_
            constraintCount := 4
            coefficient := ![![(1 : ℝ),0],![0,1],![-D.lower,1],![D.upper,-1]]
            lower := fun _ => 0
            admitted := ?_
            margin := ?_
            regime := mixed_undamped_middle_large_regime U Q cut }⟩
  · exact converges.congr' (Eventually.of_forall fun n =>
      congrArg U.source.primitive.model.withoutClocks (U.middleCall_arguments Q.swapped _).symm)
  · intro y hy hc
    have clock0 : U.middleCall.primitive.model.clock 0 y =
        ((mixedEquiv S.left.count S.right.count S.ordinaryDimension) y).1 := rfl
    have clock1 : U.middleCall.primitive.model.clock 1 y =
        ((mixedEquiv S.left.count S.right.count S.ordinaryDimension) y).2.1 := rfl
    have h0 : 0 < ((mixedEquiv _ _ _) y).1 := by simpa [Fin.sum_univ_two,clock0,clock1] using hc 0
    have h1 : 0 < ((mixedEquiv _ _ _) y).2.1 := by simpa [Fin.sum_univ_two,clock0,clock1] using hc 1
    have h2 : 0 < -D.lower*((mixedEquiv _ _ _) y).1+((mixedEquiv _ _ _) y).2.1 := by
      simpa [Fin.sum_univ_two,clock0,clock1] using hc 2
    have h3 : 0 < D.upper*((mixedEquiv _ _ _) y).1-((mixedEquiv _ _ _) y).2.1 := by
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

end Hilbert16.RawPackets
