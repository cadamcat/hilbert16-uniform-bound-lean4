import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Large mixed middle regimes with an actual auxiliary coordinate -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {limit : Space a}

/-- The common positive middle factor preserves both ratios. The
unbalanced ratio is an actual ambient coordinate of the same regular
auxiliary graph, rather than a substituted independent argument.
Source: 08-mixed.tex:41–65; 11-counting.tex:724–750,838–871. -/
theorem mixed_damped_middle_large_regime (V : MixedDampedPreparedSource C sequence limit)
    (Q : MixedAuxiliaryRegimeSelection C sequence)
    (cut : ∀ n, mixedReciprocalCut V.cut (C.layout (sequence (Q.subsequence n))).1
      (C.layout (sequence (Q.subsequence n))).2.1 < 1/2) :
    TerminalLargeClockRegime V.middleCall
      (fun n => mixedDampedMiddleAnchor C V.cut Q.swapped (sequence (Q.subsequence n))) := by
  let z := fun n => mixedDampedMiddleAnchor C V.cut Q.swapped (sequence (Q.subsequence n))
  have hL (n : ℕ) := (V.middleCall_clocks Q.swapped (sequence (Q.subsequence n))).1
  have hW (n : ℕ) := (V.middleCall_clocks Q.swapped (sequence (Q.subsequence n))).2
  have hratio (n : ℕ) :
      V.middleCall.primitive.model.clock 1 (V.middleCall.arguments (z n)) /
        V.middleCall.primitive.model.clock 0 (V.middleCall.arguments (z n)) =
      (C.layout (sequence (Q.subsequence n))).2.1/(C.layout (sequence (Q.subsequence n))).1 := by
    rw [hL,hW]
    exact mixedReciprocalMiddle_ratio _ _ _ (cut n)
  change Tendsto (fun n => V.middleCall.primitive.model.clock 0 (V.middleCall.arguments (z n))) atTop atTop ∧
    Tendsto (fun n => V.middleCall.primitive.model.clock 1 (V.middleCall.arguments (z n))) atTop atTop ∧
    (S.damped = false → Tendsto
      (fun n => V.middleCall.primitive.model.clock 1 (V.middleCall.arguments (z n)) /
        V.middleCall.primitive.model.clock 0 (V.middleCall.arguments (z n))) atTop (𝓝 S.slopeLimit)) ∧
    _ ∧ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (V.middle_length_large.comp Q.strictMono.tendsto_atTop).congr'
      (Eventually.of_forall fun n => (hL n).symm)
  · exact (V.middle_damping_large.comp Q.strictMono.tendsto_atTop).congr'
      (Eventually.of_forall fun n => (hW n).symm)
  · intro hfalse
    have hdamp : S.damped = true := V.source.damped
    simp [hdamp] at hfalse
  · rcases Q.regime with ⟨r,_,hr⟩ | ⟨hr,_,_⟩
    · exact Or.inl ⟨r,hr.congr' (Eventually.of_forall fun n => (hratio n).symm)⟩
    · exact hr.imp (fun h => ⟨0,h.congr' (Eventually.of_forall fun n => (hratio n).symm)⟩)
        (fun h => h.congr' (Eventually.of_forall fun n => (hratio n).symm))
  · intro unbalanced
    have unbalanced' :
        Tendsto (fun n => (C.layout (sequence (Q.subsequence n))).2.1 /
          (C.layout (sequence (Q.subsequence n))).1) atTop (𝓝 0) ∨
        Tendsto (fun n => (C.layout (sequence (Q.subsequence n))).2.1 /
          (C.layout (sequence (Q.subsequence n))).1) atTop atTop :=
      unbalanced.imp (fun h => h.congr' (Eventually.of_forall hratio))
        (fun h => h.congr' (Eventually.of_forall hratio))
    rcases Q.regime with ⟨r,hr,ratio⟩ | ⟨_,actual,_⟩
    · rcases unbalanced' with hz | hi
      · exact (hr.ne' (tendsto_nhds_unique ratio hz)).elim
      · exact (not_tendsto_atTop_of_tendsto_nhds ratio hi).elim
    · refine ⟨(((0 : Fin 1).natAdd a).castAdd
        (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))),?_⟩
      intro n
      exact (mixedDampedMiddleAnchor_auxiliary C V.cut Q.swapped _).trans
        ((actual n).trans ((mixedReciprocalMiddle_max_min _ _ _ (cut n)).symm.trans
          (congrArg₂ (fun L W : ℝ => max L W/min L W) (hL n).symm (hW n).symm)))

def MixedDampedPreparedSource.middleOrdinary (V : MixedDampedPreparedSource C sequence limit) :
    MixedPoint S → MixedPoint S := V.source.primitive.model.withoutClocks

/-- A numerical ordinary ball becomes a full independent large-call
room on the enlarged actual tuple. Its two chamber inequalities are
precisely independent positivity of the middle clocks, with fixed
positive margins. Source: 10-terminal.tex:973–1029;
11-counting.tex:724–778,838–871. -/
theorem mixed_damped_middle_independent_call_room
    (V : MixedDampedPreparedSource C sequence limit) (Q : MixedAuxiliaryRegimeSelection C sequence)
    (cut : ∀ n, mixedReciprocalCut V.cut (C.layout (sequence (Q.subsequence n))).1
      (C.layout (sequence (Q.subsequence n))).2.1 < 1/2)
    (ξ : MixedPoint S) (r : ℝ) (hr : 0 < r)
    (converges : Tendsto (fun n => V.middleOrdinary
      (mixedDampedMiddleArguments (S := S) C V.cut (sequence (Q.subsequence n)))) atTop (𝓝 ξ))
    (ball : ∀ y : MixedPoint S, ‖V.middleOrdinary y-ξ‖ < r →
      0 < ((mixedEquiv _ _ _) y).1 → 0 < ((mixedEquiv _ _ _) y).2.1 →
      y ∈ V.source.room.kernel.domain) :
    Nonempty (LargeTerminalCallRoom V.middleCall
      (fun n => mixedDampedMiddleAnchor C V.cut Q.swapped (sequence (Q.subsequence n)))) := by
  have hsum (i : Fin 2) (x : Space V.middleCall.argumentCount) :
      (∑ j : Fin 2, (if j = i then (1 : ℝ) else 0) * V.middleCall.primitive.model.clock j x) =
        V.middleCall.primitive.model.clock i x := by simp
  refine ⟨{ ordinaryLimit := ξ
            radius := r
            radius_positive := hr
            ordinary_converges := ?_
            constraintCount := 2
            coefficient := fun i j => if j = i then 1 else 0
            lower := fun _ => 0
            admitted := ?_
            margin := ?_
            regime := mixed_damped_middle_large_regime V Q cut }⟩
  · change Tendsto (fun n => V.middleOrdinary (V.middleCall.arguments
        (mixedDampedMiddleAnchor C V.cut Q.swapped (sequence (Q.subsequence n))))) atTop (𝓝 ξ)
    exact converges.congr' (Eventually.of_forall fun n =>
      congrArg V.middleOrdinary (V.middleCall_arguments Q.swapped _).symm)
  · intro x hx hc
    have h0 := hc 0
    have h1 := hc 1
    rw [hsum] at h0 h1
    exact ball x hx h0 h1
  · intro i
    refine ⟨1,zero_lt_one,?_⟩
    simp_rw [hsum]
    fin_cases i
    · have h := (V.middle_length_large.comp Q.strictMono.tendsto_atTop).eventually_ge_atTop 1
      filter_upwards [h] with n hn
      change 0+1 ≤ V.middleCall.primitive.model.clock 0 (V.middleCall.arguments _)
      rw [(V.middleCall_clocks Q.swapped _).1]
      simpa only [zero_add,Function.comp_apply] using hn
    · have h := (V.middle_damping_large.comp Q.strictMono.tendsto_atTop).eventually_ge_atTop 1
      filter_upwards [h] with n hn
      change 0+1 ≤ V.middleCall.primitive.model.clock 1 (V.middleCall.arguments _)
      rw [(V.middleCall_clocks Q.swapped _).2]
      simpa only [zero_add,Function.comp_apply] using hn

end Hilbert16.RawPackets
