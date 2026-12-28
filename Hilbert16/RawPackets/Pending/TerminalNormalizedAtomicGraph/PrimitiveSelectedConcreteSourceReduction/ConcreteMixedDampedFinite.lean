import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFastSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedResidualExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedResidualRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedDampedFast
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableGraphRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalModels.StableCoordinates
/-! # Complete source-backed boundary reductions at bounded mixed length -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

/-- An actual finite-length mixed corner with divergent damping has one
source-backed finite graph for every requested original independent jet.
One fixed tail retains the SAME residual library, ordinary ball and
independent clock chamber. Source: 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem mixed_damped_finite_length_reduction_with_librarySources
    (source : ∀ {d : ℕ} {J : ScalarKernel d} {M : PrimitiveCertificate J},
      RetestablePrimitiveLibrary M → Prop) {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain) (L : ℝ) (limit : Space a)
    (data : S.damped = true ∧ 0 ≤ L ∧
      Tendsto (fun n => (C.layout (sequence n)).1) atTop (𝓝 L) ∧
      Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop ∧
      ∃ b : MixedDampedSlowField S
          (mixedDampedParameter S L (C.layout limit).2.2.1 (C.layout limit).2.2.2.1
            (C.layout limit).2.2.2.2.2),
        ∃ B : StableResidualField b.spec b.spec.parameterCenter, ∃ Q : StableResidualSource B,
          source Q.library ∧
          Tendsto (fun n => mixedDampedSlowParameters C (sequence n)) atTop
            (𝓝 b.spec.parameterCenter) ∧
          Tendsto (fun n => K.input (sequence n)) atTop (𝓝 (C.layout limit).2.2.2.2.1) ∧
          |(C.layout limit).2.2.2.2.1| < S.stateRadius ∧
          (∀ A : ℝ, Tendsto (fun n => (C.layout (sequence n)).2.1 - A) atTop atTop ∧
            Tendsto (fun n => stableResidualParameter (mixedDampedSlowParameters C (sequence n))
              (A / (C.layout (sequence n)).2.1)) atTop
                (𝓝 (stableResidualParameter (p := mixedDampedParameterCount S)
                  b.spec.parameterCenter 0))) ∧
          ∃ D : ℝ, 0 < D ∧ ∃ op : BoundedAnalyticOperation (mixedDampedParameterCount S + 1 + 1),
            op.center = (stableLayout (mixedDampedParameterCount S)).symm
              (0, (C.layout limit).2.2.2.2.1, b.spec.parameterCenter) ∧
            op.value op.center = (C.layout limit).2.2.2.2.1 * Real.exp (-D) ∧
            (∀ x ∈ K.domain, D ≤ (C.layout x).2.1 →
              mixedDampedFastArguments C x ∈ Metric.ball op.center op.radius →
              op.value (mixedDampedFastArguments C x) = K.solution x (D / (C.layout x).2.1)) ∧
            Tendsto (fun n => mixedDampedFastArguments C (sequence n)) atTop (𝓝 op.center) ∧
            Tendsto (fun n => K.solution (sequence n) (D / (C.layout (sequence n)).2.1)) atTop
              (𝓝 ((C.layout limit).2.2.2.2.1 * Real.exp (-D))) ∧
            |(C.layout limit).2.2.2.2.1 * Real.exp (-D)| < Q.room.amp ∧
            (∀ᶠ n in atTop, D ≤ (C.layout (sequence n)).2.1 ∧
              mixedDampedFastArguments C (sequence n) ∈ Metric.ball op.center op.radius ∧
              mixedDampedResidualArguments C D (sequence n) ∈ Q.room.kernel.domain) ∧
            Nonempty (LargeTerminalCallRoom Q.call
              (fun n => mixedDampedResidualArguments C D (sequence n))))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 1 ∧
      (∀ j, source (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) := by
  obtain ⟨hdamp, hL0, hL, hW, b, B, Q, hQ, hslow, hinput, hv, hremaining,
    A, hA, op, hcenter, hvalue, hidentity, hargs, hstate, hsmall, htail, ⟨room⟩⟩ := data
  have hbaseTail : ∀ᶠ n in atTop, sequence n ∈ mixedDampedResidualRewriteBase C Q A op := by
    filter_upwards [htail, hW.eventually (eventually_gt_atTop A)] with n hn hq
    have hqpos : 0 < (C.layout (sequence n)).2.1 := ((C.admitted _).mp (admitted n)).2.1
    have hpre : sequence n ∈ mixedDampedResidualPrebase C A op :=
      ⟨⟨admitted n, hq⟩, mixedDampedInverseClockExpressions_regular C _ hqpos.ne',
        by rw [mixedDampedInverseClockExpressions_eval C _ (admitted n)]; exact hn.2.1⟩
    refine ⟨hpre, ?_⟩
    have heq : terminalExplicitBranch (mixedDampedResidualArgumentExpressions C A op) (sequence n) =
        mixedDampedResidualArguments C A (sequence n) := by
      rw [mixedDampedResidualArgumentExpressions_eval C A op _ (admitted n), hidentity _ (admitted n) hq.le hn.2.1]
      rfl
    change terminalExplicitBranch (mixedDampedResidualArgumentExpressions C A op) (sequence n) ∈
      Q.room.kernel.domain
    exact (congrArg (fun y : Space ((mixedDampedParameterCount S + 1) + 1 + 1) =>
      y ∈ Q.room.kernel.domain) heq).mpr hn.2.2
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbaseTail
  have hbase (n : ℕ) : sequence (n + N) ∈ mixedDampedResidualRewriteBase C Q A op :=
    hN (n + N) (by omega)
  let W := mixedDampedResidualKernelRewriting C hdamp b B Q A hA.le op hidentity words
  let z : ℕ → Space (a + W.extra) := fun n =>
    Fin.append (sequence (n + N)) (W.graph.branch (sequence (n + N)))
  have harg (n : ℕ) : (stableResidualGraphCall Q).arguments (z n) =
      mixedDampedResidualArguments C A (sequence (n + N)) := by
    change (stableResidualGraphCall Q).arguments (Fin.append (sequence (n + N))
      (terminalExplicitBranch (mixedDampedResidualArgumentExpressions C A op) (sequence (n + N)))) = _
    rw [stableResidualGraphCall_arguments]
    exact mixedDampedResidualRewriteBase_arguments C Q A op hidentity _ (hbase n)
  have hclock : Tendsto (fun n => mixedDampedResidualArguments C A (sequence n)
      (0 : Fin ((mixedDampedParameterCount S + 1) + 1 + 1))) atTop atTop := room.regime
  let k : Fin (a + W.extra) := (0 : Fin ((mixedDampedParameterCount S + 1) + 1 + 1)).natAdd a
  have hcoord (n : ℕ) : z n k = mixedDampedResidualArguments C A (sequence (n + N)) 0 := by
    change (stableResidualGraphCall Q).arguments (z n)
      (0 : Fin ((mixedDampedParameterCount S + 1) + 1 + 1)) = _
    exact congrFun (harg n) (0 : Fin ((mixedDampedParameterCount S + 1) + 1 + 1))
  have hdiv : Tendsto (fun n => |z n k|) atTop atTop :=
    (tendsto_abs_atTop_atTop.comp (hclock.comp (tendsto_add_atTop_nat N))).congr'
      (Eventually.of_forall fun n => congrArg abs (hcoord n).symm)
  let R : KernelBoundaryReduction K words sequence := {
    subsequence := fun n => n + N
    strictMono := fun i j hij => Nat.add_lt_add_right hij N
    rewriting := W
    admissible := hbase
    alternative := Or.inr ⟨{ coordinate := k, diverges := hdiv }⟩ }
  let newRoom := stableResidualGraphCallRoom Q z (fun n => mixedDampedResidualArguments C A (sequence n))
    room (fun n => n + N) (tendsto_add_atTop_nat N) harg
  refine ⟨R, rfl, ?_, ?_⟩
  · intro j
    exact hQ
  · intro j
    change Nonempty (TerminalCallSequenceRegime (stableResidualGraphCall Q) z)
    exact ⟨.large newRoom⟩

/-- Keep the concrete plan in the one-call rewriting. -/
theorem mixed_damped_finite_length_concretePlan_reduction {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain) (L : ℝ) (limit : Space a)
    (data : S.damped = true ∧ 0 ≤ L ∧
      Tendsto (fun n => (C.layout (sequence n)).1) atTop (𝓝 L) ∧
      Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop ∧
      ∃ b : MixedDampedSlowField S
          (mixedDampedParameter S L (C.layout limit).2.2.1 (C.layout limit).2.2.2.1
            (C.layout limit).2.2.2.2.2),
        ∃ B : StableResidualField b.spec b.spec.parameterCenter, ∃ Q : StableResidualSource B,
          PrimitiveLibraryConcretePlanSources Q.library ∧
          Tendsto (fun n => mixedDampedSlowParameters C (sequence n)) atTop
            (𝓝 b.spec.parameterCenter) ∧
          Tendsto (fun n => K.input (sequence n)) atTop (𝓝 (C.layout limit).2.2.2.2.1) ∧
          |(C.layout limit).2.2.2.2.1| < S.stateRadius ∧
          (∀ A : ℝ, Tendsto (fun n => (C.layout (sequence n)).2.1 - A) atTop atTop ∧
            Tendsto (fun n => stableResidualParameter (mixedDampedSlowParameters C (sequence n))
              (A / (C.layout (sequence n)).2.1)) atTop
                (𝓝 (stableResidualParameter (p := mixedDampedParameterCount S)
                  b.spec.parameterCenter 0))) ∧
          ∃ D : ℝ, 0 < D ∧ ∃ op : BoundedAnalyticOperation (mixedDampedParameterCount S + 1 + 1),
            op.center = (stableLayout (mixedDampedParameterCount S)).symm
              (0, (C.layout limit).2.2.2.2.1, b.spec.parameterCenter) ∧
            op.value op.center = (C.layout limit).2.2.2.2.1 * Real.exp (-D) ∧
            (∀ x ∈ K.domain, D ≤ (C.layout x).2.1 →
              mixedDampedFastArguments C x ∈ Metric.ball op.center op.radius →
              op.value (mixedDampedFastArguments C x) = K.solution x (D / (C.layout x).2.1)) ∧
            Tendsto (fun n => mixedDampedFastArguments C (sequence n)) atTop (𝓝 op.center) ∧
            Tendsto (fun n => K.solution (sequence n) (D / (C.layout (sequence n)).2.1)) atTop
              (𝓝 ((C.layout limit).2.2.2.2.1 * Real.exp (-D))) ∧
            |(C.layout limit).2.2.2.2.1 * Real.exp (-D)| < Q.room.amp ∧
            (∀ᶠ n in atTop, D ≤ (C.layout (sequence n)).2.1 ∧
              mixedDampedFastArguments C (sequence n) ∈ Metric.ball op.center op.radius ∧
              mixedDampedResidualArguments C D (sequence n) ∈ Q.room.kernel.domain) ∧
            Nonempty (LargeTerminalCallRoom Q.call
              (fun n => mixedDampedResidualArguments C D (sequence n))))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 1 ∧
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) :=
  mixed_damped_finite_length_reduction_with_librarySources (fun L => PrimitiveLibraryConcretePlanSources L)
    C sequence admitted L limit data words

end Hilbert16.RawPackets
