import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteStableLibrary
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableBoundaryReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFastTimeOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableGraphRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableLargeCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualTransfer
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalModels.StableCoordinates
/-! # Divergent stable reductions retaining concrete plan sources

The residual library is the canonical one. Its concrete plan is kept on
the single normalized call, together with that call's own regime.
Source: 07-regular.tex:41–45,119–129; 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778,838–871; 04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

theorem stable_large_clock_forward_residual_source {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (v : ℝ) (η : Space S.ordinaryDimension)
    (input_limit : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 v))
    (parameter_limit : Tendsto (fun n => (C.layout (sequence n)).2.2) atTop (𝓝 η)) :
    ∃ (b : StableResidualField S η) (Q : StableResidualSource b) (A : ℝ), 0 < A ∧
      PrimitiveLibraryForwardPlanSources Q.library ∧
      ∃ op : BoundedAnalyticOperation (S.ordinaryDimension + 1 + 1),
        (∀ x ∈ K.domain, A ≤ (C.layout x).1 →
          stableInverseClockArguments C x ∈ Metric.ball op.center op.radius →
          op.value (stableInverseClockArguments C x) = K.solution x (A / (C.layout x).1)) ∧
        Tendsto (fun n => stableInverseClockArguments C (sequence n)) atTop (𝓝 op.center) ∧
        Tendsto (fun n => (C.layout (sequence n)).1 - A) atTop atTop ∧
        Tendsto (fun n => stableResidualParameter (C.layout (sequence n)).2.2
          (A / (C.layout (sequence n)).1)) atTop (𝓝 (stableResidualParameter η 0)) ∧
        Tendsto (fun n => K.solution (sequence n) (A / (C.layout (sequence n)).1)) atTop
          (𝓝 (v * Real.exp (-A))) ∧
        |v * Real.exp (-A)| < Q.room.amp ∧
        ∀ᶠ n in atTop, stableResidualArguments C A (sequence n) ∈ Q.room.kernel.domain := by
  have hηle : ‖η - S.parameterCenter‖ ≤ C.parameterSlack :=
    le_of_tendsto (parameter_limit.sub_const _).norm
      (Eventually.of_forall fun n => ((C.admitted _).mp (admitted n)).2.2.le)
  obtain ⟨b⟩ := stable_residual_field_exists S η (hηle.trans_lt C.parameterSlack_small)
  obtain ⟨Q, hQ⟩ := stable_residual_source_with_forwardPlanSources b
  obtain ⟨A, hA, op, _, hidentity, hargs, hstate, htail⟩ :=
    stable_large_clock_small_initial_state C sequence admitted large v η input_limit
      parameter_limit (Q.room.amp / 2) (half_pos Q.room.amp_pos)
  have hclock : Tendsto (fun n => (C.layout (sequence n)).1 - A) atTop atTop :=
    by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-A) large
  have hδ : Tendsto (fun n => A / (C.layout (sequence n)).1) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp large) :
        Tendsto (fun n => A * (C.layout (sequence n)).1⁻¹) atTop (𝓝 (A * 0)))
  have hparameter := stableResidualParameter_tendsto parameter_limit hδ
  have hsmall : |v * Real.exp (-A)| ≤ Q.room.amp / 2 :=
    le_of_tendsto hstate.abs (htail.mono fun _ hn => hn.2.2.le)
  refine ⟨b, Q, A, hA, hQ, op, hidentity, hargs, hclock, hparameter, hstate,
    hsmall.trans_lt (half_lt_self Q.room.amp_pos), ?_⟩
  have hp : Tendsto (fun n => ‖stableResidualParameter (C.layout (sequence n)).2.2
      (A / (C.layout (sequence n)).1) - stableResidualParameter η 0‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hparameter.sub_const (stableResidualParameter η 0)).norm
  filter_upwards [htail, hclock.eventually (eventually_gt_atTop Q.room.thr),
    hp.eventually (Iio_mem_nhds Q.room.slack_pos)] with n hn hq hparam
  change Q.room.thr < (stableLayout (S.ordinaryDimension + 1)
      (stableResidualArguments C A (sequence n))).1 ∧
    |(stableLayout (S.ordinaryDimension + 1) (stableResidualArguments C A (sequence n))).2.1| <
      Q.room.amp ∧
    ‖(stableLayout (S.ordinaryDimension + 1) (stableResidualArguments C A (sequence n))).2.2 -
      stableResidualParameter η 0‖ < Q.room.slack
  have hlayout : stableLayout (S.ordinaryDimension + 1) (stableResidualArguments C A (sequence n)) =
      ((C.layout (sequence n)).1 - A, K.solution (sequence n) (A / (C.layout (sequence n)).1),
        stableResidualParameter (C.layout (sequence n)).2.2 (A / (C.layout (sequence n)).1)) :=
    (stableLayout (S.ordinaryDimension + 1)).apply_symm_apply _
  rw [hlayout]
  exact ⟨hq, hn.2.2.trans (half_lt_self Q.room.amp_pos), hparam⟩

/-- Project the concrete plans on the same selected library. -/
theorem stable_large_clock_concrete_residual_source {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (v : ℝ) (η : Space S.ordinaryDimension)
    (input_limit : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 v))
    (parameter_limit : Tendsto (fun n => (C.layout (sequence n)).2.2) atTop (𝓝 η)) :
    ∃ (b : StableResidualField S η) (Q : StableResidualSource b) (A : ℝ), 0 < A ∧
      PrimitiveLibraryConcretePlanSources Q.library ∧
      ∃ op : BoundedAnalyticOperation (S.ordinaryDimension + 1 + 1),
        (∀ x ∈ K.domain, A ≤ (C.layout x).1 →
          stableInverseClockArguments C x ∈ Metric.ball op.center op.radius →
          op.value (stableInverseClockArguments C x) = K.solution x (A / (C.layout x).1)) ∧
        Tendsto (fun n => stableInverseClockArguments C (sequence n)) atTop (𝓝 op.center) ∧
        Tendsto (fun n => (C.layout (sequence n)).1 - A) atTop atTop ∧
        Tendsto (fun n => stableResidualParameter (C.layout (sequence n)).2.2
          (A / (C.layout (sequence n)).1)) atTop (𝓝 (stableResidualParameter η 0)) ∧
        Tendsto (fun n => K.solution (sequence n) (A / (C.layout (sequence n)).1)) atTop
          (𝓝 (v * Real.exp (-A))) ∧
        |v * Real.exp (-A)| < Q.room.amp ∧
        ∀ᶠ n in atTop, stableResidualArguments C A (sequence n) ∈ Q.room.kernel.domain := by
  obtain ⟨b, Q, A, hA, forward, residual⟩ :=
    stable_large_clock_forward_residual_source C sequence admitted large v η input_limit parameter_limit
  exact ⟨b, Q, A, hA, forward.concretePlans, residual⟩

theorem stable_large_clock_forward_normalized_call {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (v : ℝ) (η : Space S.ordinaryDimension)
    (input_limit : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 v))
    (parameter_limit : Tendsto (fun n => (C.layout (sequence n)).2.2) atTop (𝓝 η)) :
    ∃ (b : StableResidualField S η) (Q : StableResidualSource b) (A : ℝ), 0 < A ∧
      PrimitiveLibraryForwardPlanSources Q.library ∧
      ∃ op : BoundedAnalyticOperation (S.ordinaryDimension + 1 + 1),
        (∀ x ∈ K.domain, A ≤ (C.layout x).1 →
          stableInverseClockArguments C x ∈ Metric.ball op.center op.radius →
          op.value (stableInverseClockArguments C x) = K.solution x (A / (C.layout x).1)) ∧
        Tendsto (fun n => stableInverseClockArguments C (sequence n)) atTop (𝓝 op.center) ∧
        Nonempty (LargeTerminalCallRoom Q.call
          (fun n => stableResidualArguments C A (sequence n))) ∧
        ∀ᶠ n in atTop, stableResidualArguments C A (sequence n) ∈ Q.room.kernel.domain ∧
          stableInverseClockArguments C (sequence n) ∈ Metric.ball op.center op.radius ∧
          Q.room.kernel.transfer (stableResidualArguments C A (sequence n)) =
            K.transfer (sequence n) := by
  obtain ⟨b, Q, A, hA, hQ, op, hidentity, hargs, hclock, hparameter, hstate, hv, htail⟩ :=
    stable_large_clock_forward_residual_source C sequence admitted large v η input_limit
      parameter_limit
  have hlayout (x : Space a) : Q.room.certificate.layout (stableResidualArguments C A x) =
      ((C.layout x).1 - A, K.solution x (A / (C.layout x).1),
        stableResidualParameter (C.layout x).2.2 (A / (C.layout x).1)) :=
    (stableLayout (S.ordinaryDimension + 1)).apply_symm_apply _
  have hclock' : Tendsto (fun n =>
      (Q.room.certificate.layout (stableResidualArguments C A (sequence n))).1) atTop atTop := by
    simpa only [hlayout] using hclock
  have hinput' : Tendsto (fun n =>
      (Q.room.certificate.layout (stableResidualArguments C A (sequence n))).2.1) atTop
        (𝓝 (v * Real.exp (-A))) := by simpa only [hlayout] using hstate
  have hparameter' : Tendsto (fun n =>
      (Q.room.certificate.layout (stableResidualArguments C A (sequence n))).2.2) atTop
        (𝓝 (stableResidualParameter η 0)) := by
    simp_rw [hlayout]
    change Tendsto (fun n => stableResidualParameter (C.layout (sequence n)).2.2
      (A / (C.layout (sequence n)).1)) atTop (𝓝 (stableResidualParameter η 0))
    exact hparameter
  obtain ⟨room⟩ := stable_residual_independent_room Q
    (fun n => stableResidualArguments C A (sequence n)) _ hclock' hinput' hparameter' hv
  refine ⟨b, Q, A, hA, hQ, op, hidentity, hargs, ⟨room⟩, ?_⟩
  filter_upwards [htail, large.eventually (eventually_ge_atTop A),
    hargs.eventually (Metric.ball_mem_nhds _ op.radius_positive)] with n hn hq hop
  exact ⟨hn, hop, stable_residual_transfer_identity C b Q A hA.le
    (sequence n) (admitted n) hq hn⟩

/-- Project the concrete plans on the same selected library. -/
theorem stable_large_clock_concrete_normalized_call {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (v : ℝ) (η : Space S.ordinaryDimension)
    (input_limit : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 v))
    (parameter_limit : Tendsto (fun n => (C.layout (sequence n)).2.2) atTop (𝓝 η)) :
    ∃ (b : StableResidualField S η) (Q : StableResidualSource b) (A : ℝ), 0 < A ∧
      PrimitiveLibraryConcretePlanSources Q.library ∧
      ∃ op : BoundedAnalyticOperation (S.ordinaryDimension + 1 + 1),
        (∀ x ∈ K.domain, A ≤ (C.layout x).1 →
          stableInverseClockArguments C x ∈ Metric.ball op.center op.radius →
          op.value (stableInverseClockArguments C x) = K.solution x (A / (C.layout x).1)) ∧
        Tendsto (fun n => stableInverseClockArguments C (sequence n)) atTop (𝓝 op.center) ∧
        Nonempty (LargeTerminalCallRoom Q.call
          (fun n => stableResidualArguments C A (sequence n))) ∧
        ∀ᶠ n in atTop, stableResidualArguments C A (sequence n) ∈ Q.room.kernel.domain ∧
          stableInverseClockArguments C (sequence n) ∈ Metric.ball op.center op.radius ∧
          Q.room.kernel.transfer (stableResidualArguments C A (sequence n)) =
            K.transfer (sequence n) := by
  obtain ⟨b, Q, A, hA, forward, residual⟩ :=
    stable_large_clock_forward_normalized_call C sequence admitted large v η input_limit parameter_limit
  exact ⟨b, Q, A, hA, forward.concretePlans, residual⟩

theorem stable_large_clock_forward_boundary_reduction {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (v : ℝ) (η : Space S.ordinaryDimension)
    (input_limit : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 v))
    (parameter_limit : Tendsto (fun n => (C.layout (sequence n)).2.2) atTop (𝓝 η))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 1 ∧
      (∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨b, Q, A, hA, hQ, op, hidentity, hargs, ⟨room⟩, htail⟩ :=
    stable_large_clock_forward_normalized_call C sequence admitted large v η input_limit
      parameter_limit
  have hbaseTail : ∀ᶠ n in atTop, sequence n ∈ stableResidualRewriteBase C Q A op := by
    filter_upwards [htail, large.eventually (eventually_gt_atTop A)] with n hn hq
    have hqpos : 0 < (C.layout (sequence n)).1 :=
      C.threshold_positive.trans ((C.admitted _).mp (admitted n)).1
    have hpre : sequence n ∈ stableResidualPrebase C A op :=
      ⟨⟨admitted n, hq⟩, stableInverseClockExpressions_regular C _ hqpos.ne',
        by rw [stableInverseClockExpressions_eval]; exact hn.2.1⟩
    refine ⟨hpre, ?_⟩
    have heq : terminalExplicitBranch (stableResidualArgumentExpressions C A op) (sequence n) =
        stableResidualArguments C A (sequence n) := by
      rw [stableResidualArgumentExpressions_eval, hidentity _ (admitted n) hq.le hn.2.1]
      rfl
    change terminalExplicitBranch (stableResidualArgumentExpressions C A op) (sequence n) ∈
      Q.room.kernel.domain
    exact (congrArg (fun y : Space ((S.ordinaryDimension + 1) + 1 + 1) =>
      y ∈ Q.room.kernel.domain) heq).mpr hn.1
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbaseTail
  have hbase (n : ℕ) : sequence (n + N) ∈ stableResidualRewriteBase C Q A op :=
    hN (n + N) (by omega)
  let W := stableResidualKernelRewriting C b Q A hA.le op hidentity words
  let z : ℕ → Space (a + W.extra) := fun n =>
    Fin.append (sequence (n + N)) (W.graph.branch (sequence (n + N)))
  have harg (n : ℕ) : (stableResidualGraphCall Q).arguments (z n) =
      stableResidualArguments C A (sequence (n + N)) := by
    change (stableResidualGraphCall Q).arguments (Fin.append (sequence (n + N))
      (terminalExplicitBranch (stableResidualArgumentExpressions C A op) (sequence (n + N)))) = _
    rw [stableResidualGraphCall_arguments]
    exact stableResidualRewriteBase_arguments C Q A op hidentity _ (hbase n)
  have hclock : Tendsto (fun n => stableResidualArguments C A (sequence n)
      (0 : Fin ((S.ordinaryDimension + 1) + 1 + 1))) atTop atTop := room.regime
  let k : Fin (a + W.extra) := (0 : Fin ((S.ordinaryDimension + 1) + 1 + 1)).natAdd a
  have hcoord (n : ℕ) : z n k = stableResidualArguments C A (sequence (n + N)) 0 := by
    change (stableResidualGraphCall Q).arguments (z n)
      (0 : Fin ((S.ordinaryDimension + 1) + 1 + 1)) = _
    exact congrFun (harg n) (0 : Fin ((S.ordinaryDimension + 1) + 1 + 1))
  have hdiv : Tendsto (fun n => |z n k|) atTop atTop :=
    (tendsto_abs_atTop_atTop.comp (hclock.comp (tendsto_add_atTop_nat N))).congr'
      (Eventually.of_forall fun n => congrArg abs (hcoord n).symm)
  let R : KernelBoundaryReduction K words sequence := {
    subsequence := fun n => n + N
    strictMono := fun i j hij => Nat.add_lt_add_right hij N
    rewriting := W
    admissible := hbase
    alternative := Or.inr ⟨{ coordinate := k, diverges := hdiv }⟩ }
  let newRoom := stableResidualGraphCallRoom Q z (fun n => stableResidualArguments C A (sequence n))
    room (fun n => n + N) (tendsto_add_atTop_nat N) harg
  refine ⟨R, rfl, ?_, ?_⟩
  · intro j
    exact hQ
  · intro j
    change Nonempty (TerminalCallSequenceRegime (stableResidualGraphCall Q) z)
    exact ⟨.large newRoom⟩

/-- Project the concrete plans on the same selected library. -/
theorem stable_large_clock_concrete_boundary_reduction {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (v : ℝ) (η : Space S.ordinaryDimension)
    (input_limit : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 v))
    (parameter_limit : Tendsto (fun n => (C.layout (sequence n)).2.2) atTop (𝓝 η))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 1 ∧
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨R, count, forward, regimes⟩ :=
    stable_large_clock_forward_boundary_reduction C sequence admitted large v η input_limit parameter_limit words
  exact ⟨R, count, fun j => (forward j).concretePlans, regimes⟩

/-- A divergent original stable clock has a one-call reduction whose library
keeps its concrete plan and whose regime is the actual large chamber.
Source: 07-regular.tex:41–45; 10-terminal.tex:846–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem stable_large_clock_forwardPlan_source_reduction {a : ℕ} {K : ScalarKernel a}
    {S : StableSpec} (C : StableCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 1 ∧
      (∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  let box : Set (ℝ × Space S.ordinaryDimension) :=
    Metric.closedBall 0 C.amplitude ×ˢ Metric.closedBall S.parameterCenter C.parameterSlack
  have compact : IsCompact box := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have inside (n : ℕ) : (C.layout (sequence n)).2 ∈ box := by
    have hn := (C.admitted _).mp (admitted n)
    constructor
    · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact hn.2.1.le
    · rw [Metric.mem_closedBall, dist_eq_norm]
      exact hn.2.2.le
  obtain ⟨p, hp, σ, hσ, hlimit⟩ := compact.tendsto_subseq inside
  have hi : Tendsto (fun n => (C.layout (sequence (σ n))).2.1) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hlimit
  have hpar : Tendsto (fun n => (C.layout (sequence (σ n))).2.2) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hlimit
  obtain ⟨B, hcount, hsources, hregimes⟩ := stable_large_clock_forward_boundary_reduction C
    (fun n => sequence (σ n)) (fun n => admitted (σ n)) (large.comp hσ.tendsto_atTop)
    p.1 p.2 hi hpar words
  let R : KernelBoundaryReduction K words sequence := {
    subsequence := σ ∘ B.subsequence
    strictMono := hσ.comp B.strictMono
    rewriting := B.rewriting
    admissible := B.admissible
    alternative := B.alternative }
  exact ⟨R, hcount, hsources, hregimes⟩

/-- Project the concrete plans on the same selected library. -/
theorem stable_large_clock_concretePlan_source_reduction {a : ℕ} {K : ScalarKernel a}
    {S : StableSpec} (C : StableCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 1 ∧
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨R, count, forward, regimes⟩ :=
    stable_large_clock_forwardPlan_source_reduction C sequence admitted large words
  exact ⟨R, count, fun j => (forward j).concretePlans, regimes⟩

#print axioms stable_large_clock_forward_residual_source
#print axioms stable_large_clock_forward_normalized_call
#print axioms stable_large_clock_forward_boundary_reduction
#print axioms stable_large_clock_forwardPlan_source_reduction

end Hilbert16.RawPackets
