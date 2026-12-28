import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFastTimeOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualTransfer
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalModels.StableCoordinates
/-! # Source-backed normalization of divergent stable calls -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

/-- Original stable arguments with a divergent damping clock produce a
source-backed residual call, its full independent clock chamber, and an
ordinary analytic initial segment. The original transfer is exactly that
of this same residual kernel on the selected tail.
Source: 07-regular.tex:41–45,119–129; 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem stable_large_clock_normalized_call {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (v : ℝ) (η : Space S.ordinaryDimension)
    (input_limit : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 v))
    (parameter_limit : Tendsto (fun n => (C.layout (sequence n)).2.2) atTop (𝓝 η)) :
    ∃ (b : StableResidualField S η) (Q : StableResidualSource b) (A : ℝ), 0 < A ∧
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
  obtain ⟨b, Q, A, hA, op, hidentity, hargs, hclock, hparameter, hstate, hv, htail⟩ :=
    stable_large_clock_residual_source C sequence admitted large v η input_limit parameter_limit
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
  refine ⟨b, Q, A, hA, op, hidentity, hargs, ⟨room⟩, ?_⟩
  filter_upwards [htail, large.eventually (eventually_ge_atTop A),
    hargs.eventually (Metric.ball_mem_nhds _ op.radius_positive)] with n hn hq hop
  exact ⟨hn, hop, stable_residual_transfer_identity C b Q A hA.le
    (sequence n) (admitted n) hq hn⟩

end Hilbert16.RawPackets
