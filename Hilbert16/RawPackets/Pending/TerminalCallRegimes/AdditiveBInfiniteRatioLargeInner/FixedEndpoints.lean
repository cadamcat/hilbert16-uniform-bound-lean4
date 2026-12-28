import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActualMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointPair
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # Fixed endpoint operations on the original additive passage

Two analytic operations retain all independent strip arguments on one
common subsequence. Their admitted values recover the original interior
state and the original kernel output, with an identity on every fitting
original strip in the same independent operation balls.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The original working room constructs both ordinary endpoint operations
and their exact original-state and transfer values on a common map. -/
theorem original_fixed_endpoint_pair
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    (T : ℝ) (hT : 0 ≤ T)
    (hfit : ∀ᶠ n in atTop, 2 * T ≤ additiveBActionLength C (x n)) :
    ∃ (σ : ℕ → ℕ) (A B : BoundedAnalyticOperation (segmentCount S)),
      StrictMono σ ∧
      Tendsto (fun n => segmentPoint C (x (σ n)) 0 0 T) atTop (𝓝 A.center) ∧
      Tendsto (fun n => segmentPoint C (x (σ n)) 0
        (additiveBActionLength C (x (σ n)) - T) T) atTop (𝓝 B.center) ∧
      (∀ op ∈ [A, B], ∀ y ∈ K.domain, ∀ u : ℝ,
        0 ≤ u → u + T ≤ additiveBActionLength C y →
        segmentPoint C y 0 u T ∈ Metric.ball op.center op.radius →
        op.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T)) ∧
      ∀ᶠ n in atTop,
        segmentPoint C (x (σ n)) 0 0 T ∈ Metric.ball A.center A.radius ∧
        segmentPoint C (x (σ n)) 0 (additiveBActionLength C (x (σ n)) - T) T ∈
          Metric.ball B.center B.radius ∧
        A.value (segmentPoint C (x (σ n)) 0 0 T) = additiveBActionState C (x (σ n)) T ∧
        B.value (segmentPoint C (x (σ n)) 0 (additiveBActionLength C (x (σ n)) - T) T) =
          K.transfer (x (σ n)) := by
  obtain ⟨σ, A, B, hσ, hA, hB, hidentity⟩ :=
    endpoint_pair_operations C workingRoom x hx hq T hT hfit
  have hAball := hA.eventually (Metric.ball_mem_nhds A.center A.radius_positive)
  have hBball := hB.eventually (Metric.ball_mem_nhds B.center B.radius_positive)
  refine ⟨σ, A, B, hσ, hA, hB, hidentity, ?_⟩
  filter_upwards [hAball, hBball, hσ.tendsto_atTop.eventually hfit] with n hnA hnB hnfit
  have hfirst := hidentity A (by simp) (x (σ n)) (hx _) 0 le_rfl
    (by linarith only [hnfit, hT]) hnA
  have hlast := hidentity B (by simp) (x (σ n)) (hx _)
    (additiveBActionLength C (x (σ n)) - T) (by linarith only [hnfit, hT])
    (by linarith only []) hnB
  refine ⟨hnA, hnB, by simpa only [zero_add] using hfirst, ?_⟩
  simpa only [sub_add_cancel, original_action_output C (hx _)] using hlast

end Hilbert16.RawPackets.AdditiveBActionNormalization
