import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFastTimeOperation
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.StableCoordinates
import Hilbert16.TerminalModels.StableRealField
/-! # Bounded initial fast operations on actual endpoint trajectories -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAEndpointFastArguments (A : ℝ) (right : Bool) (x : Space a) :
    Space ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1) :=
  (stableLayout (S.ordinaryDimension + S.slow.count + 2)).symm
    ((additiveAEndpointActionLength C A right x)⁻¹, additiveAEndpointActionState C A right x 0, additiveAEndpointSlowParameters C A right x)

/-- A bounded ordinary operation retains the whole actual endpoint initial
fast segment. Its domain is open in all old independent arguments.
Source: 10-terminal.tex:333–347,890–945,973–1029. -/
theorem additiveA_endpoint_fixed_fast_time_operation
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 1 < A) (right : Bool) (D : ℝ) (hD : 0 ≤ D)
    (η : Space S.ordinaryDimension) (χ : Space S.slow.count) (δ M v : ℝ)
    (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (hv : |v| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (hprofile : ‖slowRealActionProfiles (additiveAActionReverse S)
      (fun j => (S.slow.exponent j : ℝ))
        (stableSlowArgument (slowActionParameter η χ δ M) 0 0)‖ < S.profileRadius) :
    ∃ op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1),
      op.center = (stableLayout (S.ordinaryDimension + S.slow.count + 2)).symm
        (0, v, slowActionParameter η χ δ M) ∧
      op.value op.center = v * Real.exp (-D) ∧
      ∀ x ∈ additiveAMiddleCutDomain C A, D ≤ additiveAEndpointActionLength C A right x →
        additiveAEndpointFastArguments C A right x ∈ Metric.ball op.center op.radius →
        op.value (additiveAEndpointFastArguments C A right x) =
          additiveAEndpointActionState C A right x (D / additiveAEndpointActionLength C A right x) := by
  obtain ⟨U, Φ, hopen, hcontains, hanalytic, hinitial, hode, href⟩ :=
    additiveA_fixed_fast_time_flow S D hD η χ δ M v hδ hM hv hη hprofile
  let p := S.ordinaryDimension + S.slow.count + 2
  let point := (stableLayout p).symm (0, v, slowActionParameter η χ δ M)
  let domain := stableFastTimeParameters p ⁻¹' U
  have hparams : Continuous (stableFastTimeParameters p) :=
    continuous_iff_continuousAt.mpr fun x => (stableFastTimeParameters_analytic _ x).continuousAt
  have hdomain : IsOpen domain := hopen.preimage hparams
  have hpoint : point ∈ domain := by
    simpa [domain, point, stableFastTimeParameters] using hcontains
  let f := fun x => Φ (stableFastTimeParameters p x, 1)
  have hvalue : AnalyticOnNhd ℝ f domain := by
    intro x hx
    exact (hanalytic (stableFastTimeParameters p x, 1) ⟨hx, by norm_num⟩).comp
      (f := fun y => (stableFastTimeParameters p y, (1 : ℝ)))
      ((stableFastTimeParameters_analytic _ x).prod analyticAt_const)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hdomain point hpoint
  let op : BoundedAnalyticOperation (p + 1 + 1) := {
    center := point
    radius := r / 4
    radius_positive := div_pos hr (by norm_num)
    value := f
    analytic := hvalue.mono fun x hx => hball (Metric.ball_subset_ball (by linarith) hx) }
  refine ⟨op, rfl, ?_, ?_⟩
  · simpa [op, f, point, stableFastTimeParameters] using href 1 (by norm_num)
  · intro x hx hAT harg
    have hu : additiveAEndpointFastArguments C A right x ∈ domain :=
      hball (Metric.ball_subset_ball (by dsimp [op] at harg ⊢; linarith) harg)
    have hp : stableFastTimeParameters p (additiveAEndpointFastArguments C A right x) =
        (((additiveAEndpointActionLength C A right x)⁻¹, additiveAEndpointSlowParameters C A right x),
          additiveAEndpointActionState C A right x 0) := by
      simp [stableFastTimeParameters, additiveAEndpointFastArguments, p]
    change Φ (stableFastTimeParameters p (additiveAEndpointFastArguments C A right x), 1) = _
    rw [hp]
    apply additiveAEndpointFastFlow_original_identity C working A hA right D hD U Φ hinitial hode x hx hAT
    simpa only [domain, Set.mem_preimage, hp] using hu

end Hilbert16.RawPackets
