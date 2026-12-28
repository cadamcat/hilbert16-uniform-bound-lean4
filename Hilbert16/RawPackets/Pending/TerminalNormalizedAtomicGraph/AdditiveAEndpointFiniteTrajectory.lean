import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.CompactReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionScalarField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteParameters
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.TerminalModels.BoundedActionField
/-! # Actual full endpoint reference trajectories at finite damping limits -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

/-- The original spare state tube constructs the actual full limiting
endpoint trajectory at any finite normalized damping clock, including zero.
Source: 10-terminal.tex:333–347,973–1029; 11-counting.tex:724–778. -/
theorem additiveA_endpoint_finite_trajectory {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 8 ≤ A) (right : Bool) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (p : AdditiveAEndpointTuple S) (T : ℝ) (hδ : |p.1| < 1 / 4) (hM : 0 ≤ p.2.2.2.2)
    (hη : ‖p.2.2.2.1 - S.parameterCenter‖ < S.parameterRadius)
    (hparams : Tendsto (fun n => additiveAEndpointActionParameters C A right (sequence n)) atTop
      (𝓝 (additiveAEndpointFiniteParameter p T)))
    (hslow : Tendsto (fun n => additiveAEndpointSlowParameters C A right (sequence n)) atTop
      (𝓝 (additiveAEndpointTupleSlow p)))
    (hinput : Tendsto (fun n => additiveAEndpointActionState C A right (sequence n) 0) atTop (𝓝 p.2.2.1)) :
    ∃ z : ℝ → ℝ, z 0 = p.2.2.1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z
        (additiveAActionScalarField S (additiveAEndpointFiniteParameter p T, t, z t)) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |z t| < S.stateRadius := by
  obtain ⟨ρ, r, _, _, hr, hrS, hb⟩ := additiveASegmentAction_working_room C working
  let R := (r + S.stateRadius) / 2
  have hrR : r < R := by dsimp [R]; linarith only [hrS]
  have hRS : R < S.stateRadius := by dsimp [R]; linarith only [hrS]
  have hAone : 1 < A := by linarith only [hA]
  have hroom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (u : ℝ) (hu : u ∈ Icc (-R) R) :
      (additiveAEndpointFiniteParameter p T, t, u) ∈ additiveAActionScalarDomain S :=
    additiveAEndpointFiniteParameter_room C working A hA right sequence admitted p T hδ hM hη hslow
      t ht u ((abs_le.mpr hu).trans_lt hRS)
  have htube : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, |additiveAEndpointActionState C A right (sequence n) t| ≤ r := by
    intro n t ht
    have hp := additiveAEndpoint_interval C A hAone right (admitted n)
    exact (hb _ (admitted n).1 _ _ hp.1 hp.2.1 hp.2.2 t ht).2
  obtain ⟨z, hz0, hz⟩ := AdditiveBActionNormalization.compact_scalar_reference
    (additiveAActionScalarDomain S) (additiveAActionScalarField S) (additiveAActionScalarDomain_open S)
    (additiveAActionScalarField_analytic S) (additiveAEndpointFiniteParameter p T)
    (fun n => additiveAEndpointActionParameters C A right (sequence n)) hparams
    (fun n => additiveAEndpointActionState C A right (sequence n)) p.2.2.1 0 r R hr.le hrR
    (by simpa only [zero_sub, zero_add] using hroom)
    (fun n t ht => additiveAEndpointActionScalar_derivative C A hAone right (admitted n) ht) hinput
    (Eventually.of_forall fun n t ht => by simpa only [sub_zero] using htube n t ht)
  exact ⟨z, hz0, fun t ht => (hz t ht).1,
    fun t ht => (by simpa only [sub_zero] using (hz t ht).2 : |z t| ≤ r).trans_lt hrS⟩

end Hilbert16.RawPackets
