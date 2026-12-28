import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionScalarField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionClock
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionFlow
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionStableKernel
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.StableRealField
/-! # Full independent action parameters at actual finite endpoint limits -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

def additiveAEndpointFiniteParameter {S : AdditiveASpec} (p : AdditiveAEndpointTuple S) (T : ℝ) :=
  actionParameter p.2.2.2.1 p.2.1 p.1 p.2.2.2.2 T

/-- The actual endpoint tuple and finite damping clock jointly converge in
ALL independent normalized arguments, with no clock/ratio tie imposed.
Source: 10-terminal.tex:333–347,890–945; 11-counting.tex:724–778. -/
theorem additiveAEndpointFiniteParameter_tendsto {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (A : ℝ) (right : Bool) (sequence : ℕ → Space a)
    (p : AdditiveAEndpointTuple S) (T : ℝ)
    (hp : Tendsto (fun n => additiveAEndpointTuple C A right (sequence n)) atTop (𝓝 p))
    (hT : Tendsto (fun n => additiveAEndpointActionLength C A right (sequence n)) atTop (𝓝 T)) :
    Tendsto (fun n => additiveAEndpointActionParameters C A right (sequence n)) atTop
      (𝓝 (additiveAEndpointFiniteParameter p T)) := by
  have hδ := hp.fst_nhds
  have hχ := hp.snd_nhds.fst_nhds
  have hη := hp.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have hM := hp.snd_nhds.snd_nhds.snd_nhds.snd_nhds
  apply tendsto_pi_nhds.mpr
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [additiveAEndpointActionParameters, additiveASegmentActionParameters,
        additiveAEndpointFiniteParameter, additiveAEndpointTuple, actionParameter, Fin.append_left] using tendsto_pi_nhds.mp hη i
    · simpa only [additiveAEndpointActionParameters, additiveASegmentActionParameters,
        additiveAEndpointFiniteParameter, additiveAEndpointTuple, actionParameter, Fin.append_left, Fin.append_right] using tendsto_pi_nhds.mp hχ i
  · fin_cases i
    · simpa [additiveAEndpointActionParameters, additiveASegmentActionParameters,
        additiveAEndpointFiniteParameter, additiveAEndpointTuple, actionParameter] using hδ
    · simpa [additiveAEndpointActionParameters, additiveASegmentActionParameters,
        additiveAEndpointFiniteParameter, additiveAEndpointTuple, actionParameter] using hM
    · simpa [additiveAEndpointActionParameters, additiveASegmentActionParameters,
        additiveAEndpointFiniteParameter, additiveAEndpointActionLength, actionParameter] using hT

/-- The actual finite endpoint limit retains the full original analytic
state disk at every slow time. Source: 10-terminal.tex:973–1029. -/
theorem additiveAEndpointFiniteParameter_room {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 8 ≤ A) (right : Bool) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (p : AdditiveAEndpointTuple S) (T : ℝ) (hδ : |p.1| < 1 / 4) (hM : 0 ≤ p.2.2.2.2)
    (hη : ‖p.2.2.2.1 - S.parameterCenter‖ < S.parameterRadius)
    (hslow : Tendsto (fun n => additiveAEndpointSlowParameters C A right (sequence n)) atTop
      (𝓝 (additiveAEndpointTupleSlow p)))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (v : ℝ) (hv : |v| < S.stateRadius) :
    (additiveAEndpointFiniteParameter p T, t, v) ∈ additiveAActionScalarDomain S := by
  obtain ⟨ρ, _, hρS, hprofile⟩ := additiveAEndpoint_limiting_profile_room C working A hA right
    sequence admitted p hδ hM hslow
  apply additiveAActionScalarDomain_of_profile S _ _ _ _ _ _ _ hδ hM ht hη hv
  rw [← slowRealActionProfiles_product]
  exact (hprofile t ht).trans_lt hρS

end Hilbert16.RawPackets
