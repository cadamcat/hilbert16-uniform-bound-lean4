import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionIndependent
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.StableRealField
/-! # The independent action field with a scalar state variable -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

def additiveAActionScalarEmbedding (S : AdditiveASpec)
    (w : Space (S.ordinaryDimension + S.slow.count + 3) × ℝ × ℝ) :=
  (w.1, w.2.1, fun _ : Fin 1 => w.2.2)

def additiveAActionScalarDomain (S : AdditiveASpec) :
    Set (Space (S.ordinaryDimension + S.slow.count + 3) × ℝ × ℝ) :=
  additiveAActionScalarEmbedding S ⁻¹' additiveAActionIndependentDomain S

def additiveAActionScalarField (S : AdditiveASpec)
    (w : Space (S.ordinaryDimension + S.slow.count + 3) × ℝ × ℝ) : ℝ :=
  additiveAActionIndependentField S (additiveAActionScalarEmbedding S w) 0

theorem additiveAActionScalarEmbedding_analytic (S : AdditiveASpec)
    (w : Space (S.ordinaryDimension + S.slow.count + 3) × ℝ × ℝ) :
    AnalyticAt ℝ (additiveAActionScalarEmbedding S) w := by
  have hz : AnalyticAt ℝ (fun u : Space (S.ordinaryDimension + S.slow.count + 3) × ℝ × ℝ =>
      fun _ : Fin 1 => u.2.2) w := by
    apply AnalyticAt.pi
    intro i
    exact analyticAt_snd.comp analyticAt_snd
  exact analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod hz)

theorem additiveAActionScalarDomain_open (S : AdditiveASpec) :
    IsOpen (additiveAActionScalarDomain S) :=
  (additiveAActionIndependentDomain_open S).preimage
    (continuous_iff_continuousAt.mpr fun w => (additiveAActionScalarEmbedding_analytic S w).continuousAt)

theorem additiveAActionScalarField_analytic (S : AdditiveASpec) :
    AnalyticOnNhd ℝ (additiveAActionScalarField S) (additiveAActionScalarDomain S) := by
  intro w hw
  exact ((ContinuousLinearMap.proj (0 : Fin 1) : Space 1 →L[ℝ] ℝ).analyticAt _).comp
    ((additiveAActionIndependentField_analytic S _ hw).comp (additiveAActionScalarEmbedding_analytic S w))

/-- The original analytic profile and ordinary margins provide the whole
original state disk at an independent normalized action tuple, including
zero damping. Source: 10-terminal.tex:333–347,973–1029. -/
theorem additiveAActionScalarDomain_of_profile (S : AdditiveASpec)
    (η : Space S.ordinaryDimension) (χ : Space S.slow.count) (δ M T s v : ℝ)
    (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (hs : s ∈ Icc (0 : ℝ) 1)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) (hv : |v| < S.stateRadius)
    (hprofile : ‖actionProfiles (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
      (actionParameter η χ δ M T, s, fun _ => (0 : ℝ))‖ < S.profileRadius) :
    (actionParameter η χ δ M T, s, v) ∈ additiveAActionScalarDomain S := by
  have htime : actionTimeArgument (additiveAActionReverse S)
      (actionParameter η χ δ M T, s, fun _ : Fin 1 => v) ∈ boundedActionProfileDomain := by
    simpa only [actionTimeArgument, actionControl_parameter, Matrix.cons_val_zero, Matrix.cons_val_one] using
      boundedActionProfileDomain_physical δ M _ hδ hM (actionClock_mem _ hs)
  refine ⟨⟨htime, ?_⟩, hv⟩
  change complexify (additiveAActionSourceArgument S (actionProfileArgument
    (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
      (actionParameter η χ δ M T, s, fun _ : Fin 1 => v))) ∈ S.field.domain
  simp only [additiveAActionSourceArgument, actionProfileArgument, actionOrdinary_parameter]
  rw [Hilbert16.TerminalAnnuli.complexify_append, Hilbert16.TerminalAnnuli.complexify_append]
  apply S.larger_room
  · rw [norm_complexify]
    exact hprofile
  · change ‖(v : ℂ)‖ < S.stateRadius
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hv
  · rwa [norm_complexify_sub]

/-- The actual old endpoint trajectory solves this SAME full independent
scalar action field. Source: 10-terminal.tex:890–945. -/
theorem additiveAEndpointActionScalar_derivative {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (A : ℝ) (hA : 1 < A) (right : Bool)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (additiveAEndpointActionState C A right x)
      (additiveAActionScalarField S
        (additiveAEndpointActionParameters C A right x, s, additiveAEndpointActionState C A right x s)) s := by
  have hp := additiveAEndpoint_interval C A hA right hx
  exact additiveASegmentActionState_derivative C hx.1 _ _ hp.1 hp.2.1 hp.2.2 hs

end Hilbert16.RawPackets
