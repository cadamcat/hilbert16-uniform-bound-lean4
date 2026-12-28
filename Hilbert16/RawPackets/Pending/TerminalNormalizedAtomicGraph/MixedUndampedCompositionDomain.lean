import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Open sequential admission of the ordinary undamped composition -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}
  (U : MixedUndampedPreparedSource C V limit r rates)

def mixedUndampedCutDomain : Set (Space a) :=
  K.domain ∩ {x | mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1 < 1/2}

def mixedUndampedEntryDomain (L : BoundedAnalyticOperation a) : Set (Space a) :=
  mixedUndampedCutDomain C U ∩ (mixedUndampedLeftArguments C U.cut) ⁻¹' ball L.center L.radius

def mixedUndampedSourceDomain (L : BoundedAnalyticOperation a) : Set (Space a) :=
  mixedUndampedEntryDomain C U L ∩
    (mixedUndampedCompositeArguments (S := S) C U.cut L) ⁻¹' U.source.room.kernel.domain

def mixedUndampedCompositeDomain (op : Bool → BoundedAnalyticOperation a) : Set (Space a) :=
  mixedUndampedSourceDomain C U (op true) ∩
    (mixedUndampedRightArguments C U (op true)) ⁻¹' ball (op false).center (op false).radius

theorem mixedUndampedCutDomain_open : IsOpen (mixedUndampedCutDomain C U) :=
  (show AnalyticOnNhd ℝ (fun x => mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1)
    K.domain from fun x hx => mixed_reciprocal_cut_analytic C U.cut x hx).continuousOn.isOpen_inter_preimage
      K.domain_open isOpen_Iio

theorem mixedUndampedEntryDomain_open (L : BoundedAnalyticOperation a) :
    IsOpen (mixedUndampedEntryDomain C U L) :=
  (show AnalyticOnNhd ℝ (mixedUndampedLeftArguments C U.cut) (mixedUndampedCutDomain C U) from
    fun x hx => mixedUndampedLeftArguments_analytic C U.cut x hx.1).continuousOn.isOpen_inter_preimage
      (mixedUndampedCutDomain_open C U) isOpen_ball

theorem mixedUndampedSourceDomain_open (L : BoundedAnalyticOperation a) :
    IsOpen (mixedUndampedSourceDomain C U L) :=
  (show AnalyticOnNhd ℝ (mixedUndampedCompositeArguments (S := S) C U.cut L) (mixedUndampedEntryDomain C U L) from
    fun x hx => mixedUndampedCompositeArguments_analytic C U.cut L x hx.1.1 hx.2).continuousOn.isOpen_inter_preimage
      (mixedUndampedEntryDomain_open C U L) U.source.room.kernel.domain_open

theorem mixedUndampedCompositeMiddle_analytic (L : BoundedAnalyticOperation a) :
    AnalyticOnNhd ℝ (mixedUndampedCompositeMiddle C U L) (mixedUndampedSourceDomain C U L) := by
  intro x hx
  exact (U.source.room.kernel.transfer_analytic _ hx.2).comp
    (mixedUndampedCompositeArguments_analytic C U.cut L x hx.1.1.1 hx.1.2)

theorem mixedUndampedRightArguments_analytic (L : BoundedAnalyticOperation a) :
    AnalyticOnNhd ℝ (mixedUndampedRightArguments C U L) (mixedUndampedSourceDomain C U L) := by
  intro x hx
  exact mixed_endpoint_state_arguments_analytic C false x
    (mixed_reciprocal_cut_analytic C U.cut x hx.1.1.1) (mixedUndampedCompositeMiddle_analytic C U L x hx)

theorem mixedUndampedCompositeDomain_open (op : Bool → BoundedAnalyticOperation a) :
    IsOpen (mixedUndampedCompositeDomain C U op) :=
  (mixedUndampedRightArguments_analytic C U (op true)).continuousOn.isOpen_inter_preimage
    (mixedUndampedSourceDomain_open C U (op true)) isOpen_ball

/-- Every stage is analytic on the open set of its successive strict
admissions. The same numerical source evaluates the middle stage.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_undamped_composition_analytic (op : Bool → BoundedAnalyticOperation a) :
    AnalyticOnNhd ℝ (mixedUndampedLeftArguments C U.cut) (mixedUndampedCompositeDomain C U op) ∧
    AnalyticOnNhd ℝ (mixedUndampedCompositeArguments (S := S) C U.cut (op true)) (mixedUndampedCompositeDomain C U op) ∧
    AnalyticOnNhd ℝ (mixedUndampedCompositeMiddle C U (op true)) (mixedUndampedCompositeDomain C U op) ∧
    AnalyticOnNhd ℝ (mixedUndampedRightArguments C U (op true)) (mixedUndampedCompositeDomain C U op) ∧
    AnalyticOnNhd ℝ (mixedUndampedCompositeTransfer C U op) (mixedUndampedCompositeDomain C U op) := by
  refine ⟨fun x hx => mixedUndampedLeftArguments_analytic C U.cut x hx.1.1.1.1,
    fun x hx => mixedUndampedCompositeArguments_analytic C U.cut (op true) x hx.1.1.1.1 hx.1.1.2,
    (mixedUndampedCompositeMiddle_analytic C U (op true)).mono inter_subset_left,
    (mixedUndampedRightArguments_analytic C U (op true)).mono inter_subset_left,?_⟩
  intro x hx
  exact ((op false).analytic _ (ball_subset_ball (by linarith [(op false).radius_positive]) hx.2)).comp
    (mixedUndampedRightArguments_analytic C U (op true) x hx.1)

end Hilbert16.RawPackets
