import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawRetainOrdinary
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.Family
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FamilyCertificate
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Differentiated
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Evaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.LabelGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Uniform
import Hilbert16.RequestRooms.AngularRooms
/-! # Angular rooms of a selected packet response -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.ControlledResponse

open Hilbert16.Blueprint Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {O : FlagPacketResponse A seed}

/-- The chart cut of a chosen reply gives the advertised angular buffers
at the retained side weight and angles. The input need only supply those
common parameters. Source: 02-flags.tex:581–634;
03-separation.tex:91–112,142–147; 04-calculus.tex:34–77. -/
theorem NarrowedResponse.angular (W : NarrowedResponse O) (p : AngularParameters m)
    (paid : R.minimumSideWeight ≤ p.side)
    (side : ∀ i, (A.test i).geometry.sideWeight = p.side)
    (angle : ∀ i j, (A.test i).geometry.epsilon j = p.epsilon j)
    (retained : ∀ j, j ∈ R.retainedJoins) :
    W.family.InAngularRooms := by
  refine ⟨p, paid, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    rw [W.epsilon i, O.epsilon_retained i (retained j), angle i j]
  · rw [W.sideWeight i, O.side_weight i, side i]
  · intro sign j u past
    rw [(W.family.test i).geometry.common_start] at past
    exact W.outer i sign j u past
  · have buffer : (6 : ℝ) ≤ (W.family.test i).geometry.bufferPower := by exact_mod_cast W.buffer i
    linarith [(W.family.test i).geometry.sidePower_upper]
  · intro sign j first u past
    rw [(W.family.test i).geometry.common_start] at past
    exact W.lower i sign j first u past

/-- A selected reply on common retained parameters can be cut to angular
rooms with its original ordinary tests, atom jets and numerical receipts.
The narrowing is chosen before the points of the returned family.
Source: 03-separation.tex:91–112,132–147,174–205;
04-calculus.tex:34–77,95–127,223–241. -/
theorem flagResponse_onAngularRooms (O : FlagPacketResponse A seed) (p : AngularParameters m)
    (paid : R.minimumSideWeight ≤ p.side)
    (side : ∀ i, (A.test i).geometry.sideWeight = p.side)
    (angle : ∀ i j, (A.test i).geometry.epsilon j = p.epsilon j)
    (retained : ∀ j, j ∈ R.retainedJoins)
    {M : ℕ} (taylor : OrdinaryTaylorControl A M) :
    ∃ out : FlagPacketResponse A seed,
      out.family.InAngularRooms ∧
      (∀ i, (out.family.test i).ordinary = (A.test i).ordinary) ∧
      (∀ i, (A.test i).workingAnchor ≤ (out.family.test i).workingAnchor) ∧
      (∀ i, (out.family.test i).path = (O.family.test i).path ∧
        PacketStartEvaluationAgreement (O.evaluation i) (out.evaluation i)) ∧
      (∀ i sign j, ((out.family.test i).geometry.room sign j).domain ⊆
        ((O.family.test i).geometry.room sign j).domain) ∧
      Nonempty (OrdinaryTaylorControl out.family M) ∧
      (∀ t ht, (out.bounds.transition t ht).truncation = (O.bounds.transition t ht).truncation) ∧
      (∀ l sign j t ht matchAt, (out.bounds.background_transition l sign j t ht matchAt).truncation =
        (O.bounds.background_transition l sign j t ht matchAt).truncation) ∧
      (∀ L K, PacketLabelGrowth O.family O.evaluation L K → PacketLabelGrowth out.family out.evaluation L K) ∧
      (∀ far, ResponseAtTargets O far → ResponseAtTargets out far) ∧
      (ResponseSourceLosses O → ResponseSourceLosses out) := by
  obtain ⟨W⟩ := narrowedResponse_exists O
  obtain ⟨U⟩ := W.uniformBounds_exists O.bounds.toUniformPacketBounds
  obtain ⟨D⟩ := W.differentiatedBounds_exists O.bounds U
  exact ⟨W.toFlagResponse D, W.angular p paid side angle retained, W.ordinary, W.anchor_later,
    fun i => ⟨W.path i, W.evaluationAgreement i⟩, W.domains, ⟨W.taylor taylor⟩,
    D.transition_cuts, D.background_cuts, W.labelGrowth, fun _ => W.targets D, W.numerical_losses D⟩

#print axioms NarrowedResponse.angular
#print axioms flagResponse_onAngularRooms

end Hilbert16.InversePackets.DatumEstimates.ControlledResponse
