import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveChildren
import Hilbert16.CleanRoom.Calculus.PositiveNegativeWeight
import Hilbert16.CleanRoom.Calculus.ScheduledChildUnshift
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.NumericalWeightThreshold
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # The common loss for removing the transition weight

The opposite weight pays one margin in the exponent. The
constant absorbs the full finite list of subwords.
Source: `04-calculus.tex:291–313,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open Hilbert16.PacketCalculus.SourceAlgebra
open private norm_list_sum_le' list_sum_le' list_sum_mul' from Hilbert16.CleanRoom.Calculus.PositiveNegativeWeight

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {η : ℝ}

set_option maxHeartbeats 1300000 in
theorem unshiftBound (O : FlagPacketResponse A seed)
    (forward : ∃ H, CommonFar A H ∧ ResponseAtTargets O H)
    (words : Q.derivatives ⊆ R.derivatives) (pos : 0 < η) :
    ∃ (B : ℝ) (H : RateThreshold m), 1 ≤ B ∧ CommonFar A H ∧
      ∀ i (t : TransitionRequest m) (a K : ℝ), 0 ≤ K → ∀ w ∈ Q.derivatives, ∀ z,
        z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe → ForwardTarget A H i z →
        let X := (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re
        (∀ u ∈ Q.derivatives, ‖transitionChildJet (O.evaluation i) t a u z‖ ≤ K * Real.exp (-(a + 2 * η) * X)) →
        ‖((O.evaluation i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet w z‖ ≤
          childWeightFactor F t.band w (-a) B * (K * Real.exp (-η * X)) := by
  obtain ⟨G, cg, ready⟩ := forward
  obtain ⟨B, big, weight⟩ := transitionWeightJet_family_small_loss O.bounds η pos
  let L := transitionWeightLossThreshold O.family η
  have named : CommonFar A L := Hilbert16.ExponentialMonomial.transitionWeightLossThreshold_commonFar O.family η
  refine ⟨B, ⟨G.comparisons ++ L.comparisons⟩, big, cg.append named, ?_⟩
  intro i t a K _ w hw z hit target X small
  let D := ((m : ℝ) + 1) * Real.exp 1
  let E := O.evaluation i
  rw [← unshiftChildJet E t a w hit.1]
  refine (norm_list_sum_le' _ _).trans ?_
  unfold childWeightFactor
  rw [← list_sum_mul']
  apply list_sum_le'
  intro uv member
  have sub := wordSplits_sublist w uv member
  have h := weight i t.sign t.band (-a) uv.1 (words (Q.derivatives_sublist w hw uv.1 sub.1)) z
    ((O.family.test i).geometry.room _ _ |>.fringe_subset_belowSide hit)
    (ready i z target.left).2 ((O.ready_iff i _ _).mpr target.right.2.2)
  have he := small uv.2 (Q.derivatives_sublist w hw uv.2 sub.2)
  rw [norm_mul]
  refine (mul_le_mul h he (norm_nonneg _) (mul_nonneg (transitionWeightJetFactor_nonneg ..)
    (Real.exp_pos _).le)).trans_eq ?_
  change _ * Real.exp (-(-a - η) * X) * (K * Real.exp (-(a + 2 * η) * X)) = _
  rw [mul_assoc, mul_left_comm (Real.exp _), ← Real.exp_add]
  rw [show -(-a - η) * X + -(a + 2 * η) * X = -η * X by ring]

#print axioms unshiftBound

end Hilbert16.CleanRoom.Route
