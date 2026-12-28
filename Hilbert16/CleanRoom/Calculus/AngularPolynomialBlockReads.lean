import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRestrictionPrecision
import Hilbert16.CleanRoom.Calculus.FrameRateLosses
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawNumericalCrossLossAt
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
/-! # The rates of restricted operand blocks

Passing to the common demands of an operand block preserves the two
rates at each occurrence.
Source: 03-separation.tex:91–112,149–205; 04-calculus.tex:95–127,291–313,407–429.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open Hilbert16.Blueprint.RequestBoundsRestriction Hilbert16.Blueprint.FrameEstimateRestriction

variable {Tag : Type} {m n k u r : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {ι : Type}

variable {W : ListRequest m n k u b} {A : ControlledPacketTests F b W.controls ι} {Z : Fin u → FrameAtom C}
  {B : OwnEstimates W A Z} {cut : RateThreshold m} {y : FrameAtom C} {S S' : PacketRequest m n k b}

/-- The estimates of a block of members of a list at common demands, as the estimates of a frame.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:46–77,95–127,291–313,407–429`. -/
theorem OwnEstimates.block_withRates (B : OwnEstimates W A Z) (index : Fin r → Fin u) (X : PacketRequest m n k b)
    (small : ∀ e, (W.controls.withItems X).Refines (W.member (index e))) (G : Fin u → PacketRequest m n k b → ℝ)
    (growth : ∀ e Q, Q.Refines (W.member e) → PacketLabelGrowth (A.withItems (W.items e)) (B.evaluation e) Q (G e Q)) :
    ∃ (start : ∀ e i, PacketEvaluation (Z (index e)).core ((A.withItems X).test i))
      (J : FrameEstimates (A.withItems X) r (fun e => Z (index e)) start (fun _ _ _ _ => True)),
      J.commonThreshold = B.threshold ∧ J.growthBound = (fun e => G (index e)) ∧
      (∀ e e', J.crossJoinWeight e e' = B.joinWeight) ∧
      (∀ e, ReadsEstimates (B.bounds (index e)) (J.bounds e)) ∧ FrameRatePairLosses J ∧ FrameRateSourceLosses J ∧
      (∀ e, (J.bounds e).sourcePrecision = (B.bounds (index e)).sourcePrecision) ∧
      (∀ e, (J.bounds e).joinPrecision = (B.bounds (index e)).joinPrecision) := by
  choose E D reads sourceKept joinKept using fun e => restrictsTo_items_with_precision A (small e) (B.evaluation (index e)) (B.bounds (index e))
  have ready (e : Fin r) (i : ι) (v : ℝ) (h : B.threshold.Ready (A.test i).path v) :
      (D e).threshold.Ready (A.test i).path v := (reads e).threshold.symm ▸ B.bounds_ready (index e) i v h
  have room (e : Fin r) (src : PacketSourceIndex (D e).toUniformPacketBounds) (j : Fin m)
      (hj : src.term.mechanism.joinIndex = some j) :
      B.joinWeight * (A.test src.member).geometry.constant * (A.test src.member).geometry.epsilon j ≤
        (D e).joinReserve * (src.term.precision * src.term.costLower) := by
    obtain ⟨old, member, _, _, join, _, reserve, _⟩ := (reads e).source src
    have h := B.join_room (index e) old j (join ▸ hj)
    rwa [← reserve, member] at h
  have losses (ε : ℝ) (positive : 0 < ε) : ∃ (c : ℝ) (H : RateThreshold m), 0 ≤ c ∧ CommonFar A H ∧
      ∀ e e' (src : PacketSourceIndex (D e').toUniformPacketBounds),
        NumericalCrossLossAt (D e).toUniformPacketBounds (D e).fixedSourceLossData src
          ⟨(D e).threshold.comparisons ++ (D e').threshold.comparisons ++ H.comparisons⟩ ε c B.joinWeight := by
    obtain ⟨c, H, nonnegative, rates, pay⟩ := B.cross_losses ε positive
    refine ⟨c, H, nonnegative, rates, fun e e' src => ?_⟩
    refine CrossLossBetween.read (reads e) (reads e') (pay (index e) (index e')) le_rfl (fun i v h => ?_) src
    rwa [(reads e).threshold, (reads e').threshold] at h
  refine ⟨E, {
    evaluation := E
    same_lifts := fun _ _ _ _ => rfl
    good_evaluation := fun _ _ => trivial
    growthBound := fun e => G (index e)
    growth := fun e Q hQ => (reads e).growth Q _ (growth (index e) Q (hQ.trans (small e)))
    bounds := D
    commonThreshold := B.threshold
    common_threshold_expressions := B.threshold_expressions
    common_comparisons_diverge := fun i e he => ?_
    bounds_ready := ready
    crossJoinWeight := fun _ _ => B.joinWeight
    crossJoinWeight_nonnegative := fun _ _ => B.joinWeight_nonnegative
    cross_loss := fun e e' ε positive => ?_
    cross_join_room := fun _ e' => room e'
    common_join_room := ⟨B.joinWeight, B.joinWeight_nonnegative, fun _ _ => le_rfl, room⟩
    common_safe_columns := fun i a after far => ?_ }, rfl, rfl, fun _ _ => rfl, reads, losses,
    (fun e => (reads e).losses (B.own_losses (index e))), sourceKept, joinKept⟩
  · obtain ⟨d, hd, same⟩ := B.threshold_expressions e he
    rw [same]
    exact A.comparisons_diverge i d hd
  · obtain ⟨c, H, nonnegative, rates, pay⟩ := losses ε positive
    refine ⟨c, H, fun d hd => rates.expressions d hd, fun K H' le sub => ⟨nonnegative.trans le, fun base base' src => ?_⟩⟩
    refine Hilbert16.FrameMaps.numericalCrossLossAt_mono (pay e e' src) le fun v h d hd => ?_
    rcases List.mem_append.mp hd with hd | hd
    · rcases List.mem_append.mp hd with hd | hd
      · exact h d (base d hd)
      · exact h d (base' d hd)
    · exact h d (sub d hd)
  · obtain ⟨v, inside, safe⟩ := B.safe_columns i a after far
    exact ⟨v, inside, fun e => (reads e).column i v (safe (index e))⟩

#print axioms OwnEstimates.block_withRates

end Hilbert16.CleanRoom.JointGrowth
