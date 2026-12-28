import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RateGapResponse
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ResponseFamilyComparisons
/-! # Rate and gap comparisons on the original primitive tests

The numerical ordinary growth estimate permits a family of the same
tests using the original rates and gaps. After calculating its reply the
other requested comparisons can still be recorded in the output family.
Source: `04-calculus.tex:46–77,110–122`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {core : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Ordinary derivative growth throughout the working rooms from a
common threshold in rate and gap comparisons. -/
def RateGapOrdinaryGrowth (A : ControlledPacketTests F b R ι) : Prop :=
  ∃ H, CommonFar A H ∧ OrdinaryRoomGrowth A.test H

private def rateGapInput (A : ControlledPacketTests F b R ι) (G : RateThreshold m)
    (rates : CommonFar A G) (growth : OrdinaryRoomGrowth A.test G) :
    ControlledPacketTests F b R ι := by
  classical
  let L := A.threshold.comparisons.filter (fun e => decide (RateGapExpression e.1))
  let H : RateThreshold m := ⟨G.comparisons ++ L⟩
  have preserve {e : RateExpression m} (rate : RateGapExpression e)
      (member : ∃ t ∈ A.threshold.comparisons, t.1 = e) :
      ∃ t ∈ H.comparisons, t.1 = e := by
    obtain ⟨t, ht, same⟩ := member
    refine ⟨t, List.mem_append_right _ (List.mem_filter.mpr ⟨ht, ?_⟩), same⟩
    exact decide_eq_true_eq.mpr (same.symm ▸ rate)
  exact { A with
    threshold := H
    logarithm_comparisons := fun j => preserve (.inl ⟨j, rfl⟩) (A.logarithm_comparisons j)
    speed_comparisons := fun j => preserve (.inr (.inl ⟨j, rfl⟩)) (A.speed_comparisons j)
    gap_comparisons := fun i j h =>
      preserve (.inr (.inr (.inl ⟨i, j, h, rfl⟩))) (A.gap_comparisons i j h)
    speed_gap_comparisons := fun i j h =>
      preserve (.inr (.inr (.inr ⟨i, j, h, rfl⟩))) (A.speed_gap_comparisons i j h)
    comparisons_diverge := fun i e he => by
      rcases List.mem_append.mp he with he | he
      · obtain ⟨prior, hp, same⟩ := rates.expressions e he
        rw [same]
        exact A.comparisons_diverge i prior hp
      · exact A.comparisons_diverge i e (List.mem_filter.mp he).1
    ordinary_room_growth := by
      obtain ⟨K₀, hgrowth⟩ := growth
      exact ⟨K₀, fun i sign j z hz hf hr => hgrowth i sign j z hz hf
        (fun e he => hr e (List.mem_append_left _ he))⟩ }

private theorem rateGapInput_rates (A : ControlledPacketTests F b R ι) {G : RateThreshold m}
    (rates : CommonFar A G) (growth : OrdinaryRoomGrowth A.test G) :
    CommonFar A (rateGapInput A G rates growth).threshold := by
  classical
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact rates e he
  · exact decide_eq_true_eq.mp (List.mem_filter.mp he).2

section Restore

variable {A : ControlledPacketTests F b R ι} {G : RateThreshold m}
  {rates : CommonFar A G} {growth : OrdinaryRoomGrowth A.test G}
  {seed : ∀ i, PacketFlagEvaluation core (A.test i)}

private theorem outputComparisonsDiverge
    (O : FlagPacketResponse (rateGapInput A G rates growth) seed) :
    ∀ i e, e ∈ A.threshold.comparisons → Tendsto (e.1.eval (O.family.test i).path) atTop atTop := by
  intro i e he
  have inputs := O.same_inputs i
  exact (A.comparisons_diverge i e he).congr'
    (Eventually.of_forall (RateExpression.eval_congr inputs.2.1 inputs.2.2.2.2.1 e.1))

private def restoreResponse
    (O : FlagPacketResponse (rateGapInput A G rates growth) seed) : FlagPacketResponse A seed := by
  let full := extendFamilyComparisons O.family A.threshold (outputComparisonsDiverge O)
  have numerical := rateGapInput_rates A rates growth
  exact {
    family := full
    evaluation := O.evaluation
    bounds := extendBoundsFamily O.bounds A.threshold (outputComparisonsDiverge O)
    same_inputs := O.same_inputs
    domain_subset := O.domain_subset
    side_weight := O.side_weight
    side_power := O.side_power
    epsilon := O.epsilon
    contours := O.contours
    side_defining := O.side_defining
    cutoff_overlap := O.cutoff_overlap
    threshold := O.threshold
    threshold_expressions := fun e he => by
      obtain ⟨prior, hp, same⟩ := O.threshold_expressions e he
      exact (same.symm ▸ numerical prior hp).mem_threshold A
    seed_coverage := O.seed_coverage
    retained_threshold_expressions := fun e he => ⟨e, List.mem_append_right _ he, rfl⟩
    family_threshold_expressions := fun e he => by
      rcases List.mem_append.mp he with earlier | own
      · obtain ⟨prior, hp, same⟩ := O.family_threshold_expressions e earlier
        exact (same.symm ▸ numerical prior hp).mem_threshold A
      · exact ⟨e, own, rfl⟩
    family_ready := fun i u ready => by
      have inputs := O.same_inputs i
      exact RateThreshold.ready_congr inputs.2.1.symm inputs.2.2.2.2.1.symm
        (H := A.threshold) (fun e he => ready e (List.mem_append_right _ he))
    family_logarithm := O.family_logarithm
    full_forward_ray := O.full_forward_ray
    lifts := O.lifts }

private theorem restoreResponse_growth
    (O : FlagPacketResponse (rateGapInput A G rates growth) seed)
    (L : PacketRequest m n k b) (constant : ℝ)
    (paid : PacketLabelGrowth O.family O.evaluation L constant) :
    PacketLabelGrowth (restoreResponse O).family (restoreResponse O).evaluation L constant := by
  obtain ⟨H, comparison, estimates⟩ := paid
  refine ⟨H, fun e he => (comparison e he).imp fun _ h => ⟨List.mem_append_left _ h.1, h.2⟩, ?_⟩
  exact ⟨estimates.raw_growth, estimates.side_growth,
    estimates.background_raw_growth, estimates.background_raw_side⟩

private theorem restoreResponse_numerical
    (O : FlagPacketResponse (rateGapInput A G rates growth) seed) :
    ∃ H, CommonFar A H ∧ ResponseAtTargets (restoreResponse O) H ∧ ResponseSourceLosses (restoreResponse O) := by
  let N := rateGapInput A G rates growth
  have numerical : CommonFar N N.threshold := rateGapInput_rates A rates growth
  obtain ⟨H, common, targets, losses⟩ := response_serves_rate_gap_family O numerical
  refine ⟨⟨N.threshold.comparisons ++ H.comparisons⟩, numerical.append common, ?_, ?_⟩
  · intro i z ready
    obtain ⟨base, far⟩ := (RateThreshold.ready_append N.threshold H).mp ready.2.2
    exact targets i z ⟨ready.1, RateThreshold.Ready.rateReady base, far⟩
  · exact extendBoundsFamily_numericalSourceLosses O.bounds losses

end Restore

variable {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R}
  {growthBound : PacketRequest m n k b → ℝ}

/-- The change of comparisons preserves every join kept by the planned producer. -/
theorem numericalPlannedReplyWithJoins_of_rateGapOrdinaryGrowth
    {keep : Prop}
    {holds : ∀ (R : PacketRequest m n k b) (ι : Type),
      (ι → PacketTest F n b (plan R).working) → Prop}
    (planned : ∀ (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b (plan R).working ι), A.Covers (plan R).comparisons →
      holds R ι A.test → ∀ seed : ∀ i, PacketFlagEvaluation core (A.test i),
        ∃ O : FlagPacketResponse A seed, PlannedCuts (plan R) O ∧
          (∀ L : PacketRequest m n k b, L.GrowthExtension R →
            PacketLabelGrowth O.family O.evaluation L (growthBound L)) ∧ (keep → O.KeepsJoins))
    (R : PacketRequest m n k b) (A : ControlledPacketTests F b (plan R).working ι)
    (planRates : PlanRateGap (plan R).toQuantitativePacketPlan) (admitted : holds R ι A.test)
    (seed : ∀ i, PacketFlagEvaluation core (A.test i)) (ordinary : RateGapOrdinaryGrowth A) :
    ∃ O : FlagPacketResponse A seed, PlannedCuts (plan R) O ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth O.family O.evaluation L (growthBound L)) ∧
      (keep → O.KeepsJoins) ∧
      ∃ H, CommonFar A H ∧ ResponseAtTargets O H ∧ ResponseSourceLosses O := by
  obtain ⟨G, rates, growth⟩ := ordinary
  let N := rateGapInput A G rates growth
  obtain ⟨O, cuts, labelGrowth, keeps⟩ := planned R ι N (planRates.covers N) admitted seed
  exact ⟨restoreResponse O, cuts, fun L h => restoreResponse_growth O L _ (labelGrowth L h),
    fun h => keeps h, restoreResponse_numerical O⟩

/-- A numerical reply with the original finite cuts and growth constants. -/
theorem numericalPlannedReply_of_rateGapOrdinaryGrowth
    {holds : ∀ (R : PacketRequest m n k b) (ι : Type),
      (ι → PacketTest F n b (plan R).working) → Prop}
    (planned : PlannedResponsesOn core plan (fun R ι A => holds R ι A.test) growthBound)
    (R : PacketRequest m n k b) (A : ControlledPacketTests F b (plan R).working ι)
    (planRates : PlanRateGap (plan R).toQuantitativePacketPlan) (admitted : holds R ι A.test)
    (seed : ∀ i, PacketFlagEvaluation core (A.test i)) (ordinary : RateGapOrdinaryGrowth A) :
    ∃ O : FlagPacketResponse A seed, PlannedCuts (plan R) O ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth O.family O.evaluation L (growthBound L)) ∧
      ∃ H, CommonFar A H ∧ ResponseAtTargets O H ∧ ResponseSourceLosses O := by
  obtain ⟨O, cuts, growth, _, numerical⟩ :=
    numericalPlannedReplyWithJoins_of_rateGapOrdinaryGrowth (keep := True) (holds := holds)
      (fun R' ι' B hB room E => by
        obtain ⟨O, transition, background, growth, keeps⟩ := planned R' ι' B hB room E
        exact ⟨O, ⟨transition, background⟩, growth, fun _ => keeps⟩)
      R A planRates admitted seed ordinary
  exact ⟨O, cuts, growth, numerical⟩

#print axioms RateGapOrdinaryGrowth
#print axioms numericalPlannedReplyWithJoins_of_rateGapOrdinaryGrowth
#print axioms numericalPlannedReply_of_rateGapOrdinaryGrowth

end Hilbert16.CleanRoom
