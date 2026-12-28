import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawOperationResponse
/-! # Rate-and-gap preparation and comparison restoration on the same tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RateFamilyPreparation

open Filter Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Retain the tests and add comparisons that diverge along every member. -/
def extendFamilyComparisons (A : ControlledPacketTests F b R ι) (H : RateThreshold m)
    (diverges : ∀ i e, e ∈ H.comparisons → Tendsto (e.1.eval (A.test i).path) atTop atTop) :
    ControlledPacketTests F b R ι := by
  have keep {r : RateExpression m} (ready : ∃ t ∈ A.threshold.comparisons, t.1 = r) :
      ∃ t ∈ A.threshold.comparisons ++ H.comparisons, t.1 = r :=
    ready.imp fun _ he => ⟨List.mem_append_left _ he.1, he.2⟩
  refine { A with
    threshold := ⟨A.threshold.comparisons ++ H.comparisons⟩
    logarithm_comparisons := fun j => keep (A.logarithm_comparisons j)
    speed_comparisons := fun j => keep (A.speed_comparisons j)
    gap_comparisons := fun i j h => keep (A.gap_comparisons i j h)
    speed_gap_comparisons := fun i j h => keep (A.speed_gap_comparisons i j h)
    comparisons_diverge := ?_
    ordinary_room_growth := ?_ }
  · intro i e he
    rcases List.mem_append.mp he with he | he
    · exact A.comparisons_diverge i e he
    · exact diverges i e he
  · obtain ⟨K, growth⟩ := A.ordinary_room_growth
    exact ⟨K, fun i sign j z hz hf hr => growth i sign j z hz hf
      (fun e he => hr e (List.mem_append_left _ he))⟩

section Bounds

variable {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {H : RateThreshold m}
  {diverges : ∀ i e, e ∈ H.comparisons → Tendsto (e.1.eval (A.test i).path) atTop atTop}

private def extendedUniform (B : UniformPacketBounds A E) :
    UniformPacketBounds (extendFamilyComparisons A H diverges) E where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := B.threshold
  threshold_expressions := fun e he =>
    (B.threshold_expressions e he).imp fun _ h => ⟨List.mem_append_left _ h.1, h.2⟩
  coverage := B.coverage
  comparisons_diverge := B.comparisons_diverge
  raw_growth := B.raw_growth
  side_growth := B.side_growth
  background_raw_growth := B.background_raw_growth
  background_raw_side := B.background_raw_side
  background_jets := B.background_jets
  safe_columns := B.safe_columns
  transition := fun t ht =>
    ⟨(B.transition t ht).truncation, (B.transition t ht).truncation_terms,
      (B.transition t ht).evaluation, (B.transition t ht).estimate⟩
  joinPrecision := B.joinPrecision
  joinPrecision_positive := B.joinPrecision_positive
  fringePrecision := B.fringePrecision
  fringePrecision_positive := B.fringePrecision_positive
  background_join := B.background_join
  background_fringe := B.background_fringe
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources := B.sources
  source_count := B.source_count
  source_precision := B.source_precision
  source_prefactor := B.source_prefactor
  source_cost_lower := B.source_cost_lower

private def originalIndex {B : UniformPacketBounds A E}
    (s : PacketSourceIndex (extendedUniform (diverges := diverges) B)) : PacketSourceIndex B :=
  ⟨s.member, s.sign, s.band, s.atom, s.requested, s.word, s.word_requested, s.direction, s.index⟩

private def extendedLossData {B : UniformPacketBounds A E} (D : FixedSourceLossData A E B) :
    FixedSourceLossData (extendFamilyComparisons A H diverges) E (extendedUniform (diverges := diverges) B) where
  normalization := D.normalization
  joinWeight := D.joinWeight
  joinWeight_nonnegative := D.joinWeight_nonnegative
  joinReserve := D.joinReserve
  joinReserve_positive := D.joinReserve_positive
  joinReserve_lt_one := D.joinReserve_lt_one
  join_precision_room := fun s => D.join_precision_room (originalIndex s)

private theorem extendedLossBounds {B : UniformPacketBounds A E} {D : FixedSourceLossData A E B}
    {ε K₀ : ℝ} {G : RateThreshold m} (loss : NumericalSourceLossBounds A E B D ε K₀ G) :
    NumericalSourceLossBounds (extendFamilyComparisons A H diverges) E (extendedUniform (diverges := diverges) B)
      (extendedLossData (diverges := diverges) D) ε K₀ G where
  cost_large s := loss.cost_large (originalIndex s)
  cutoff_raw_loss s := loss.cutoff_raw_loss (originalIndex s)
  cutoff_background_raw_loss s := loss.cutoff_background_raw_loss (originalIndex s)
  cutoff_background_loss s := loss.cutoff_background_loss (originalIndex s)
  cutoff_rule_loss s := loss.cutoff_rule_loss (originalIndex s)
  cutoff_normalization_loss s := loss.cutoff_normalization_loss (originalIndex s)
  cutoff_scale_loss s := loss.cutoff_scale_loss (originalIndex s)
  join_normalization_loss s := loss.join_normalization_loss (originalIndex s)
  later_join_normalization_loss s := loss.later_join_normalization_loss (originalIndex s)
  join_factor_loss s := loss.join_factor_loss (originalIndex s)

/-- Keep the exact numerical thresholds, sources and evaluations when
adjoining additional comparisons to the underlying output family. -/
def extendBoundsFamily (B : DifferentiatedPacketBounds A E) (H : RateThreshold m)
    (diverges : ∀ i e, e ∈ H.comparisons → Tendsto (e.1.eval (A.test i).path) atTop atTop) :
    DifferentiatedPacketBounds (extendFamilyComparisons A H diverges) E where
  toUniformPacketBounds := extendedUniform B.toUniformPacketBounds
  fixedSourceLossData := extendedLossData B.fixedSourceLossData
  sourceLossEvent := by
    intro ε positive
    obtain ⟨K₀, G, comparisons, tail⟩ := B.sourceLossEvent ε positive
    refine ⟨K₀, G, fun e he => (comparisons e he).imp fun _ h => ⟨List.mem_append_left _ h.1, h.2⟩,
      fun K H hK hH => ?_⟩
    exact ⟨(tail K H hK hH).1, fun h => extendedLossBounds ((tail K H hK hH).2 h)⟩
  background_transition := fun l sign j t ht matchAt =>
    let T := B.background_transition l sign j t ht matchAt
    ⟨T.truncation, T.cutoff_positive, T.truncation_terms, T.evaluation, T.estimate, T.zero_child⟩
  background_label_transition := fun l sign j α t ht nonzero use =>
    let T := B.background_label_transition l sign j α t ht nonzero use
    ⟨T.truncation, T.truncation_terms, T.evaluation, T.estimate⟩
  differentiated_background_join := B.differentiated_background_join

end Bounds

variable {core : PacketCore Tag F n b}

/-- Ordinary derivative growth throughout the working rooms from a
common threshold in rate and gap comparisons. -/
def RateGapOrdinaryGrowth (A : ControlledPacketTests F b R ι) : Prop :=
  ∃ H, CommonFar A H ∧ OrdinaryRoomGrowth A.test H

def rateGapInput (A : ControlledPacketTests F b R ι) (G : RateThreshold m)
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

theorem rateGapInput_rates (A : ControlledPacketTests F b R ι) {G : RateThreshold m}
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

def restoreResponse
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

theorem restoreResponse_growth
    (O : FlagPacketResponse (rateGapInput A G rates growth) seed)
    (L : PacketRequest m n k b) (constant : ℝ)
    (paid : PacketLabelGrowth O.family O.evaluation L constant) :
    PacketLabelGrowth (restoreResponse O).family (restoreResponse O).evaluation L constant := by
  obtain ⟨H, comparison, estimates⟩ := paid
  refine ⟨H, fun e he => (comparison e he).imp fun _ h => ⟨List.mem_append_left _ h.1, h.2⟩, ?_⟩
  exact ⟨estimates.raw_growth, estimates.side_growth,
    estimates.background_raw_growth, estimates.background_raw_side⟩

end Restore

#print axioms rateGapInput
end Hilbert16.CleanRoom.RateFamilyPreparation
