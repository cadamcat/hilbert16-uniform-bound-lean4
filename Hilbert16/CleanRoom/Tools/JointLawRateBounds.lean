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
import Hilbert16.CleanRoom.Calculus.FrameRateLosses
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Bounds on the rate and gap inequalities of a family

The bounds of a scalar on a controlled family with its rate and gap comparisons only are bounds on the family with its
full list of comparisons: the tests, evaluations, sources, thresholds and truncations are unchanged.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:46–77,95–127,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.CleanRoom.RateFamilyPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι} {G : RateThreshold m}
  {rates : CommonFar A G} {growth : OrdinaryRoomGrowth A.test G}

local notation "Base" => rateGapInput A G rates growth

/-- The comparisons of the rate and gap family are comparisons of the family. -/
theorem rateGapInput_named (e : RateExpression m) (h : ∃ t ∈ (Base).threshold.comparisons, e = t.1) :
    ∃ t ∈ A.threshold.comparisons, e = t.1 := by
  obtain ⟨t, used, same⟩ := h
  exact (same.symm ▸ rateGapInput_rates A rates growth t used).mem_threshold A

section Bounds

variable {K : PacketCore Tag F n b} {E : ∀ i, PacketEvaluation K (A.test i)}

/-- The uniform bounds on the rate and gap family. -/
def namedUniform (B : UniformPacketBounds (Base) E) : UniformPacketBounds A E where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := B.threshold
  threshold_expressions := fun e he => rateGapInput_named e.1 (B.threshold_expressions e he)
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

/-- A source index read on the rate and gap family. -/
def ratedIndex {B : UniformPacketBounds (Base) E} (s : PacketSourceIndex (namedUniform B)) :
    PacketSourceIndex B :=
  ⟨s.member, s.sign, s.band, s.atom, s.requested, s.word, s.word_requested, s.direction, s.index⟩

/-- The fixed data of the source losses on the rate and gap family. -/
def namedLossData {B : UniformPacketBounds (Base) E} (D : FixedSourceLossData (Base) E B) :
    FixedSourceLossData A E (namedUniform B) where
  normalization := D.normalization
  joinWeight := D.joinWeight
  joinWeight_nonnegative := D.joinWeight_nonnegative
  joinReserve := D.joinReserve
  joinReserve_positive := D.joinReserve_positive
  joinReserve_lt_one := D.joinReserve_lt_one
  join_precision_room := fun s => D.join_precision_room (ratedIndex s)

theorem namedLossBounds {B : UniformPacketBounds (Base) E} {D : FixedSourceLossData (Base) E B}
    {ε c : ℝ} {H : RateThreshold m} (loss : NumericalSourceLossBounds (Base) E B D ε c H) :
    NumericalSourceLossBounds A E (namedUniform B) (namedLossData D) ε c H where
  cost_large s := loss.cost_large (ratedIndex s)
  cutoff_raw_loss s := loss.cutoff_raw_loss (ratedIndex s)
  cutoff_background_raw_loss s := loss.cutoff_background_raw_loss (ratedIndex s)
  cutoff_background_loss s := loss.cutoff_background_loss (ratedIndex s)
  cutoff_rule_loss s := loss.cutoff_rule_loss (ratedIndex s)
  cutoff_normalization_loss s := loss.cutoff_normalization_loss (ratedIndex s)
  cutoff_scale_loss s := loss.cutoff_scale_loss (ratedIndex s)
  join_normalization_loss s := loss.join_normalization_loss (ratedIndex s)
  later_join_normalization_loss s := loss.later_join_normalization_loss (ratedIndex s)
  join_factor_loss s := loss.join_factor_loss (ratedIndex s)

/-- The bounds on the rate and gap family, with the same thresholds, sources and truncations. -/
def namedBounds (B : DifferentiatedPacketBounds (Base) E) : DifferentiatedPacketBounds A E where
  toUniformPacketBounds := namedUniform B.toUniformPacketBounds
  fixedSourceLossData := namedLossData B.fixedSourceLossData
  sourceLossEvent := by
    intro ε positive
    obtain ⟨c, H, names, tail⟩ := B.sourceLossEvent ε positive
    refine ⟨c, H, fun e he => rateGapInput_named e.1 (names e he), fun c' H' hc hH => ?_⟩
    exact ⟨(tail c' H' hc hH).1, fun h => namedLossBounds ((tail c' H' hc hH).2 h)⟩
  background_transition := fun l sign j t ht matchAt =>
    let T := B.background_transition l sign j t ht matchAt
    ⟨T.truncation, T.cutoff_positive, T.truncation_terms, T.evaluation, T.estimate, T.zero_child⟩
  background_label_transition := fun l sign j α t ht nonzero use =>
    let T := B.background_label_transition l sign j α t ht nonzero use
    ⟨T.truncation, T.truncation_terms, T.evaluation, T.estimate⟩
  differentiated_background_join := B.differentiated_background_join

theorem namedGrowth {L : PacketRequest m n k b} {c : ℝ}
    (paid : PacketLabelGrowth (Base) E L c) : PacketLabelGrowth A E L c := by
  obtain ⟨H, names, estimates⟩ := paid
  exact ⟨H, fun e he => rateGapInput_named e.1 (names e he), estimates.raw_growth, estimates.side_growth,
    estimates.background_raw_growth, estimates.background_raw_side⟩

end Bounds

/-- Both lists of comparisons consist of rate and gap inequalities. -/
theorem rates_append {far : RateThreshold m} (numerical : CommonFar (Base) far) :
    CommonFar A ⟨(Base).threshold.comparisons ++ far.comparisons⟩ :=
  (rateGapInput_rates A rates growth).append numerical

#print axioms namedBounds
#print axioms namedLossBounds
#print axioms namedGrowth
#print axioms rates_append

end Hilbert16.CleanRoom.JointGrowth
