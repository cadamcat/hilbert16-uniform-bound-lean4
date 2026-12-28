import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Extending the family comparisons of a numerical response

The working family can retain additional tests of readiness while its
differentiated bounds and loss thresholds keep their original numerical
comparisons. Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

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

theorem extendBoundsFamily_numericalSourceLosses (B : DifferentiatedPacketBounds A E)
    (loss : NumericalSourceLossesOn E B) :
    NumericalSourceLossesOn (A := extendFamilyComparisons A H diverges) E (extendBoundsFamily B H diverges) := by
  intro ε positive
  obtain ⟨K₀, G, positiveK, numerical, losses⟩ := loss ε positive
  exact ⟨K₀, G, positiveK, numerical, extendedLossBounds losses⟩

end Bounds

#print axioms extendFamilyComparisons
#print axioms extendBoundsFamily
#print axioms extendBoundsFamily_numericalSourceLosses

end Hilbert16.CleanRoom
