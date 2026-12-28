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
import Hilbert16.CleanRoom.SectionBounds
import Hilbert16.CleanRoom.SectionFormulas
import Hilbert16.CleanRoom.SectionRequests
import Hilbert16.CleanRoom.SectionRuleBounds
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.OrdinaryProducers.SectionJet
import Hilbert16.OrdinaryProducers.SectionPlan
/-! # Differentiated bounds on the zero section

Differentiated bounds of old evaluations along a pushed family restrict to differentiated bounds
of the restricted evaluations along the family, with the same normalizations, join weight and
reserve, background transitions and joins. Every restricted source is an old source with the same
cost, so the losses of the old factors at it are the old losses of the embedded words. The cutoff
factor of a restricted source is the visible rule, whose jets along the finitely many requested
words are bounded once and for all; the additive loss constant absorbs this bound.
Source: `03-separation.tex:132–147,174–205`; `04-calculus.tex:59–70,141–158,407–429,1089–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionLaw

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OrdinaryProducers

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {C : PacketCore Tag F (n + 1) 0}

theorem sectionMechanism_joinIndex {j : Fin m} (M : SourceMechanism C j) :
    (sectionMechanism M).joinIndex = M.joinIndex := by
  cases M <;> rfl

variable {W : PacketRequest m (n + 1) k (0 : Space (n + 1))} {ι : Type} {reqs : List (Set (ComplexSpace n))}
  (A : ControlledPacketTests F (0 : Space n) (sectionRequest W reqs) ι)
  (E : ∀ i, PacketEvaluation C ((pushFamily A).test i))

section Sources

variable {A E} {U : UniformPacketBounds (pushFamily A) E}

/-- The old source of a restricted source. -/
def oldSource (s : PacketSourceIndex (sectionUniformBounds A E U)) : PacketSourceIndex U where
  member := s.member
  sign := s.sign
  band := s.band
  atom := oldAtom s.atom
  requested := requested_old s.requested
  word := s.word.map (embedZeroSectionSlot n k)
  word_requested := embed_mem s.word_requested
  direction := sectionDirection s.direction
  index := s.index

theorem oldSource_term (s : PacketSourceIndex (sectionUniformBounds A E U)) :
    s.term = sectionSource (oldSource s).term := rfl

theorem joinIndex_oldSource (s : PacketSourceIndex (sectionUniformBounds A E U)) :
    s.term.mechanism.joinIndex = (oldSource s).term.mechanism.joinIndex :=
  sectionMechanism_joinIndex _

/-- An active point of a restricted source is an active point of its old source, and there are
inputs. -/
theorem active_oldSource {s : PacketSourceIndex (sectionUniformBounds A E U)} {z : ℂ}
    (hz : z ∈ s.active) : 0 < n + k ∧ z ∈ (oldSource s).active := by
  obtain ⟨hreg, hval⟩ := hz
  change (if 0 < n + k then (oldSource s).term.value else 0) z ≠ 0 at hval
  by_cases hpos : 0 < n + k
  · rw [if_pos hpos] at hval
    rw [section_sourceRegion] at hreg
    exact ⟨hpos, hreg, hval⟩
  · rw [if_neg hpos] at hval
    exact absurd rfl hval

end Sources

/-! ### Fixed loss data -/

section Data

variable {A E} {U : UniformPacketBounds (pushFamily A) E}

/-- The normalizations restrict; the join weight and reserve are kept. -/
def sectionFixedData (D : FixedSourceLossData (pushFamily A) E U) :
    FixedSourceLossData A (sectionEvaluations A E) (sectionUniformBounds A E U) where
  normalization i sign r hr := FormulaEvaluation.recast (sectionFormula_normalization _ _ _)
    (sectionFormulaEvaluation (E i) (plain_normalization _ _ _) (D.normalization i sign r hr))
  joinWeight := D.joinWeight
  joinWeight_nonnegative := D.joinWeight_nonnegative
  joinReserve := D.joinReserve
  joinReserve_positive := D.joinReserve_positive
  joinReserve_lt_one := D.joinReserve_lt_one
  join_precision_room s j hj := D.join_precision_room (oldSource s) j ((joinIndex_oldSource s).symm.trans hj)

theorem sectionFixedData_normalization_jet (D : FixedSourceLossData (pushFamily A) E U) (i : ι)
    (sign : Bool) (r : NormalizationRequest m) (hr : r ∈ (sectionRequest W reqs).normalizations)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((sectionFixedData D).normalization i sign r hr).jet word z =
      (D.normalization i sign r hr).jet (word.map (embedZeroSectionSlot n k)) z := by
  change (FormulaEvaluation.recast _ _).jet word z = _
  rw [FormulaEvaluation.recast_jet]
  rfl

theorem sectionJoinFactors {i : ι} {j : Fin m} {z : ℂ} {V : ℝ}
    (h : JoinFactorsBoundedAt (pushFamily A) E i j z V) :
    JoinFactorsBoundedAt A (sectionEvaluations A E) i j z V :=
  ⟨fun sign l α hjl hα word hw hz hd => h.1 sign l α hjl hα _ (embed_mem hw) hz hd,
    fun sign l α l' hjl hl word hw hz hd hdom => h.2.1 sign l α l' hjl hl _ (embed_mem hw) hz hd hdom,
    fun sign l l' hjl word hw hz => h.2.2.1 sign l l' hjl _ (embed_mem hw) hz,
    fun sign l l' hjl hll hz => h.2.2.2 sign l l' hjl hll hz⟩

/-- The numerical losses restrict at the same level, at a constant which bounds the rule's jets. -/
theorem sectionNumericalLoss (D : FixedSourceLossData (pushFamily A) E U) {ε K K' Kr : ℝ}
    {H : RateThreshold m}
    (hrule : ∀ word ∈ (sectionRequest W reqs).derivatives, ∀ x,
      logPlusNorm (complexIndependentJet word (visibleRule (n + k)) x) ≤ Kr)
    (hK : K ≤ K') (hr : Kr ≤ K') (L : NumericalSourceLossBounds (pushFamily A) E U D ε K H) :
    NumericalSourceLossBounds A (sectionEvaluations A E) (sectionUniformBounds A E U)
      (sectionFixedData D) ε K' H where
  cost_large s z hz hready := L.cost_large (oldSource s) z (active_oldSource hz).2 hready
  cutoff_raw_loss s hs sign α word hw z hz hready hdem hdom :=
    (L.cutoff_raw_loss (oldSource s) ((joinIndex_oldSource s).symm.trans hs) sign α _ (embed_mem hw) z
      (active_oldSource hz).2 hready hdem hdom).trans (add_le_add le_rfl hK)
  cutoff_background_raw_loss s hs sign j α l hl word hw z hz hready hdem hdom :=
    (L.cutoff_background_raw_loss (oldSource s) ((joinIndex_oldSource s).symm.trans hs) sign j α l hl _
      (embed_mem hw) z (active_oldSource hz).2 hready hdem hdom).trans (add_le_add le_rfl hK)
  cutoff_background_loss s hs l word hw z hz hready :=
    (L.cutoff_background_loss (oldSource s) ((joinIndex_oldSource s).symm.trans hs) l _ (embed_mem hw) z
      (active_oldSource hz).2 hready).trans (add_le_add le_rfl hK)
  cutoff_rule_loss s c r hr' hd hl cos hc _ word hw z hz hready := by
    have hcost := L.cost_large (oldSource s) z (active_oldSource hz).2 hready
    have hjet := hrule word hw ((A.test s.member).input z)
    change logPlusNorm (complexIndependentJet word (visibleRule (n + k)) ((A.test s.member).input z)) ≤
      ε * (oldSource s).term.cost z + K'
    linarith
  cutoff_normalization_loss s hs r hr' hband word hw z hz hready := by
    rw [sectionFixedData_normalization_jet]
    exact (L.cutoff_normalization_loss (oldSource s) ((joinIndex_oldSource s).symm.trans hs) r hr' hband _
      (embed_mem hw) z (active_oldSource hz).2 hready).trans (add_le_add le_rfl hK)
  cutoff_scale_loss s hs sign j l hjl z hz hready hroom :=
    (L.cutoff_scale_loss (oldSource s) ((joinIndex_oldSource s).symm.trans hs) sign j l hjl z
      (active_oldSource hz).2 hready hroom).trans (add_le_add le_rfl hK)
  join_normalization_loss s j hj r hr' hband word hw z hz hready hcollar := by
    rw [sectionFixedData_normalization_jet]
    exact (L.join_normalization_loss (oldSource s) j ((joinIndex_oldSource s).symm.trans hj) r hr' hband _
      (embed_mem hw) z (active_oldSource hz).2 hready hcollar).trans (add_le_add le_rfl hK)
  later_join_normalization_loss s j hj r hr' hband word hw z hz hready hroom := by
    rw [sectionFixedData_normalization_jet]
    exact (L.later_join_normalization_loss (oldSource s) j ((joinIndex_oldSource s).symm.trans hj) r hr'
      hband _ (embed_mem hw) z (active_oldSource hz).2 hready hroom).trans (add_le_add le_rfl hK)
  join_factor_loss s j hj z hz hready :=
    (sectionJoinFactors (L.join_factor_loss (oldSource s) j ((joinIndex_oldSource s).symm.trans hj) z
      (active_oldSource hz).2 hready)).mono (add_le_add le_rfl hK)

/-- The loss tails restrict, with a larger additive constant. -/
theorem sectionLossEvent (D : FixedSourceLossData (pushFamily A) E U)
    (ev : FixedSourceLossEvent (pushFamily A) E U D) :
    FixedSourceLossEvent A (sectionEvaluations A E) (sectionUniformBounds A E U) (sectionFixedData D) := by
  intro ε hε
  obtain ⟨Kr, -, hrule⟩ := visibleRule_logPlusNorm_le (n + k) (sectionRequest W reqs).derivatives
  obtain ⟨K₀, H₀, hH₀, hall⟩ := ev ε hε
  refine ⟨max K₀ Kr, H₀, hH₀, fun K H hK hH => ?_⟩
  obtain ⟨hK0, hL⟩ := hall K H (le_of_max_le_left hK) hH
  exact ⟨hK0, fun hc => sectionNumericalLoss D hrule le_rfl (le_of_max_le_right hK) (hL hc)⟩

end Data

/-! ### Background transitions -/

section Background

variable {A E}

/-- A background transition of the pushed family restricts. -/
def sectionBackgroundTransition {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (tr : UniformBackgroundTransition (pushFamily A) E l sign j M H K) :
    UniformBackgroundTransition A (sectionEvaluations A E) l sign j M H K where
  truncation := pullbackPrefixTruncation tr.truncation
  cutoff_positive := tr.cutoff_positive
  truncation_terms := tr.truncation_terms
  evaluation i := FormulaEvaluation.recast (sectionFormula_backgroundTransition _ _ _ _)
    (sectionFormulaEvaluation (E i) (plain_backgroundTransition _ _ _ _) (tr.evaluation i))
  estimate := by
    intro i word hw z hz
    rw [FormulaEvaluation.recast_jet]
    exact tr.estimate i _ (embed_mem hw) z hz
  zero_child i h word hw z hz := tr.zero_child i h _ (embed_mem hw) z hz

/-- A background label transition of the pushed family restricts. -/
def sectionBackgroundLabelTransition {l : Fin m} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    {H : RateThreshold m} {K : ℝ}
    (tr : UniformBackgroundLabelTransition (pushFamily A) E l sign j α M H K) :
    UniformBackgroundLabelTransition A (sectionEvaluations A E) l sign j α M H K where
  truncation := pullbackPrefixTruncation tr.truncation
  truncation_terms := tr.truncation_terms
  evaluation i := FormulaEvaluation.recast (sectionFormula_backgroundLabelTransition _ _ _ _ _)
    (sectionFormulaEvaluation (E i) (plain_backgroundLabelTransition _ _ _ _ _) (tr.evaluation i))
  estimate := by
    intro i word hw z hz
    rw [FormulaEvaluation.recast_jet]
    exact tr.estimate i _ (embed_mem hw) z hz

end Background

/-- Differentiated bounds of the pushed family restrict to the family.
Source: `03-separation.tex:132–147,174–205`; `04-calculus.tex:59–70,141–158,407–429,1089–1105`. -/
def sectionDifferentiatedBounds (B : DifferentiatedPacketBounds (pushFamily A) E) :
    DifferentiatedPacketBounds A (sectionEvaluations A E) where
  toUniformPacketBounds := sectionUniformBounds A E B.toUniformPacketBounds
  fixedSourceLossData := sectionFixedData B.fixedSourceLossData
  sourceLossEvent := sectionLossEvent B.fixedSourceLossData B.sourceLossEvent
  background_transition l sign j t ht hm :=
    sectionBackgroundTransition (B.background_transition l sign j t ht hm)
  background_label_transition l sign j α t ht hα hreq :=
    sectionBackgroundLabelTransition (B.background_label_transition l sign j α t ht hα hreq)
  differentiated_background_join i sign j h l word hw z hz hready :=
    B.differentiated_background_join i sign j h l _ (embed_mem hw) z hz hready

#print axioms sectionFixedData
#print axioms sectionLossEvent
#print axioms sectionDifferentiatedBounds

end Hilbert16.CleanRoom.SectionLaw
