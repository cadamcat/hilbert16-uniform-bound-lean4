import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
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
import Hilbert16.CleanRoom.PassiveCut
import Hilbert16.OrdinaryPacketPackages.Affine.Bounds
import Hilbert16.OrdinaryPacketPackages.Affine.DifferentiatedData
import Hilbert16.OrdinaryPacketPackages.Affine.Formulas
import Hilbert16.OrdinaryPacketPackages.Passive.Atoms
import Hilbert16.OrdinaryPacketPackages.Passive.Bounds
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Responses
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveFormulaFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveGrowthFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveLossFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveSourceFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveTransitionFacts
/-! # Lifted bounds of a family of a working request in a room

The differentiated bounds of the projection of a family lift to the family itself, with the same
constants, thresholds, truncations, sources and numerical loss tails. Every estimate is the one of
the passive library for the family read as a passive lift of its projection in a large tube room:
the tests, the evaluations and the bounds are the same, only the room of the request differs.
Source: `03-separation.tex:91–205`; `04-calculus.tex:90–158,407–429,1089–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PassiveLaw

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open scoped Topology

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n} {r : Space q}
  {P : RealPacketField Tag F n b} {R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
  {O : OrdinaryRoom (n + q) (Fin.append b r)} {ι : Type}
  (hO : RoomOver O W) (hW : WordsOver R W)
  (A : ControlledPacketTests F (Fin.append b r) (roomRequest r R W O) ι)
  (E : ∀ i, PacketEvaluation P.core ((cutPushFamily hO A).test i))

/-- An old evaluation of the old formula of a pure formula, lifted along a member; its jets are the lifted jets. -/
def liftFormula (i : ι) (f : Hilbert16.Blueprint.PacketFormula (passiveCore P q r)) (hf : PureFormula f) {D : Set ℂ}
    (V : FormulaEvaluation (E i) (passiveOldFormula f) D) :
    FormulaEvaluation (liftEvaluation hO (E i)) f D where
  atom_domains := (passiveFormulaFacts P q r).atom_domains ((libraryLift hO hW A).lift i) (E i) f hf V
  jet := passiveLiftedJet n q k V.jet
  local_formula := (passiveFormulaFacts P q r).local_formula ((libraryLift hO hW A).lift i) (E i) f hf V

/-- An old source weighted by `c` as a source of the lifted evaluation. -/
def liftSource (i : ι) {sign : Bool} {j : Fin m} {H : RateThreshold m} (c : ℂ) (hc : ‖c‖ ≤ 1)
    (S : PacketSource (E i) sign j H) : PacketSource (liftEvaluation hO (E i)) sign j H where
  mechanism := passiveMechanism r S.mechanism
  value z := c * S.value z
  support := (passiveSourceFacts P q r).support ((libraryLift hO hW A).lift i) (E i) S c
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := (passiveSourceFacts P q r).cost_comparison ((libraryLift hO hW A).lift i) (E i) S c
  cost_positive := (passiveSourceFacts P q r).cost_positive S c
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := (passiveSourceFacts P q r).estimate S c hc

/-- The old decomposition of the old word and direction, weighted, as a decomposition of the lifted defect. -/
def liftDecomposition (i : ι) {sign : Bool} {j : Fin m} {a : PacketAtom (passiveCore P q r)}
    {w : List (ComplexDerivativeSlot ((n + q) + k))} {d : DefectDirection ((n + q) + k)} {H : RateThreshold m}
    (S : SourceDecomposition (E i) sign j (passiveOldAtom a) (passiveOldWord n q k w) (passiveOldDirection n q k d) H) :
    SourceDecomposition (liftEvaluation hO (E i)) sign j a w d H where
  count := S.count
  source s := liftSource hO hW A E i (passiveDefectWeight n q k w d) ((passiveSourceFacts P q r).weight_le w d)
    (S.source s)
  atom_domain := (passiveSourceFacts P q r).atom_domain ((libraryLift hO hW A).lift i) (E i) a S.atom_domain
  exact_sum := (passiveSourceFacts P q r).exact_sum ((libraryLift hO hW A).lift i) (E i) S
  root_count := S.root_count

/-- A lifted uniform transition: the old truncation, the lifted evaluations. -/
def liftTransition {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (T : UniformTransition (cutPushFamily hO A) E t H K) (hK : 0 < K) :
    UniformTransition A (fun i => liftEvaluation hO (E i)) t H K where
  truncation := passiveTruncation r T.truncation
  truncation_terms := T.truncation_terms
  evaluation i := liftFormula hO hW A E i _ (pure_transition _ _ _ _)
    (castFormulaEvaluation ((passiveFormulaFacts P q r).transition _ _ _ _).symm
      ((T.evaluation i).restrict fun z hz =>
        ⟨hz.1, (sub_le_sub_right ((libraryLift hO hW A).lift i).anchor_eq.le W.backstep).trans hz.2.1, hz.2.2⟩))
  estimate := (passiveTransitionFacts (libraryLift hO hW A) E).transition T hK

/-- The uniform bounds of the projection, lifted to the family with the same constants and sources. -/
def liftUniformBounds (U : UniformPacketBounds (cutPushFamily hO A) E) :
    UniformPacketBounds A (fun i => liftEvaluation hO (E i)) where
  constant := U.constant
  constant_positive := U.constant_positive
  threshold := U.threshold
  threshold_expressions := U.threshold_expressions
  coverage := fun i z hz => U.coverage i z
    ⟨(sub_le_sub_right ((libraryLift hO hW A).lift i).anchor_eq.le W.backstep).trans hz.1, hz.2⟩
  comparisons_diverge := U.comparisons_diverge
  raw_growth := (passiveGrowthFacts (libraryLift hO hW A) E U).raw_growth
  side_growth := (passiveGrowthFacts (libraryLift hO hW A) E U).side_growth
  background_raw_growth := (passiveGrowthFacts (libraryLift hO hW A) E U).background_raw_growth
  background_raw_side := (passiveGrowthFacts (libraryLift hO hW A) E U).background_raw_side
  background_jets := (passiveGrowthFacts (libraryLift hO hW A) E U).background_jets
  safe_columns i a ha hr := by
    obtain ⟨u, hu, hs⟩ := (passiveGrowthFacts (libraryLift hO hW A) E U).safe_columns i a ha hr
    exact ⟨u, hu, ⟨hs.growth, hs.entering, hs.background_growth, hs.background_entering⟩⟩
  transition t ht := liftTransition hO hW A E (U.transition t ht) U.constant_positive
  joinPrecision := U.joinPrecision
  joinPrecision_positive := U.joinPrecision_positive
  fringePrecision := U.fringePrecision
  fringePrecision_positive := U.fringePrecision_positive
  background_join := (passiveGrowthFacts (libraryLift hO hW A) E U).background_join
  background_fringe := (passiveGrowthFacts (libraryLift hO hW A) E U).background_fringe
  sourceCount := U.sourceCount
  sourcePrecision := U.sourcePrecision
  sourcePrecision_positive := U.sourcePrecision_positive
  sources i sign j a ha word hw d := liftDecomposition hO hW A E i
    (U.sources i sign j (passiveOldAtom a) ((passiveSourceFacts P q r).requested R ha)
      (passiveOldWord n q k word) ((passiveSourceFacts P q r).words (libraryLift hO hW A) word hw)
      (passiveOldDirection n q k d))
  source_count i sign j a ha word hw d := U.source_count i sign j _ _ _ _ _
  source_precision i sign j a ha word hw d s := U.source_precision i sign j _ _ _ _ _ s
  source_prefactor i sign j a ha word hw d s := U.source_prefactor i sign j _ _ _ _ _ s
  source_cost_lower i sign j a ha word hw d s := U.source_cost_lower i sign j _ _ _ _ _ s

/-- A source index of the lifted bounds of the family as one of the library's lifted bounds. -/
def toLibraryIndex {U : UniformPacketBounds (cutPushFamily hO A) E} (s : PacketSourceIndex (liftUniformBounds hO hW A E U)) :
    PacketSourceIndex (passiveLiftUniformBounds (libraryLift hO hW A) E U) :=
  ⟨s.member, s.sign, s.band, s.atom, s.requested, s.word, s.word_requested, s.direction, s.index⟩

/-- The lifted normalization and join data. -/
def liftFixedSourceLossData (DB : DifferentiatedPacketBounds (cutPushFamily hO A) E) :
    FixedSourceLossData A (fun i => liftEvaluation hO (E i)) (liftUniformBounds hO hW A E DB.toUniformPacketBounds) where
  normalization := fun i sign ν hν => liftFormula hO hW A E i _ (pure_normalization _ _ _)
    (castFormulaEvaluation ((passiveFormulaFacts P q r).normalization _ _ _).symm (DB.normalization i sign ν hν))
  joinWeight := DB.joinWeight
  joinWeight_nonnegative := DB.joinWeight_nonnegative
  joinReserve := DB.joinReserve
  joinReserve_positive := DB.joinReserve_positive
  joinReserve_lt_one := DB.joinReserve_lt_one
  join_precision_room s j hj :=
    (passiveLossFacts (libraryLift hO hW A) E DB).join_precision_room (toLibraryIndex hO hW A E s) j hj

/-- Numerical loss bounds of the library lift are those of the lifted bounds of the family. -/
theorem liftLossBounds (DB : DifferentiatedPacketBounds (cutPushFamily hO A) E) {ε K : ℝ} {H : RateThreshold m}
    (h : NumericalSourceLossBounds (libraryLift hO hW A).family ((libraryLift hO hW A).evaluation E)
      (passiveLiftUniformBounds (libraryLift hO hW A) E DB.toUniformPacketBounds)
      (passiveLiftFixedSourceLossData (libraryLift hO hW A) E DB
        (passiveLossFacts (libraryLift hO hW A) E DB).join_precision_room) ε K H) :
    NumericalSourceLossBounds A (fun i => liftEvaluation hO (E i)) (liftUniformBounds hO hW A E DB.toUniformPacketBounds)
      (liftFixedSourceLossData hO hW A E DB) ε K H where
  cost_large s := h.cost_large (toLibraryIndex hO hW A E s)
  cutoff_raw_loss s := h.cutoff_raw_loss (toLibraryIndex hO hW A E s)
  cutoff_background_raw_loss s := h.cutoff_background_raw_loss (toLibraryIndex hO hW A E s)
  cutoff_background_loss s := h.cutoff_background_loss (toLibraryIndex hO hW A E s)
  cutoff_rule_loss s := h.cutoff_rule_loss (toLibraryIndex hO hW A E s)
  cutoff_normalization_loss s := h.cutoff_normalization_loss (toLibraryIndex hO hW A E s)
  cutoff_scale_loss s := h.cutoff_scale_loss (toLibraryIndex hO hW A E s)
  join_normalization_loss s := h.join_normalization_loss (toLibraryIndex hO hW A E s)
  later_join_normalization_loss s := h.later_join_normalization_loss (toLibraryIndex hO hW A E s)
  join_factor_loss s := h.join_factor_loss (toLibraryIndex hO hW A E s)

/-- A lifted background transition. -/
def liftBackgroundTransition {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (T : UniformBackgroundTransition (cutPushFamily hO A) E l sign j M H K) (hK : 0 < K) :
    UniformBackgroundTransition A (fun i => liftEvaluation hO (E i)) l sign j M H K where
  truncation := passiveTruncation r T.truncation
  cutoff_positive := T.cutoff_positive
  truncation_terms := T.truncation_terms
  evaluation i := liftFormula hO hW A E i _ (pure_backgroundTransition _ _ _ _)
    (castFormulaEvaluation ((passiveFormulaFacts P q r).backgroundTransition _ _ _ _).symm
      ((T.evaluation i).restrict fun z hz =>
        ⟨hz.1, (sub_le_sub_right ((libraryLift hO hW A).lift i).anchor_eq.le W.backstep).trans hz.2.1, hz.2.2⟩))
  estimate := (passiveTransitionFacts (libraryLift hO hW A) E).background T hK
  zero_child := (passiveTransitionFacts (libraryLift hO hW A) E).background_zero_child T

/-- A lifted background-label transition. -/
def liftBackgroundLabelTransition {l : Fin m} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    {H : RateThreshold m} {K : ℝ} (T : UniformBackgroundLabelTransition (cutPushFamily hO A) E l sign j α M H K)
    (hK : 0 < K) : UniformBackgroundLabelTransition A (fun i => liftEvaluation hO (E i)) l sign j α M H K where
  truncation := passiveTruncation r T.truncation
  truncation_terms := T.truncation_terms
  evaluation i := liftFormula hO hW A E i _ (pure_backgroundLabelTransition _ _ _ _ _)
    (castFormulaEvaluation ((passiveFormulaFacts P q r).backgroundLabelTransition _ _ _ _ _).symm
      ((T.evaluation i).restrict fun z hz =>
        ⟨hz.1, (sub_le_sub_right ((libraryLift hO hW A).lift i).anchor_eq.le W.backstep).trans hz.2.1, hz.2.2⟩))
  estimate := (passiveTransitionFacts (libraryLift hO hW A) E).label T hK

/-- The differentiated bounds of the projection, lifted to the family. -/
def liftDifferentiatedBounds (DB : DifferentiatedPacketBounds (cutPushFamily hO A) E) :
    DifferentiatedPacketBounds A (fun i => liftEvaluation hO (E i)) :=
  { liftUniformBounds hO hW A E DB.toUniformPacketBounds with
    fixedSourceLossData := liftFixedSourceLossData hO hW A E DB
    sourceLossEvent := fun ε hε => by
      obtain ⟨K₀, H₀, hcomp, htail⟩ := (passiveLossFacts (libraryLift hO hW A) E DB).sourceLossEvent ε hε
      exact ⟨K₀, H₀, hcomp, fun K H hK hH =>
        ⟨(htail K H hK hH).1, fun hc => liftLossBounds hO hW A E DB ((htail K H hK hH).2 hc)⟩⟩
    background_transition := fun l sign j t ht matchAt =>
      liftBackgroundTransition hO hW A E (DB.background_transition l sign j t ht matchAt) DB.constant_positive
    background_label_transition := fun l sign j α t ht hα hl =>
      liftBackgroundLabelTransition hO hW A E (DB.background_label_transition l sign j α t ht hα hl)
        DB.constant_positive
    differentiated_background_join := (passiveLossFacts (libraryLift hO hW A) E DB).differentiated_background_join }

#print axioms liftUniformBounds
#print axioms liftLossBounds
#print axioms liftDifferentiatedBounds

end Hilbert16.CleanRoom.PassiveLaw
