import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Bounds
import Hilbert16.OrdinaryPacketPackages.Affine.DifferentiatedData
import Hilbert16.OrdinaryPacketPackages.Affine.Formulas
import Hilbert16.OrdinaryPacketPackages.Passive.Atoms
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveFormulaFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveGrowthFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveSourceFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveTransitionFacts
/-!
# Uniform bounds of a lifted family

The uniform bounds of an old family carry over to a passive family lift
(`PassiveFamilyLift`) with the SAME constant, threshold, precisions, source
count and source data. The lifted transitions keep the old truncations
(`passiveTruncation`), so planned truncations are preserved literally; the
lifted source decompositions keep the old count and the old mechanisms, costs
and precisions, the old source values being weighted by `passiveDefectWeight`
(`0` for a defect along a passive slot). The old source index of a lifted
index is therefore a plain copy (`passiveOldIndex`).
Source: 03-separation.tex:91–205; 04-calculus.tex:90–158,1089–1144.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}

/-- An old evaluation of the old formula of a pure formula, lifted along an
extended test; its jets are the lifted old jets. -/
def passiveLiftFormulaEvaluation {b : Space n} {r : Space q} {P : RealPacketField Tag F n b}
    {W : PacketRequest m n k b} {U : PacketTest F n b W}
    {R : PacketRequest m (n + q) k (Fin.append b r)} (L : PassiveLift r U R)
    (E : PacketEvaluation P.core U) (f : PacketFormula (passiveCore P q r)) (hf : PureFormula f)
    {D : Set ℂ} (V : FormulaEvaluation E (passiveOldFormula f) D) :
    FormulaEvaluation (L.evaluation E) f D where
  atom_domains := (passiveFormulaFacts P q r).atom_domains L E f hf V
  jet := passiveLiftedJet n q k V.jet
  local_formula := (passiveFormulaFacts P q r).local_formula L E f hf V

/-- An old source weighted by `c` (`‖c‖ ≤ 1`), as a source of the lifted
evaluation: same mechanism, cost, precision and prefactor. -/
def passiveLiftSource {b : Space n} {r : Space q} {P : RealPacketField Tag F n b}
    {W : PacketRequest m n k b} {U : PacketTest F n b W}
    {R : PacketRequest m (n + q) k (Fin.append b r)} (L : PassiveLift r U R)
    (E : PacketEvaluation P.core U) {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (c : ℂ) (hc : ‖c‖ ≤ 1) (S : PacketSource E sign j H) :
    PacketSource (L.evaluation E) sign j H where
  mechanism := passiveMechanism r S.mechanism
  value z := c * S.value z
  support := (passiveSourceFacts P q r).support L E S c
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := (passiveSourceFacts P q r).cost_comparison L E S c
  cost_positive := (passiveSourceFacts P q r).cost_positive S c
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := (passiveSourceFacts P q r).estimate S c hc

/-- The old decomposition of the old word and direction, weighted, as a
decomposition of the lifted defect. -/
def passiveLiftDecomposition {b : Space n} {r : Space q} {P : RealPacketField Tag F n b}
    {W : PacketRequest m n k b} {U : PacketTest F n b W}
    {R : PacketRequest m (n + q) k (Fin.append b r)} (L : PassiveLift r U R)
    (E : PacketEvaluation P.core U) {sign : Bool} {j : Fin m}
    {a : PacketAtom (passiveCore P q r)} {w : List (ComplexDerivativeSlot ((n + q) + k))}
    {d : DefectDirection ((n + q) + k)} {H : RateThreshold m}
    (S : SourceDecomposition E sign j (passiveOldAtom a) (passiveOldWord n q k w)
      (passiveOldDirection n q k d) H) :
    SourceDecomposition (L.evaluation E) sign j a w d H where
  count := S.count
  source i := passiveLiftSource L E (passiveDefectWeight n q k w d)
    ((passiveSourceFacts P q r).weight_le w d) (S.source i)
  atom_domain := (passiveSourceFacts P q r).atom_domain L E a S.atom_domain
  exact_sum := (passiveSourceFacts P q r).exact_sum L E S
  root_count := S.root_count

section Family

variable {b : Space n} {r : Space q} {P : RealPacketField Tag F n b}
  {W : PacketRequest m n k b} {ι : Type} {B : ControlledPacketTests F b W ι}
  {R : PacketRequest m (n + q) k (Fin.append b r)}

/-- A lifted uniform transition: the old truncation, the lifted evaluations. -/
def passiveLiftTransition (L : PassiveFamilyLift r B R)
    (E : ∀ i, PacketEvaluation P.core (B.test i)) {t : TransitionRequest m}
    {H : RateThreshold m} {K : ℝ} (T : UniformTransition B E t H K) (hK : 0 < K) :
    UniformTransition L.family (L.evaluation E) t H K where
  truncation := passiveTruncation r T.truncation
  truncation_terms := T.truncation_terms
  evaluation i := passiveLiftFormulaEvaluation (L.lift i) (E i) _ (pure_transition _ _ _ _)
    (castFormulaEvaluation ((passiveFormulaFacts P q r).transition _ _ _ _).symm
      ((T.evaluation i).restrict fun z hz =>
        ⟨hz.1, (sub_le_sub_right (L.lift i).anchor_eq.le W.backstep).trans hz.2.1, hz.2.2⟩))
  estimate := (passiveTransitionFacts L E).transition T hK

/-- The uniform bounds of an old family, lifted to a passive family lift with
the same constants and sources. -/
def passiveLiftUniformBounds (L : PassiveFamilyLift r B R)
    (E : ∀ i, PacketEvaluation P.core (B.test i)) (U : UniformPacketBounds B E) :
    UniformPacketBounds L.family (L.evaluation E) where
  constant := U.constant
  constant_positive := U.constant_positive
  threshold := U.threshold
  threshold_expressions := U.threshold_expressions
  coverage := fun i z hz => U.coverage i z
    ⟨(sub_le_sub_right (L.lift i).anchor_eq.le W.backstep).trans hz.1, hz.2⟩
  comparisons_diverge := U.comparisons_diverge
  raw_growth := (passiveGrowthFacts L E U).raw_growth
  side_growth := (passiveGrowthFacts L E U).side_growth
  background_raw_growth := (passiveGrowthFacts L E U).background_raw_growth
  background_raw_side := (passiveGrowthFacts L E U).background_raw_side
  background_jets := (passiveGrowthFacts L E U).background_jets
  safe_columns := (passiveGrowthFacts L E U).safe_columns
  transition t ht := passiveLiftTransition L E (U.transition t ht) U.constant_positive
  joinPrecision := U.joinPrecision
  joinPrecision_positive := U.joinPrecision_positive
  fringePrecision := U.fringePrecision
  fringePrecision_positive := U.fringePrecision_positive
  background_join := (passiveGrowthFacts L E U).background_join
  background_fringe := (passiveGrowthFacts L E U).background_fringe
  sourceCount := U.sourceCount
  sourcePrecision := U.sourcePrecision
  sourcePrecision_positive := U.sourcePrecision_positive
  sources i sign j a ha word hw d := passiveLiftDecomposition (L.lift i) (E i)
    (U.sources i sign j (passiveOldAtom a) ((passiveSourceFacts P q r).requested R ha)
      (passiveOldWord n q k word) ((passiveSourceFacts P q r).words L word hw)
      (passiveOldDirection n q k d))
  source_count i sign j a ha word hw d := U.source_count i sign j _ _ _ _ _
  source_precision i sign j a ha word hw d s := U.source_precision i sign j _ _ _ _ _ s
  source_prefactor i sign j a ha word hw d s := U.source_prefactor i sign j _ _ _ _ _ s
  source_cost_lower i sign j a ha word hw d s := U.source_cost_lower i sign j _ _ _ _ _ s

/-- The old source index of a lifted source index. Its term is the lifted
source's old term: same member, band, cost, precision and lower cost; the
mechanism is `passiveMechanism` of the old one. -/
def passiveOldIndex (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (U : UniformPacketBounds B E) (s : PacketSourceIndex (passiveLiftUniformBounds L E U)) :
    PacketSourceIndex U where
  member := s.member
  sign := s.sign
  band := s.band
  atom := passiveOldAtom s.atom
  requested := (passiveSourceFacts P q r).requested R s.requested
  word := passiveOldWord n q k s.word
  word_requested := (passiveSourceFacts P q r).words L s.word s.word_requested
  direction := passiveOldDirection n q k s.direction
  index := s.index

/-- The lifted normalization and join data, fixed before every numerical
loss level on the same lifted source list.
Source: 03-separation.tex:187–204; 04-calculus.tex:101–127,407–489. -/
def passiveLiftFixedSourceLossData (L : PassiveFamilyLift r B R)
    (E : ∀ i, PacketEvaluation P.core (B.test i)) (DB : DifferentiatedPacketBounds B E)
    (join_room :
    ∀ (s : PacketSourceIndex (passiveLiftUniformBounds L E DB.toUniformPacketBounds)) j,
    s.term.mechanism.joinIndex = some j →
      DB.joinWeight * (L.family.test s.member).geometry.constant *
          (L.family.test s.member).geometry.epsilon j ≤
        DB.joinReserve * (s.term.precision * s.term.costLower)) :
    FixedSourceLossData L.family (L.evaluation E)
      (passiveLiftUniformBounds L E DB.toUniformPacketBounds) where
  normalization := fun i sign ν hν => passiveLiftFormulaEvaluation (L.lift i) (E i) _
    (pure_normalization _ _ _)
    (castFormulaEvaluation ((passiveFormulaFacts P q r).normalization _ _ _).symm
      (DB.normalization i sign ν hν))
  joinWeight := DB.joinWeight
  joinWeight_nonnegative := DB.joinWeight_nonnegative
  joinReserve := DB.joinReserve
  joinReserve_positive := DB.joinReserve_positive
  joinReserve_lt_one := DB.joinReserve_lt_one
  join_precision_room := join_room

/-- The lifted source list has the old join-room comparison and common
numerical loss tails on its fixed normalization data.
Source: 03-separation.tex:187–204; 04-calculus.tex:101–127,407–489,1089–1144. -/
structure PassiveLossFacts (L : PassiveFamilyLift r B R)
    (E : ∀ i, PacketEvaluation P.core (B.test i)) (DB : DifferentiatedPacketBounds B E) :
    Prop where
  join_precision_room :
    ∀ (s : PacketSourceIndex (passiveLiftUniformBounds L E DB.toUniformPacketBounds)) j,
    s.term.mechanism.joinIndex = some j →
      DB.joinWeight * (L.family.test s.member).geometry.constant *
          (L.family.test s.member).geometry.epsilon j ≤
        DB.joinReserve * (s.term.precision * s.term.costLower)
  sourceLossEvent : FixedSourceLossEvent L.family (L.evaluation E)
    (passiveLiftUniformBounds L E DB.toUniformPacketBounds)
    (passiveLiftFixedSourceLossData L E DB join_precision_room)
  differentiated_background_join : ∀ i sign (j : Fin m) (h : j.val + 1 < m) l word,
    word ∈ (passiveWorkingRequest r R W).derivatives → ∀ z,
    z ∈ ((L.family.test i).geometry.room sign j).collar →
    DB.threshold.Ready (L.family.test i).path z.re →
      ‖((L.evaluation E i).background sign j l).jet word z -
        ((L.evaluation E i).background sign ⟨j.val + 1, h⟩ l).jet word z‖ ≤
      DB.constant * Real.exp (-DB.joinPrecision * (L.family.test i).path.joinCost j z.re)


end Family

end Hilbert16.OrdinaryPacketPackages
