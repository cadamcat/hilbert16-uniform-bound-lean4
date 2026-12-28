import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomTests
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ActualRoomSafeColumn
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

namespace PassiveActualRoomTransport

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)}

def formula (O : OrdinaryRoom n b)
    (hv : ∀ sign j z, z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ O.larger)
    (Et : PacketEvaluation C T) {f : PacketFormula C} {D : Set ℂ}
    (L : FormulaEvaluation Et f D) :
    FormulaEvaluation (passiveEvaluationWithOrdinaryRoom O hv Et) f D where
  atom_domains := L.atom_domains
  jet := L.jet
  local_formula := L.local_formula

def source (O : OrdinaryRoom n b)
    (hv : ∀ sign j z, z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ O.larger)
    {Et : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (s : PacketSource Et sign j H) :
    PacketSource (passiveEvaluationWithOrdinaryRoom O hv Et) sign j H where
  mechanism := s.mechanism
  value := s.value
  support := s.support
  cost := s.cost
  costLower := s.costLower
  costLower_positive := s.costLower_positive
  cost_comparison := s.cost_comparison
  cost_positive := s.cost_positive
  prefactor := s.prefactor
  prefactor_positive := s.prefactor_positive
  precision := s.precision
  precision_positive := s.precision_positive
  estimate := s.estimate

def decomposition (O : OrdinaryRoom n b)
    (hv : ∀ sign j z, z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ O.larger)
    {Et : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    {a : PacketAtom C} {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} (S : SourceDecomposition Et sign j a word direction H) :
    SourceDecomposition (passiveEvaluationWithOrdinaryRoom O hv Et) sign j a word direction H where
  count := S.count
  source := fun q => source O hv (S.source q)
  atom_domain := S.atom_domain
  exact_sum := S.exact_sum
  root_count := S.root_count

def uniformBounds (O : OrdinaryRoom n b)
    (hv : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      (A.test i).ordinary.value z ∈ O.larger) (U : UniformPacketBounds A E) :
    UniformPacketBounds (passiveFamilyWithOrdinaryRoom A O hv)
      (fun i => passiveEvaluationWithOrdinaryRoom O (hv i) (E i)) where
  constant := U.constant
  constant_positive := U.constant_positive
  threshold := U.threshold
  threshold_expressions := U.threshold_expressions
  coverage := U.coverage
  comparisons_diverge := U.comparisons_diverge
  raw_growth := U.raw_growth
  side_growth := U.side_growth
  background_raw_growth := U.background_raw_growth
  background_raw_side := U.background_raw_side
  background_jets := U.background_jets
  safe_columns := fun i a hstart hready =>
    let ⟨u, hu, hcol⟩ := U.safe_columns i a hstart hready
    ⟨u, hu, passiveActualRoom_safeColumn O (hv i) hcol⟩
  transition := fun t ht => {
    truncation := (U.transition t ht).truncation
    truncation_terms := (U.transition t ht).truncation_terms
    evaluation := fun i => formula O (hv i) (E i) ((U.transition t ht).evaluation i)
    estimate := (U.transition t ht).estimate }
  joinPrecision := U.joinPrecision
  joinPrecision_positive := U.joinPrecision_positive
  fringePrecision := U.fringePrecision
  fringePrecision_positive := U.fringePrecision_positive
  background_join := U.background_join
  background_fringe := U.background_fringe
  sourceCount := U.sourceCount
  sourcePrecision := U.sourcePrecision
  sourcePrecision_positive := U.sourcePrecision_positive
  sources := fun i sign j a ha word hw direction =>
    decomposition O (hv i) (U.sources i sign j a ha word hw direction)
  source_count := U.source_count
  source_precision := U.source_precision
  source_prefactor := U.source_prefactor
  source_cost_lower := U.source_cost_lower

def originalIndex (O : OrdinaryRoom n b)
    (hv : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      (A.test i).ordinary.value z ∈ O.larger) (U : UniformPacketBounds A E)
    (s : PacketSourceIndex (uniformBounds O hv U)) : PacketSourceIndex U where
  member := s.member
  sign := s.sign
  band := s.band
  atom := s.atom
  requested := s.requested
  word := s.word
  word_requested := s.word_requested
  direction := s.direction
  index := s.index

def fixedData (O : OrdinaryRoom n b)
    (hv : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      (A.test i).ordinary.value z ∈ O.larger) (U : UniformPacketBounds A E)
    (D : FixedSourceLossData A E U) :
    FixedSourceLossData (passiveFamilyWithOrdinaryRoom A O hv)
      (fun i => passiveEvaluationWithOrdinaryRoom O (hv i) (E i))
      (uniformBounds O hv U) where
  normalization := fun i sign r hr => formula O (hv i) (E i) (D.normalization i sign r hr)
  joinWeight := D.joinWeight
  joinWeight_nonnegative := D.joinWeight_nonnegative
  joinReserve := D.joinReserve
  joinReserve_positive := D.joinReserve_positive
  joinReserve_lt_one := D.joinReserve_lt_one
  join_precision_room := fun s => D.join_precision_room (originalIndex O hv U s)

end PassiveActualRoomTransport

end Hilbert16.OrdinaryPacketPackages
