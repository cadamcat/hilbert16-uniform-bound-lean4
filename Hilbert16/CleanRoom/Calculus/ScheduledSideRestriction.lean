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
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.Targets
/-! # The estimates on a subfamily with a higher side weight

The numerical lower bound on the side weight can be increased
once the working backstep is known. A test satisfying the new
bound keeps its paths, domains, cuts and all source measures.
Source: `03-separation.tex:91–147,174–205`, `04-calculus.tex:46–77,795–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.SideRestriction

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {w : ℝ}

def family (A : ControlledPacketTests F b R ι) (paid : ∀ i, w ≤ (A.test i).geometry.sideWeight) :
    ControlledPacketTests F b (R.raiseSideWeight w) ι :=
  { A with test := fun i =>
    { A.test i with side_weight_guard := max_le (A.test i).side_weight_guard (paid i) } }

variable (paid : ∀ i, w ≤ (A.test i).geometry.sideWeight)

def flag (i : ι) (x : PacketFlagEvaluation C (A.test i)) :
    PacketFlagEvaluation C ((family A paid).test i) := { x with }

def atom (i : ι) (x : PacketEvaluation C (A.test i)) :
    PacketEvaluation C ((family A paid).test i) := { x with }

local notation "T" => family A paid
local notation "Eroom" => fun i => atom paid i (E i)

private def readFormula {i : ι} {f : PacketFormula C} {S : Set ℂ}
    (evaluation : FormulaEvaluation (E i) f S) : FormulaEvaluation ((Eroom) i) f S :=
  { evaluation with }

private theorem region_eq {i : ι} {sign : Bool} (j : Fin m)
    (source : SourceMechanism C j) :
    source.region ((Eroom) i) sign = source.region (E i) sign := by
  cases source <;> rfl

private theorem baseline_eq (i : ι) (sign : Bool) {j : Fin m}
    (source : SourceMechanism C j) :
    source.baseline sign ((T).test i) = source.baseline sign (A.test i) := by
  cases source with
  | cutoff c node earlier dependent child cosine later => cases cosine <;> rfl
  | join node earlier => rfl

private def readSource {i : ι} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (source : PacketSource (E i) sign j H) : PacketSource ((Eroom) i) sign j H :=
  { source with
    support := (region_eq paid j source.mechanism).symm ▸ source.support
    cost_comparison := fun z inside ready active => by
      rw [baseline_eq paid i sign source.mechanism]
      exact source.cost_comparison z inside ready active }

private def decomposition {i : ι} {sign : Bool} {j : Fin m} {a : PacketAtom C}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m} (S : SourceDecomposition (E i) sign j a word direction H) :
    SourceDecomposition ((Eroom) i) sign j a word direction H where
  count := S.count
  source := fun q => readSource paid (S.source q)
  atom_domain := by cases a <;> exact S.atom_domain
  exact_sum := by cases a <;> cases direction <;> exact S.exact_sum
  root_count := S.root_count

def uniformBounds (B : UniformPacketBounds A E) : UniformPacketBounds T Eroom :=
  { B with
    safe_columns := fun i a start ready => by
      obtain ⟨u, interval, safe⟩ := B.safe_columns i a start ready
      exact ⟨u, interval, ⟨safe.growth, safe.entering, safe.background_growth, safe.background_entering⟩⟩
    transition := fun tr present => {
      truncation := (B.transition tr present).truncation
      truncation_terms := (B.transition tr present).truncation_terms
      evaluation := fun i => readFormula paid ((B.transition tr present).evaluation i)
      estimate := (B.transition tr present).estimate }
    sources := fun i sign j a ha word hw direction =>
      decomposition paid (B.sources i sign j a ha word hw direction) }

def originalIndex {B : UniformPacketBounds A E}
    (s : PacketSourceIndex (uniformBounds paid B)) : PacketSourceIndex B where
  member := s.member
  sign := s.sign
  band := s.band
  atom := s.atom
  requested := s.requested
  word := s.word
  word_requested := s.word_requested
  direction := s.direction
  index := s.index

private def fixed {B : UniformPacketBounds A E} (D : FixedSourceLossData A E B) :
    FixedSourceLossData T Eroom (uniformBounds paid B) :=
  { D with
    normalization := fun i sign tr present => readFormula paid (D.normalization i sign tr present)
    join_precision_room := fun s j held => D.join_precision_room (originalIndex paid s) j held }

theorem losses {B : UniformPacketBounds A E} {D : FixedSourceLossData A E B}
    {ε K : ℝ} {H : RateThreshold m} (loss : NumericalSourceLossBounds A E B D ε K H) :
    NumericalSourceLossBounds T Eroom (uniformBounds paid B)
      (fixed paid D) ε K H where
  cost_large := fun s => loss.cost_large (originalIndex paid s)
  cutoff_raw_loss := fun s => loss.cutoff_raw_loss (originalIndex paid s)
  cutoff_background_raw_loss := fun s => loss.cutoff_background_raw_loss (originalIndex paid s)
  cutoff_background_loss := fun s => loss.cutoff_background_loss (originalIndex paid s)
  cutoff_rule_loss := fun s => loss.cutoff_rule_loss (originalIndex paid s)
  cutoff_normalization_loss := fun s => loss.cutoff_normalization_loss (originalIndex paid s)
  cutoff_scale_loss := fun s => loss.cutoff_scale_loss (originalIndex paid s)
  join_normalization_loss := fun s => loss.join_normalization_loss (originalIndex paid s)
  later_join_normalization_loss := fun s => loss.later_join_normalization_loss (originalIndex paid s)
  join_factor_loss := fun s => loss.join_factor_loss (originalIndex paid s)

def bounds (B : DifferentiatedPacketBounds A E) : DifferentiatedPacketBounds T Eroom where
  toUniformPacketBounds := uniformBounds paid B.toUniformPacketBounds
  fixedSourceLossData := fixed paid B.fixedSourceLossData
  sourceLossEvent := by
    intro ε positive
    obtain ⟨K₀, H₀, comparisons, tail⟩ := B.sourceLossEvent ε positive
    refine ⟨K₀, H₀, comparisons, fun K H larger incl => ?_⟩
    obtain ⟨nonnegative, loss⟩ := tail K H larger incl
    exact ⟨nonnegative, fun ready => losses paid (loss ready)⟩
  background_transition := fun l sign j tr ht hm => {
    truncation := (B.background_transition l sign j tr ht hm).truncation
    cutoff_positive := (B.background_transition l sign j tr ht hm).cutoff_positive
    truncation_terms := (B.background_transition l sign j tr ht hm).truncation_terms
    evaluation := fun i => readFormula paid ((B.background_transition l sign j tr ht hm).evaluation i)
    estimate := (B.background_transition l sign j tr ht hm).estimate
    zero_child := (B.background_transition l sign j tr ht hm).zero_child }
  background_label_transition := fun l sign j α tr ht hα hl => {
    truncation := (B.background_label_transition l sign j α tr ht hα hl).truncation
    truncation_terms := (B.background_label_transition l sign j α tr ht hα hl).truncation_terms
    evaluation := fun i =>
      readFormula paid ((B.background_label_transition l sign j α tr ht hα hl).evaluation i)
    estimate := (B.background_label_transition l sign j α tr ht hα hl).estimate }
  differentiated_background_join := B.differentiated_background_join

theorem labelGrowth {L : PacketRequest m n k b} {K : ℝ}
    (growth : PacketLabelGrowth A E L K) : PacketLabelGrowth T Eroom L K := by
  obtain ⟨H, comparison, estimates⟩ := growth
  exact ⟨H, comparison, estimates.raw_growth, estimates.side_growth,
    estimates.background_raw_growth, estimates.background_raw_side⟩

def response {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (O : FlagPacketResponse A seed) (same : O.family = A) :
    FlagPacketResponse (family A paid) (fun i => flag paid i (seed i)) :=
  let old : ∀ i, w ≤ (O.family.test i).geometry.sideWeight := by rw [same]; exact paid
  { O with
    family := family O.family old
    evaluation := fun i => atom old i (O.evaluation i)
    bounds := bounds old O.bounds }

theorem forward {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (O : FlagPacketResponse A seed) (same : O.family = A) {H : RateThreshold m}
    (targets : ResponseAtTargets O H) (loss : ResponseSourceLosses O) :
    ResponseAtTargets (response paid O same) H ∧ ResponseSourceLosses (response paid O same) := by
  refine ⟨targets, fun ε positive => ?_⟩
  obtain ⟨K, cut, nonnegative, far, estimate⟩ := loss ε positive
  have old : ∀ i, w ≤ (O.family.test i).geometry.sideWeight := by rw [same]; exact paid
  exact ⟨K, cut, nonnegative, far, losses old estimate⟩

#print axioms response
#print axioms forward

end Hilbert16.CleanRoom.JointGrowth.SideRestriction
