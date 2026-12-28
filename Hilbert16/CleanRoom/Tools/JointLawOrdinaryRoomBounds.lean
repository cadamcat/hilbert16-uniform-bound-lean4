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
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
/-! # The existing finite estimates in a fitted ordinary room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {O : OrdinaryRoom n b}
  {E : ∀ i, PacketEvaluation C (A.test i)}

variable (range : PacketFamilyOrdinaryRange A O) (joins : Finset (Fin m))
  (ceilings : PacketRequest m n k b) (angle : PacketFamilyJoinCeilings A ceilings)

local notation "T" => packetFamilyOnOrdinaryRoomWithGeometry A O joins ceilings range angle
local notation "Eroom" => fun i => evaluationOnOrdinaryRoomWithGeometry A O joins ceilings range angle i (E i)

private def formulaOnOrdinaryRoom {i : ι} {f : PacketFormula C} {S : Set ℂ}
    (evaluation : FormulaEvaluation (E i) f S) : FormulaEvaluation ((Eroom) i) f S :=
  { evaluation with }

private theorem sourceRegionOnOrdinaryRoom {i : ι} {sign : Bool} (j : Fin m)
    (source : SourceMechanism C j) :
    source.region ((Eroom) i) sign = source.region (E i) sign := by
  cases source <;> rfl

private theorem sourceBaselineOnOrdinaryRoom (i : ι) (sign : Bool) {j : Fin m}
    (source : SourceMechanism C j) :
    source.baseline sign ((T).test i) = source.baseline sign (A.test i) := by
  cases source with
  | cutoff c node earlier dependent child cosine later => cases cosine <;> rfl
  | join node earlier => rfl

private def sourceOnOrdinaryRoom {i : ι} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (source : PacketSource (E i) sign j H) : PacketSource ((Eroom) i) sign j H :=
  { source with
    support := (sourceRegionOnOrdinaryRoom range joins ceilings angle j source.mechanism).symm ▸ source.support
    cost_comparison := fun z inside ready active => by
      rw [sourceBaselineOnOrdinaryRoom range joins ceilings angle i sign source.mechanism]
      exact source.cost_comparison z inside ready active }

private def decompositionOnOrdinaryRoom {i : ι} {sign : Bool} {j : Fin m} {a : PacketAtom C}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m} (S : SourceDecomposition (E i) sign j a word direction H) :
    SourceDecomposition ((Eroom) i) sign j a word direction H where
  count := S.count
  source := fun q => sourceOnOrdinaryRoom range joins ceilings angle (S.source q)
  atom_domain := by cases a <;> exact S.atom_domain
  exact_sum := by cases a <;> cases direction <;> exact S.exact_sum
  root_count := S.root_count

/-- All growth bounds, safe columns and actual supported finite sources
are preserved when the selected tests fit the new box.
Source: 03-separation.tex:91–112,142–205; 04-calculus.tex:46–77,95–127. -/
def uniformBoundsOnOrdinaryRoomWithGeometry (B : UniformPacketBounds A E) : UniformPacketBounds T Eroom :=
  { B with
    safe_columns := fun i a start ready => by
      obtain ⟨u, interval, safe⟩ := B.safe_columns i a start ready
      exact ⟨u, interval, ⟨safe.growth, safe.entering, safe.background_growth, safe.background_entering⟩⟩
    transition := fun tr present => {
      truncation := (B.transition tr present).truncation
      truncation_terms := (B.transition tr present).truncation_terms
      evaluation := fun i => formulaOnOrdinaryRoom range joins ceilings angle ((B.transition tr present).evaluation i)
      estimate := (B.transition tr present).estimate }
    sources := fun i sign j a ha word hw direction =>
      decompositionOnOrdinaryRoom range joins ceilings angle (B.sources i sign j a ha word hw direction) }

private def originalIndex {B : UniformPacketBounds A E}
    (s : PacketSourceIndex (uniformBoundsOnOrdinaryRoomWithGeometry range joins ceilings angle B)) : PacketSourceIndex B where
  member := s.member
  sign := s.sign
  band := s.band
  atom := s.atom
  requested := s.requested
  word := s.word
  word_requested := s.word_requested
  direction := s.direction
  index := s.index

private def fixedOnOrdinaryRoom {B : UniformPacketBounds A E} (D : FixedSourceLossData A E B) :
    FixedSourceLossData T Eroom (uniformBoundsOnOrdinaryRoomWithGeometry range joins ceilings angle B) :=
  { D with
    normalization := fun i sign tr present => formulaOnOrdinaryRoom range joins ceilings angle (D.normalization i sign tr present)
    join_precision_room := fun s j held => D.join_precision_room (originalIndex range joins ceilings angle s) j held }

private theorem lossesOnOrdinaryRoom {B : UniformPacketBounds A E} {D : FixedSourceLossData A E B}
    {ε K : ℝ} {H : RateThreshold m} (loss : NumericalSourceLossBounds A E B D ε K H) :
    NumericalSourceLossBounds T Eroom (uniformBoundsOnOrdinaryRoomWithGeometry range joins ceilings angle B)
      (fixedOnOrdinaryRoom range joins ceilings angle D) ε K H where
  cost_large := fun s => loss.cost_large (originalIndex range joins ceilings angle s)
  cutoff_raw_loss := fun s => loss.cutoff_raw_loss (originalIndex range joins ceilings angle s)
  cutoff_background_raw_loss := fun s => loss.cutoff_background_raw_loss (originalIndex range joins ceilings angle s)
  cutoff_background_loss := fun s => loss.cutoff_background_loss (originalIndex range joins ceilings angle s)
  cutoff_rule_loss := fun s => loss.cutoff_rule_loss (originalIndex range joins ceilings angle s)
  cutoff_normalization_loss := fun s => loss.cutoff_normalization_loss (originalIndex range joins ceilings angle s)
  cutoff_scale_loss := fun s => loss.cutoff_scale_loss (originalIndex range joins ceilings angle s)
  join_normalization_loss := fun s => loss.join_normalization_loss (originalIndex range joins ceilings angle s)
  later_join_normalization_loss := fun s => loss.later_join_normalization_loss (originalIndex range joins ceilings angle s)
  join_factor_loss := fun s => loss.join_factor_loss (originalIndex range joins ceilings angle s)

/-- The differentiated estimates keep the original transition cuts,
normalizations and numerical loss events in the new containing box.
Source: 03-separation.tex:91–112,174–205; 04-calculus.tex:46–77,95–127,407–429. -/
def boundsOnOrdinaryRoomWithGeometry (B : DifferentiatedPacketBounds A E) : DifferentiatedPacketBounds T Eroom where
  toUniformPacketBounds := uniformBoundsOnOrdinaryRoomWithGeometry range joins ceilings angle B.toUniformPacketBounds
  fixedSourceLossData := fixedOnOrdinaryRoom range joins ceilings angle B.fixedSourceLossData
  sourceLossEvent := by
    intro ε positive
    obtain ⟨K₀, H₀, comparisons, tail⟩ := B.sourceLossEvent ε positive
    refine ⟨K₀, H₀, comparisons, fun K H larger paid => ?_⟩
    obtain ⟨nonnegative, loss⟩ := tail K H larger paid
    exact ⟨nonnegative, fun ready => lossesOnOrdinaryRoom range joins ceilings angle (loss ready)⟩
  background_transition := fun l sign j tr ht hm => {
    truncation := (B.background_transition l sign j tr ht hm).truncation
    cutoff_positive := (B.background_transition l sign j tr ht hm).cutoff_positive
    truncation_terms := (B.background_transition l sign j tr ht hm).truncation_terms
    evaluation := fun i => formulaOnOrdinaryRoom range joins ceilings angle ((B.background_transition l sign j tr ht hm).evaluation i)
    estimate := (B.background_transition l sign j tr ht hm).estimate
    zero_child := (B.background_transition l sign j tr ht hm).zero_child }
  background_label_transition := fun l sign j α tr ht hα hl => {
    truncation := (B.background_label_transition l sign j α tr ht hα hl).truncation
    truncation_terms := (B.background_label_transition l sign j α tr ht hα hl).truncation_terms
    evaluation := fun i =>
      formulaOnOrdinaryRoom range joins ceilings angle ((B.background_label_transition l sign j α tr ht hα hl).evaluation i)
    estimate := (B.background_label_transition l sign j α tr ht hα hl).estimate }
  differentiated_background_join := B.differentiated_background_join

/-- Growth of each smaller request is unchanged by the ambient box change.
Source: 03-separation.tex:93–103; 04-calculus.tex:288–304. -/
theorem labelGrowthOnOrdinaryRoomWithGeometry {L : PacketRequest m n k b} {K : ℝ}
    (growth : PacketLabelGrowth A E L K) : PacketLabelGrowth T Eroom L K := by
  obtain ⟨H, comparison, estimates⟩ := growth
  exact ⟨H, comparison, estimates.raw_growth, estimates.side_growth,
    estimates.background_raw_growth, estimates.background_raw_side⟩

/-- Read the same response in a box that contains the original tested
ordinary values. The response's range is paid by its retention of those
values on the narrower angular rooms. The joins retained in the box are retained by the request, so the response keeps
the seed's angle and good contour there.
Source: 03-separation.tex:91–112,142–205; 04-calculus.tex:46–77,95–127. -/
def responseOnOrdinaryRoomWithGeometry {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (sub : ∀ j ∈ joins, j ∈ R.retainedJoins) (response : FlagPacketResponse A seed) :
    FlagPacketResponse T (fun i => flagOnOrdinaryRoomWithGeometry A O joins ceilings range angle i (seed i)) :=
  { response with
    family := packetFamilyOnOrdinaryRoomWithGeometry response.family O joins ceilings
        (range.on_response response) (angle.on_response response)
    evaluation := fun i =>
      evaluationOnOrdinaryRoomWithGeometry response.family O joins ceilings
        (range.on_response response) (angle.on_response response) i (response.evaluation i)
    bounds := boundsOnOrdinaryRoomWithGeometry (range.on_response response) joins ceilings (angle.on_response response)
      response.bounds
    epsilon := fun i j => ⟨response.epsilon_le i j, fun hj => response.epsilon_retained i (sub j hj)⟩
    contours := fun i sign j u hf hA =>
      ⟨⟨(response.contours i sign j u hf hA).1.1, fun hj => (response.contours i sign j u hf hA).1.2 (sub j hj)⟩,
        (response.contours i sign j u hf hA).2⟩ }

/-- The original comparison threshold serves the reboxed response and
the original numerical source losses on it.
Source: 03-separation.tex:91–112,174–205; 04-calculus.tex:46–77,95–127,407–429. -/
theorem responseOnOrdinaryRoomWithGeometry_forward {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (sub : ∀ j ∈ joins, j ∈ R.retainedJoins) (response : FlagPacketResponse A seed) {H : RateThreshold m}
    (targets : ResponseAtTargets response H) (losses : ResponseSourceLosses response) :
    ResponseAtTargets (responseOnOrdinaryRoomWithGeometry range joins ceilings angle sub response) H ∧
      ResponseSourceLosses (responseOnOrdinaryRoomWithGeometry range joins ceilings angle sub response) := by
  refine ⟨targets, fun ε positive => ?_⟩
  obtain ⟨K, cut, nonnegative, far, loss⟩ := losses ε positive
  exact ⟨K, cut, nonnegative, far, lossesOnOrdinaryRoom (range.on_response response) joins ceilings (angle.on_response response) loss⟩

abbrev uniformBoundsOnOrdinaryRoomWithJoins (B : UniformPacketBounds A E) :=
  uniformBoundsOnOrdinaryRoomWithGeometry range joins R (fun i => (A.test i).join_epsilon_guard) B

abbrev boundsOnOrdinaryRoomWithJoins (B : DifferentiatedPacketBounds A E) :=
  boundsOnOrdinaryRoomWithGeometry range joins R (fun i => (A.test i).join_epsilon_guard) B

theorem labelGrowthOnOrdinaryRoomWithJoins {L : PacketRequest m n k b} {K : ℝ}
    (growth : PacketLabelGrowth A E L K) :
    PacketLabelGrowth (packetFamilyOnOrdinaryRoomWithJoins A O joins range)
      (fun i => evaluationOnOrdinaryRoomWithJoins A O joins range i (E i)) L K :=
  labelGrowthOnOrdinaryRoomWithGeometry range joins R (fun i => (A.test i).join_epsilon_guard) growth

abbrev responseOnOrdinaryRoomWithJoins {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (sub : ∀ j ∈ joins, j ∈ R.retainedJoins) (response : FlagPacketResponse A seed) :=
  responseOnOrdinaryRoomWithGeometry range joins R (fun i => (A.test i).join_epsilon_guard) sub response

theorem responseOnOrdinaryRoomWithJoins_forward {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (sub : ∀ j ∈ joins, j ∈ R.retainedJoins) (response : FlagPacketResponse A seed) {H : RateThreshold m}
    (targets : ResponseAtTargets response H) (losses : ResponseSourceLosses response) :
    ResponseAtTargets (responseOnOrdinaryRoomWithJoins range joins sub response) H ∧
      ResponseSourceLosses (responseOnOrdinaryRoomWithJoins range joins sub response) :=
  responseOnOrdinaryRoomWithGeometry_forward range joins R (fun i => (A.test i).join_epsilon_guard) sub response targets
    losses

abbrev uniformBoundsOnOrdinaryRoom (B : UniformPacketBounds A E) :=
  uniformBoundsOnOrdinaryRoomWithJoins range R.retainedJoins B

abbrev boundsOnOrdinaryRoom (B : DifferentiatedPacketBounds A E) :=
  boundsOnOrdinaryRoomWithJoins range R.retainedJoins B

theorem labelGrowthOnOrdinaryRoom {L : PacketRequest m n k b} {K : ℝ}
    (growth : PacketLabelGrowth A E L K) :
    PacketLabelGrowth (packetFamilyOnOrdinaryRoom A O range)
      (fun i => evaluationOnOrdinaryRoom A O range i (E i)) L K :=
  labelGrowthOnOrdinaryRoomWithJoins range R.retainedJoins growth

abbrev responseOnOrdinaryRoom {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (response : FlagPacketResponse A seed) :=
  responseOnOrdinaryRoomWithJoins range R.retainedJoins (fun _ h => h) response

theorem responseOnOrdinaryRoom_forward {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (response : FlagPacketResponse A seed) {H : RateThreshold m}
    (targets : ResponseAtTargets response H) (losses : ResponseSourceLosses response) :
    ResponseAtTargets (responseOnOrdinaryRoom range response) H ∧
      ResponseSourceLosses (responseOnOrdinaryRoom range response) :=
  responseOnOrdinaryRoomWithJoins_forward range R.retainedJoins (fun _ h => h) response targets losses

#print axioms boundsOnOrdinaryRoomWithGeometry
#print axioms labelGrowthOnOrdinaryRoomWithGeometry
#print axioms responseOnOrdinaryRoomWithGeometry_forward
#print axioms uniformBoundsOnOrdinaryRoomWithJoins
#print axioms boundsOnOrdinaryRoomWithJoins
#print axioms labelGrowthOnOrdinaryRoomWithJoins
#print axioms responseOnOrdinaryRoomWithJoins
#print axioms responseOnOrdinaryRoomWithJoins_forward

end Hilbert16.CleanRoom.JointGrowth
