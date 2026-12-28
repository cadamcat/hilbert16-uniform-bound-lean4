import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OldRoomResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The histories returned by the old complex continuation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private def selectedDatum (law : ComplexDatumLaw C) : PacketData C := law.choose

private abbrev continuation (law : ComplexDatumLaw C) :
    RoomComplexPathSupply C (selectedDatum law) := law.choose_spec.1.some

/-- The actual test family, evaluation and Taylor control at one fixed
working request of an old core. Source: `04-calculus.tex:46–77,751–817`. -/
structure EvaluatedOldTests (C : PacketCore Tag F n b) (working : PacketRequest m n k b) (ι : Type) where
  tests : ControlledPacketTests F b working ι
  evaluation : ∀ i, PacketEvaluation C (tests.test i)
  taylor : OrdinaryTaylorControl tests working.taylorOrder

/-- Apply the chosen datum's continuation to one full admitted old
family, paying its request and its atoms before choosing the points.
Source: `04-calculus.tex:34–77,223–241,751–817`. -/
structure AdmittedOldFamily (law : ComplexDatumLaw C) (request prepared : PacketRequest m n k b)
    (ι : Type) where
  ready : (continuation law).ready request prepared
  source : EvaluatedOldTests C ((selectedDatum law).plan prepared).working ι
  accepted : (continuation law).evaluations.accepts prepared ι source.tests source.evaluation
  covers : source.tests.Covers ((selectedDatum law).plan prepared).comparisons
  rooms : (continuation law).rooms.familyRoom prepared ι source.tests
  identifies : (selectedDatum law).coherenceOrder ≤ ((selectedDatum law).plan request).working.jetOrder

namespace AdmittedOldFamily

variable {law : ComplexDatumLaw C} {request prepared : PacketRequest m n k b} {ι : Type}
  (old : AdmittedOldFamily law request prepared ι) (atoms : List (PacketAtom C))

def tests := old.source.tests
def evaluation := old.source.evaluation

private def choices (μ : VanishingModulus) := (continuation law).lifts request prepared old.ready ι old.tests old.evaluation
  old.accepted old.covers old.rooms old.source.taylor atoms old.identifies μ

def controls (μ : VanishingModulus) : ComplexPathLiftControl := (old.choices atoms μ).choose

def far (μ : VanishingModulus) : RateThreshold m := (old.choices atoms μ).choose_spec.choose

theorem far_expressions (μ : VanishingModulus) : ∀ e ∈ (old.far atoms μ).comparisons,
    ∃ t ∈ old.tests.threshold.comparisons, e.1 = t.1 :=
  (old.choices atoms μ).choose_spec.choose_spec.1

private def pointInAngularRoom {working : PacketRequest m n k b}
    (test : PacketTest F n b working) (point : ℂ) : Prop :=
  ∃ (sign : Bool) (band : Fin m), point ∈ (test.geometry.room sign band).domain

/-- Eligibility at the actual nonreal points is checked on the paid
old evaluations and their selected angular geometry.
Source: `04-calculus.tex:46–77,695–713,751–817`. -/
structure Samples (points : ι → ℂ) : Prop where
  after_anchor : ∀ i, (old.tests.test i).workingAnchor ≤ (points i).re
  /-- One modulus bounds all positive jets at the samples through the
  working Taylor order. The same modulus determines their threshold.
  Source: `04-calculus.tex:46–57,751–817`. -/
  far_enough : ∃ μ : VanishingModulus,
    (∀ i j a, 0 < a → a ≤ ((selectedDatum law).plan prepared).working.taylorOrder →
      ‖realJet a (fun u => ((old.tests.test i).ordinary.real_reference u j : ℂ))
        (points i).re‖ ≤ μ.value (points i).re) ∧
    ∀ i, (old.far atoms μ).Ready (old.tests.test i).path (points i).re
  in_test : ∀ i, points i ∈ (old.tests.test i).ordinary.domain ∧ points i ∈ (old.tests.test i).path.domain
  atoms_admitted : ∀ i a, a ∈ atoms → points i ∈ a.domain (old.evaluation i)
  /-- Raw sample germs are used at their signed band or entering fringe.
  Source: `04-calculus.tex:95–109,223–241,689–711,795–817`. -/
  atoms_occur : ∀ i a, a ∈ atoms → a.OccursAt (old.tests.test i) (points i)
  nonreal : ∀ i, (points i).im ≠ 0
  angular : ∀ i, pointInAngularRoom (old.tests.test i) (points i)
  real_room : ∀ i, (fun j => (((old.tests.test i).ordinary.real_reference (points i).re j : ℝ) : ℂ)) ∈
    ((selectedDatum law).plan request).working.ordinary.smaller

variable {points : ι → ℂ} (sample : old.Samples atoms points)

private def trialChoice := (old.choices atoms sample.far_enough.choose).choose_spec.choose_spec.2 points
  sample.after_anchor sample.far_enough.choose_spec.1 sample.far_enough.choose_spec.2
  sample.in_test sample.atoms_admitted sample.atoms_occur sample.nonreal
  sample.angular sample.real_room

/-- The selected paths and states come from the continuation itself.
Source: `04-calculus.tex:223–241,751–817`. -/
def selected : ComplexPacketLiftFamily old.tests old.evaluation atoms points
    (old.controls atoms sample.far_enough.choose) :=
  (old.trialChoice atoms sample).choose

theorem selected_request : (old.selected atoms sample).request = request :=
  (old.trialChoice atoms sample).choose_spec.1

theorem selected_prefix : LiftedPrefix (old.selected atoms sample) :=
  (old.trialChoice atoms sample).choose_spec.2.2.2.1

/-- An atom read agrees with the actual independent germ at the
original complex target, using the continuation's retained mark.
Source: `04-calculus.tex:225–241,751–817`. -/
theorem selected_atom_germ (i : ι) (a : PacketAtom C) (ha : a ∈ atoms) :
    ∃ r : RepresentativeAt a.function ((a.evaluation ((old.selected atoms sample).evaluation i)).lift)
      ((old.tests.test i).input (points i)),
        ∀ word, (a.evaluation ((old.selected atoms sample).evaluation i)).jet word (points i) =
          complexIndependentJet word (a.function.value r.representative) ((old.tests.test i).input (points i)) := by
  let selected := old.selected atoms sample
  obtain ⟨r, hr⟩ := (a.evaluation (selected.evaluation i)).sample_representative (selected.domains i a ha)
  have input := selected.input i
  have at_old : (old.tests.test i).input (points i) ∈ a.function.domain r.representative :=
    (congrArg (fun y => y ∈ a.function.domain r.representative) input).mp r.contains
  exact ⟨⟨r.representative, at_old, r.same_lift⟩, fun word => (hr word).trans
    (congrArg (complexIndependentJet word (a.function.value r.representative)) input)⟩

end AdmittedOldFamily

/-- The actual targets through which the datum selects original anchor
histories. Source: `04-calculus.tex:34–42,704–794`. -/
structure OldAnchorTargets (C : PacketCore Tag F n b) (working : PacketRequest m n k b) where
  targets : PacketTargets C working

/-- A path is read either at a state already selected by the datum or
at a member selected by its complex continuation of a paid family.
Source: `04-calculus.tex:34–42,67–77,751–817`. -/
inductive SelectedPacketPath (law : ComplexDatumLaw C) : Type 1
  | original (request : PacketRequest m n k b)
      (targets : OldAnchorTargets C ((selectedDatum law).plan request).working) (a : ℕ)
  | continued {request prepared : PacketRequest m n k b} {ι : Type}
      (old : AdmittedOldFamily law request prepared ι) (atoms : List (PacketAtom C))
      {points : ι → ℂ} (sample : old.Samples atoms points) (i : ι)
  | accepted {request prepared : PacketRequest m n k b} {ι : Type}
      (old : OldRoomRequest law request prepared ι) (i : ι)

/-- Read the state chosen by the old datum, from its original history,
its later continuation, or its already admitted room response.
Source: `04-calculus.tex:67–77,751–817,839–855`. -/
def SelectedPacketPath.state {law : ComplexDatumLaw C} (path : SelectedPacketPath law) :
    PacketPathState C :=
  match path with
  | .original request targets a =>
    let available := (selectedDatum law).pathSupply
    let original := available.through_anchors request targets.targets
    available.state (original.choose_spec.choose a)
  | .continued old atoms sample i =>
    let selected := old.selected atoms sample
    selected.supply.state (selected.history i)
  | .accepted old i => old.stateAt i

#print axioms AdmittedOldFamily.far_expressions
#print axioms AdmittedOldFamily.selected_prefix
#print axioms AdmittedOldFamily.selected_atom_germ
#print axioms SelectedPacketPath.state

end Hilbert16.CleanRoom
