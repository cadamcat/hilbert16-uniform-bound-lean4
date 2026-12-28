import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.SectionRequests
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.OrdinaryProducers.SectionBounds
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.OrdinaryProducers.SectionEval
import Hilbert16.OrdinaryProducers.SectionJet
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
/-! # Evaluations on the zero section from evaluations of the pushed tests

A test of the restricted request is pushed to a test of the old request on the zero section.
An evaluation of the old scalar along the pushed test restricts to an evaluation of the restricted
scalar along the test itself: every raw, background, logarithm and background raw keeps its
representative and reads the old jet of the embedded word. The cutoff of the restricted scalar is
the visible rule, evaluated on the old cutoff domain. Conversely the retained determinations of a
test push to determinations of the pushed test, the cutoffs on the empty domain.
Source: `04-calculus.tex:95–122,141–158,1089–1105`; `05-elimination.tex:723–748`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OrdinaryProducers

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

/-- The visible cutoff evaluated along an input, at a given determination. -/
def visibleEvaluation (t : Tag) (D : Set ℂ) (input : ℂ → ComplexSpace (n + k)) :
    LiftedEvaluation (visibleCutoff Tag (n + k)) D input where
  lift := t
  jet word z := complexIndependentJet word (visibleRule (n + k)) (input z)
  locally_represented z _ :=
    ⟨univ, t, isOpen_univ, mem_univ z, rfl, fun _ _ => ⟨mem_univ _, fun _ => rfl⟩⟩

variable {C : PacketCore Tag F (n + 1) 0} {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
  {reqs : List (Set (ComplexSpace n))} {T : PacketTest F n (0 : Space n) (sectionRequest W reqs)}

/-- The evaluation of the restricted scalar along a test, from the old evaluation along its push.
Source: `04-calculus.tex:95–122,1089–1105`. -/
def sectionEvaluation (E : PacketEvaluation C (sectionTest T)) :
    PacketEvaluation (sectionCore C) T where
  domain := E.domain
  domain_open := E.domain_open
  raw sign α := sectionLiftedEvaluation (funext (sectionPacketTest_input T.unrequire)) (E.raw sign α)
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := fun sign j α hmem => E.requested_band sign j α hmem
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := by
    intro sign j α
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using
      E.raw_lift sign j α
  background sign j l :=
    sectionLiftedEvaluation (funext (sectionPacketTest_input T.unrequire))
      (show LiftedEvaluation (C.background sign j l) (T.geometry.room sign j).domain
          (sectionTest T).input from E.background sign j l)
  logarithm sign j l :=
    sectionLiftedEvaluation (funext (sectionPacketTest_input T.unrequire))
      (show LiftedEvaluation (C.logarithm sign j l) (T.geometry.room sign j).domain
          (sectionTest T).input from E.logarithm sign j l)
  background_lift := by
    intro sign j l
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using
      E.background_lift sign j l
  logarithm_lift := by
    intro sign j l
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using
      E.logarithm_lift sign j l
  background_identity := by
    intro sign j l z hz
    rw [sectionLiftedEvaluation_jet]
    exact E.background_identity sign j l z hz
  logarithm_identity := by
    intro sign j l z hz
    rw [sectionLiftedEvaluation_jet]
    exact E.logarithm_identity sign j l z hz
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw l sign α :=
    sectionLiftedEvaluation (funext (sectionPacketTest_input T.unrequire)) (E.backgroundRaw l sign α)
  backgroundRaw_lift := by
    intro l sign j α
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using
      E.backgroundRaw_lift l sign j α
  terminalLift := E.terminalLift
  raw_terminal_lift := by
    intro sign ν
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using
      E.raw_terminal_lift sign ν
  backgroundRaw_terminal_lift := by
    intro l sign ν
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using
      E.backgroundRaw_terminal_lift l sign ν
  background_zero_prefix := fun l sign j => E.background_zero_prefix l sign j
  background_zero_value := by
    intro l sign j word z hz
    rw [sectionLiftedEvaluation_jet, sectionLiftedEvaluation_jet]
    exact E.background_zero_value l sign j (word.map (embedZeroSectionSlot n k)) z hz
  requested_domains := fun u hu => E.requested_domains u hu
  cutoffDomain := E.cutoffDomain
  cutoff c := visibleEvaluation (E.cutoff c).lift (E.cutoffDomain c) T.input

theorem sectionEvaluation_raw_jet (E : PacketEvaluation C (sectionTest T)) (sign : Bool)
    (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((sectionEvaluation E).raw sign α).jet word z = (E.raw sign α).jet (word.map (embedZeroSectionSlot n k)) z :=
  rfl

theorem sectionEvaluation_background_jet (E : PacketEvaluation C (sectionTest T)) (sign : Bool)
    (j l : Fin m) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((sectionEvaluation E).background sign j l).jet word z =
      (E.background sign j l).jet (word.map (embedZeroSectionSlot n k)) z :=
  rfl

theorem sectionEvaluation_logarithm_jet (E : PacketEvaluation C (sectionTest T)) (sign : Bool)
    (j l : Fin m) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((sectionEvaluation E).logarithm sign j l).jet word z =
      (E.logarithm sign j l).jet (word.map (embedZeroSectionSlot n k)) z :=
  rfl

theorem sectionEvaluation_backgroundRaw_jet (E : PacketEvaluation C (sectionTest T)) (l : Fin m)
    (sign : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((sectionEvaluation E).backgroundRaw l sign α).jet word z =
      (E.backgroundRaw l sign α).jet (word.map (embedZeroSectionSlot n k)) z :=
  rfl

theorem sectionEvaluation_cutoff_jet (E : PacketEvaluation C (sectionTest T)) (c : C.Cutoff)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((sectionEvaluation E).cutoff c).jet word z = complexIndependentJet word (visibleRule (n + k)) (T.input z) :=
  rfl

/-- Every evaluation of the visible cutoff on a domain reads the rule along the input there. -/
theorem visibleCutoff_evaluation_jet {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (E : LiftedEvaluation (visibleCutoff Tag (n + k)) D input) {z : ℂ} (hz : z ∈ D)
    (word : List (ComplexDerivativeSlot (n + k))) :
    E.jet word z = complexIndependentJet word (visibleRule (n + k)) (input z) := by
  obtain ⟨V, r, _, hzV, _, hrep⟩ := E.locally_represented z hz
  exact (hrep z ⟨hzV, hz⟩).2 word

/-- The retained determinations of a test push to determinations of the pushed test. The cutoffs
are read on the empty domain, at the determination of the given cutoff.
Source: `04-calculus.tex:95–122,1089–1105`. -/
def pushFlagEvaluation (S : PacketFlagEvaluation (sectionCore C) T) :
    PacketFlagEvaluation C (sectionTest T) where
  lift := S.lift
  root_lifts := S.root_lifts
  background sign j l :=
    pushSectionLiftedEvaluation (funext (sectionPacketTest_input T.unrequire))
      (show LiftedEvaluation ((pullbackCore C).background sign j l)
          ((sectionTest T).geometry.room sign j).domain T.input from S.background sign j l)
  logarithm sign j l :=
    pushSectionLiftedEvaluation (funext (sectionPacketTest_input T.unrequire))
      (show LiftedEvaluation ((pullbackCore C).logarithm sign j l)
          ((sectionTest T).geometry.room sign j).domain T.input from S.logarithm sign j l)
  background_lift := by
    intro sign j l
    simpa [pushSectionLiftedEvaluation, realignLiftedEvaluation, pushLiftedEvaluation] using
      S.background_lift sign j l
  logarithm_lift := by
    intro sign j l
    simpa [pushSectionLiftedEvaluation, realignLiftedEvaluation, pushLiftedEvaluation] using
      S.logarithm_lift sign j l
  background_identity := by
    intro sign j l z hz
    have h := pushSectionLiftedEvaluation_jet_embed (funext (sectionPacketTest_input T.unrequire))
      (show LiftedEvaluation ((pullbackCore C).background sign j l)
          ((sectionTest T).geometry.room sign j).domain T.input from S.background sign j l) [] hz
    simp only [List.map_nil] at h
    rw [h]
    exact S.background_identity sign j l z hz
  logarithm_identity := by
    intro sign j l z hz
    have h := pushSectionLiftedEvaluation_jet_embed (funext (sectionPacketTest_input T.unrequire))
      (show LiftedEvaluation ((pullbackCore C).logarithm sign j l)
          ((sectionTest T).geometry.room sign j).domain T.input from S.logarithm sign j l) [] hz
    simp only [List.map_nil] at h
    rw [h]
    exact S.logarithm_identity sign j l z hz
  cutoffDomain _ := ∅
  cutoff c :=
    { lift := (S.cutoff c).lift
      jet := fun _ _ => 0
      locally_represented := fun _ hz => hz.elim }

theorem pushFlagEvaluation_lift (S : PacketFlagEvaluation (sectionCore C) T) :
    (pushFlagEvaluation S).lift = S.lift := rfl

#print axioms visibleEvaluation
#print axioms sectionEvaluation
#print axioms visibleCutoff_evaluation_jet
#print axioms pushFlagEvaluation

end Hilbert16.CleanRoom
