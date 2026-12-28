import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphListSeed
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # Cutoff overlaps in responses to a supplied graph seed -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {T : PacketTest F n b R} {T' : PacketTest F n b W}

/-- The retained test inputs identify the entire independent complex input function.
Source: `04-calculus.tex:34–42,95–109,223–241`. -/
theorem sameInputs_graph_input (same : T.SameInputs T') : T.input = T'.input := by
  obtain ⟨free, _, _, _, _, ordinary⟩ := same
  funext z
  simp only [PacketTest.input, free, ordinary]

/-- A lift and an independent input determine every independent jet on the
overlap of two covered evaluations. Source: `04-calculus.tex:95–109`. -/
theorem evaluationJet_eq_of_sameLift {g : LiftedFunction Tag (n + k)} {D D' : Set ℂ}
    {x y : ℂ → ComplexSpace (n + k)} (E : LiftedEvaluation g D x) (E' : LiftedEvaluation g D' y)
    {z : ℂ} (atE : z ∈ D) (atE' : z ∈ D') (input : x z = y z)
    (mark : E.lift = E'.lift) (word : List (ComplexDerivativeSlot (n + k))) :
    E.jet word z = E'.jet word z := by
  obtain ⟨r, first⟩ := E.sample_representative atE
  obtain ⟨s, second⟩ := E'.sample_representative atE'
  have inSecond : x z ∈ g.domain s.representative := input.symm ▸ s.contains
  have germ : g.value r.representative =ᶠ[𝓝 (x z)] g.value s.representative := by
    filter_upwards [(g.domain_open _).mem_nhds r.contains, (g.domain_open _).mem_nhds inSecond] with w hw hw'
    exact g.overlap r.representative s.representative (r.same_lift.trans (mark.trans s.same_lift.symm)) ⟨hw, hw'⟩
  calc
    _ = complexIndependentJet word (g.value r.representative) (x z) := first word
    _ = complexIndependentJet word (g.value s.representative) (x z) :=
      (complexIndependentJet_eventuallyEq germ word).eq_of_nhds
    _ = complexIndependentJet word (g.value s.representative) (y z) := congrArg _ input
    _ = _ := (second word).symm

/-- At each cutoff overlap, agreement of the two actual local germs gives every
independent derivative of the cutoff. Source: `04-calculus.tex:95–109,115–122,407–429`. -/
theorem seed_cutoff_overlap_of_germs (seed : PacketFlagEvaluation C T)
    (out : PacketFlagEvaluation C T') (same : T'.SameInputs T)
    (germs : ∀ c z, z ∈ out.cutoffDomain c → z ∈ seed.cutoffDomain c →
      ∃ (r : RepresentativeAt (C.cutoff c) (out.cutoff c).lift (T'.input z))
        (s : RepresentativeAt (C.cutoff c) (seed.cutoff c).lift (T.input z)),
        (C.cutoff c).value r.representative =ᶠ[𝓝 (T'.input z)] (C.cutoff c).value s.representative) :
    ∀ c word z, z ∈ out.cutoffDomain c → z ∈ seed.cutoffDomain c →
      (out.cutoff c).jet word z = (seed.cutoff c).jet word z := by
  intro c word z atOut atSeed
  obtain ⟨r, s, germ⟩ := germs c z atOut atSeed
  calc
    _ = complexIndependentJet word ((C.cutoff c).value r.representative) (T'.input z) :=
      Hilbert16.PacketCalculus.evaluation_jet_at_representative (out.cutoff c) atOut r word
    _ = complexIndependentJet word ((C.cutoff c).value s.representative) (T'.input z) :=
      (complexIndependentJet_eventuallyEq germ word).eq_of_nhds
    _ = complexIndependentJet word ((C.cutoff c).value s.representative) (T.input z) :=
      congrArg _ (congrFun (sameInputs_graph_input same) z)
    _ = _ := (Hilbert16.PacketCalculus.evaluation_jet_at_representative (seed.cutoff c) atSeed s word).symm

/-- When the chosen representative has the seed's own cutoff mark, ordinary atlas
overlap supplies the needed cutoff germ equality. Source: `04-calculus.tex:95–109`. -/
theorem seed_cutoff_overlap_of_marks (seed : PacketFlagEvaluation C T)
    (out : PacketFlagEvaluation C T') (same : T'.SameInputs T)
    (marks : ∀ c z, z ∈ out.cutoffDomain c → z ∈ seed.cutoffDomain c →
      (out.cutoff c).lift = (seed.cutoff c).lift) :
    ∀ c word z, z ∈ out.cutoffDomain c → z ∈ seed.cutoffDomain c →
      (out.cutoff c).jet word z = (seed.cutoff c).jet word z := by
  intro c word z atOut atSeed
  exact evaluationJet_eq_of_sameLift (out.cutoff c) (seed.cutoff c) atOut atSeed
    (congrFun (sameInputs_graph_input same) z) (marks c z atOut atSeed) word

/-- At matching band marks, the evaluation identifies all logarithms and
backgrounds on their common room. Source: `04-calculus.tex:95–109,141–158,223–241`. -/
theorem seed_band_values_of_marks (seed : PacketFlagEvaluation C T)
    (out : PacketFlagEvaluation C T') (same : T'.SameInputs T)
    (marks : ∀ sign j, out.lift sign j = seed.lift sign j)
    (narrow : ∀ sign j, (T'.geometry.room sign j).domain ⊆ (T.geometry.room sign j).domain) :
    ∀ sign j z, z ∈ (T'.geometry.room sign j).domain →
      (T'.geometry.determination sign j).background z = (T.geometry.determination sign j).background z ∧
      ∀ l, (T'.geometry.determination sign j).logarithm l z = (T.geometry.determination sign j).logarithm l z := by
  intro sign j z atOut
  have atSeed := narrow sign j atOut
  have input := congrFun (sameInputs_graph_input same) z
  refine ⟨?_, ?_⟩
  · funext l
    rw [← out.background_identity sign j l z atOut, ← seed.background_identity sign j l z atSeed]
    exact evaluationJet_eq_of_sameLift (out.background sign j l) (seed.background sign j l) atOut atSeed
      input ((out.background_lift sign j l).trans ((marks sign j).trans (seed.background_lift sign j l).symm)) []
  · intro l
    rw [← out.logarithm_identity sign j l z atOut, ← seed.logarithm_identity sign j l z atSeed]
    exact evaluationJet_eq_of_sameLift (out.logarithm sign j l) (seed.logarithm sign j l) atOut atSeed
      input ((out.logarithm_lift sign j l).trans ((marks sign j).trans (seed.logarithm_lift sign j l).symm)) []

#print axioms sameInputs_graph_input
#print axioms evaluationJet_eq_of_sameLift
#print axioms seed_cutoff_overlap_of_germs
#print axioms seed_cutoff_overlap_of_marks
#print axioms seed_band_values_of_marks

end Hilbert16.CleanRoom
