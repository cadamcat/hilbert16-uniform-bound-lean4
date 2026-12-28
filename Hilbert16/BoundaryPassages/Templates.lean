import Mathlib.Data.Set.Finite.List
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Subdivision.Boundary.BoundaryEvents
import Hilbert16.Blueprint.Subdivision.Boundary.Image
import Hilbert16.Blueprint.Subdivision.Boundary.RegularBoundaryArc
import Hilbert16.Blueprint.Subdivision.Boundary.Tangent
import Hilbert16.Blueprint.Subdivision.Boundary.Transverse
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.Covers.TerminalForms
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.GeometricLetter
import Hilbert16.Blueprint.Subdivision.Templates.GeometricTemplates
import Hilbert16.Blueprint.Subdivision.Templates.GeometricWordRepresentation
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.BoundaryPassages.Boundary
import Hilbert16.BoundaryPassages.Counting
import Hilbert16.BoundaryPassages.Representations
import Hilbert16.BoundaryPassages.Tangency
import Hilbert16.Challenge
import Hilbert16.Graphs.FiniteJetGraphs
/-! # Finite alphabets of bounded geometric passage words -/

noncomputable section

namespace Hilbert16.BoundaryPassages

open Set Hilbert16.Blueprint

/-- All nonempty geometric words of length at most the prescribed bound. -/
def boundedGeometricWords (pieces lengthBound : ℕ) : Finset (List (GeometricLetter pieces)) :=
  ((List.finite_length_le (GeometricLetter pieces) lengthBound).toFinset).filter (· ≠ [])

@[simp] theorem mem_boundedGeometricWords {pieces lengthBound : ℕ}
    (w : List (GeometricLetter pieces)) :
    w ∈ boundedGeometricWords pieces lengthBound ↔ w ≠ [] ∧ w.length ≤ lengthBound := by
  simp [boundedGeometricWords, and_comm]

/-- A uniform length bound on actual representations produces the coefficient-independent list. -/
theorem geometricTemplates_of_bounded_representations
    {d a : ℕ} {A : PolynomialFieldFamily d a} (S : ScalarCover A)
    (lengthBound exceptionBound : ℕ) (exceptions : PolynomialVectorField → Set (Set Plane))
    (hcount : ∀ V, V.DegreeLE d → (exceptions V).encard ≤ exceptionBound)
    (hperiodic : ∀ V C, C ∈ exceptions V → IsPeriodicOrbit V C)
    (hcomplete : ∀ V, V.DegreeLE d → ∀ C, IsPeriodicOrbit V C → C ⊆ square →
      C ∉ exceptions V → ∃ w, w.length ≤ lengthBound ∧
        Nonempty (GeometricWordRepresentation S V C w)) :
    Nonempty (GeometricTemplates S) := by
  refine ⟨{
    lengthBound := lengthBound
    words := boundedGeometricWords S.count lengthBound
    nonempty := fun w hw => (mem_boundedGeometricWords w).mp hw |>.1
    bounded := fun w hw => (mem_boundedGeometricWords w).mp hw |>.2
    exceptionBound := exceptionBound
    exceptions := exceptions
    exception_count := hcount
    exceptions_periodic := hperiodic
    complete := ?_ }⟩
  intro V hV C hC hsquare hnot
  obtain ⟨w, hw, ⟨representation⟩⟩ := hcomplete V hV C hC hsquare hnot
  refine ⟨w, (mem_boundedGeometricWords w).mpr ⟨?_, hw⟩, ⟨representation⟩⟩
  intro heq
  have hn := representation.nonempty
  simpa [heq] using hn

/-- Finite tangential exceptions and a bounded cutting construction suffice for templates. -/
theorem geometricTemplates_of_bounded_event_passages
    {d a : ℕ} {A : PolynomialFieldFamily d a} (S : ScalarCover A) (N lengthBound : ℕ)
    (events : BoundaryEvents A
      (fun p => {z | Fin.append p (planeCoordinates z) ∈ S.boundary}) N)
    (hpassages : ∀ V, V.DegreeLE d → ∀ C, IsPeriodicOrbit V C → C ⊆ square →
      C ∉ tangentialExceptions V (events.arc (A.parameter V)) →
      ∃ w, w.length ≤ lengthBound ∧ Nonempty (GeometricWordRepresentation S V C w)) :
    Nonempty (GeometricTemplates S) := by
  apply geometricTemplates_of_bounded_representations S lengthBound N
    (fun V => tangentialExceptions V (events.arc (A.parameter V)))
  · intro V _
    have harc : events.arcCount (A.parameter V) ≤ N := by
      have := events.bounded (A.parameter V)
      omega
    exact (tangentialExceptions_encard V _).trans (by exact_mod_cast harc)
  · intro V C hC
    exact hC.1
  · exact hpassages

/-- The actual cutting construction turns transverse crossing bounds into finite templates. -/
theorem geometricTemplates_of_transverse_crossings
    {d a : ℕ} {A : PolynomialFieldFamily d a} (S : ScalarCover A) (N : ℕ)
    (events : BoundaryEvents A
      (fun p => {z | Fin.append p (planeCoordinates z) ∈ S.boundary}) N)
    (htrans : ∀ V (B : RegularBoundaryArc), B.Transverse V → ∀ C,
      IsPeriodicOrbit V C → (C ∩ B.image).Subsingleton) :
    Nonempty (GeometricTemplates S) := by
  apply geometricTemplates_of_bounded_event_passages S N (3 * (N + 1) + 1) events
  intro V hV C hC hsquare hnot
  apply bounded_representation_of_event_bound S V hV C hC hsquare N
  have hrecovery := A.recovery V hV
  have hC' : IsPeriodicOrbit (A.field (A.parameter V)) C := by
    simpa only [hrecovery] using hC
  apply boundary_events_encard events (A.parameter V) C hC' hsquare
    (by simpa only [hrecovery] using hnot)
  · intro j hj
    exact htrans _ _ hj C hC'
  · intro j hj hinter
    exact tangent_arc_subset_periodic_orbit _ _ hj C hC' hinter

#print axioms geometricTemplates_of_bounded_representations
#print axioms geometricTemplates_of_bounded_event_passages
#print axioms geometricTemplates_of_transverse_crossings

end Hilbert16.BoundaryPassages

namespace Hilbert16.Blueprint.Packages

/-- Actual boundary events and physical graph connectors give a finite list of passage words. -/
theorem finite_passage_templates_proof {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (ε : ℝ) (hε : 0 < ε)
    (hS : S.TerminalForms ε) (N : ℕ)
    (events : BoundaryEvents A
      (fun p => {z | Fin.append p (planeCoordinates z) ∈ S.boundary}) N) :
    Nonempty (GeometricTemplates S) := by
  apply Hilbert16.BoundaryPassages.geometricTemplates_of_transverse_crossings S N events
  intro V B hB C hC
  exact (boundary_arc_crossings_proof V B).1 hB C hC

#print axioms finite_passage_templates_proof

end Hilbert16.Blueprint.Packages
