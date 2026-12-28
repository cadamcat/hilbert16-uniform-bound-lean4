import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Subdivision.Boundary.BoundaryEvents
import Hilbert16.Blueprint.Subdivision.Boundary.Image
import Hilbert16.Blueprint.Subdivision.Boundary.RegularBoundaryArc
import Hilbert16.Blueprint.Subdivision.Boundary.Tangent
import Hilbert16.Blueprint.Subdivision.Boundary.Transverse
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.Covers.TerminalForms
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.GeometricLetter
import Hilbert16.Blueprint.Subdivision.Templates.GeometricTemplates
import Hilbert16.Blueprint.Subdivision.Templates.GeometricWordRepresentation
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ConnectorCatalog
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoundaryPassages.Boundary
import Hilbert16.BoundaryPassages.Counting
import Hilbert16.BoundaryPassages.Templates
import Hilbert16.Challenge
import Hilbert16.TerminalModels.CatalogPassages
import Hilbert16.TerminalModels.CatalogRepresentations
/-! # Assembly of finite terminal catalogs from actual boundary events

Short connector choices and the scalar piece catalogs share one finite
alphabet. Tangential boundary orbits stay exceptions. Every other periodic
orbit in the square is a bounded geometric word with an actual terminal
subarc on each letter.
Source: 09-subdivision.tex:716–795; 11-counting.tex:249–313.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

open Hilbert16.TerminalModels Hilbert16.BoundaryPassages Set

/-- Short connector choices and scalar piece catalogs retain the same
uniformly bounded geometric words and tangential exceptions.
Source: 09-subdivision.tex:716–795; 11-counting.tex:249–313. -/
theorem terminal_catalog_assembly_proof {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (ε : ℝ) (hε : 0 < ε) (hS : S.TerminalForms ε)
    (N : ℕ) (events : BoundaryEvents A
      (fun p => {z | Fin.append p (planeCoordinates z) ∈ S.boundary}) N)
    (pieces : ∀ j, TerminalPieceCatalog (S.piece j)) (connectors : ConnectorCatalog d) :
    ∃ T : GeometricTemplates S, Nonempty (TerminalCatalog T) := by
  classical
  let lengthBound := 3 * (N + 1) + 1
  let exceptions : PolynomialVectorField → Set (Set Plane) :=
    fun V => tangentialExceptions V (events.arc (A.parameter V))
  have hcount : ∀ V, V.DegreeLE d → (exceptions V).encard ≤ N := by
    intro V _
    have harc : events.arcCount (A.parameter V) ≤ N := by
      have h := events.bounded (A.parameter V)
      omega
    exact (tangentialExceptions_encard V _).trans (by exact_mod_cast harc)
  have hperiodic : ∀ V C, C ∈ exceptions V → IsPeriodicOrbit V C := fun _ _ h => h.1
  have hcomplete : ∀ V, V.DegreeLE d → ∀ C, IsPeriodicOrbit V C → C ⊆ square →
      C ∉ exceptions V → ∃ w, w.length ≤ lengthBound ∧
        ∃ R : GeometricWordRepresentation S V C w,
          ∃ chosen : Fin w.length → CatalogIndex pieces connectors,
            (∀ j, catalogGeometric pieces connectors (chosen j) = w.get j) ∧
            ∀ j, Nonempty (TerminalSubarc (catalogLetter pieces connectors (chosen j)) V R.curve
              (R.time j.castSucc) (R.time j.succ)) := by
    intro V hV C hC hsquare hnot
    have hrecovery := A.recovery V hV
    have hC' : IsPeriodicOrbit (A.field (A.parameter V)) C := by
      simpa only [hrecovery] using hC
    apply bounded_catalog_representation_of_event_bound pieces connectors V hV C hC hsquare N
    apply boundary_events_encard events (A.parameter V) C hC' hsquare
      (by simpa only [hrecovery] using hnot)
    · intro j hj
      exact (boundary_arc_crossings_proof _ _).1 hj C hC'
    · intro j hj hinter
      exact (boundary_arc_crossings_proof _ _).2 hj C hC' hinter
  let T : GeometricTemplates S := {
    lengthBound := lengthBound
    words := boundedGeometricWords S.count lengthBound
    nonempty := fun w hw => (mem_boundedGeometricWords w).mp hw |>.1
    bounded := fun w hw => (mem_boundedGeometricWords w).mp hw |>.2
    exceptionBound := N
    exceptions := exceptions
    exception_count := hcount
    exceptions_periodic := hperiodic
    complete := by
      intro V hV C hC hsquare hnot
      obtain ⟨w, hw, R, _, _, _⟩ := hcomplete V hV C hC hsquare hnot
      refine ⟨w, (mem_boundedGeometricWords w).mpr ⟨?_, hw⟩, ⟨R⟩⟩
      intro hempty
      have hn := R.nonempty
      simpa [hempty] using hn }
  let I := CatalogIndex pieces connectors
  let letter : Fin (Fintype.card I) → TerminalLetter :=
    fun j => catalogLetter pieces connectors ((Fintype.equivFin I).symm j)
  let geometric : Fin (Fintype.card I) → GeometricLetter S.count :=
    fun j => catalogGeometric pieces connectors ((Fintype.equivFin I).symm j)
  refine ⟨T, ⟨{
    count := Fintype.card I
    letter := letter
    geometric := geometric
    complete := ?_ }⟩⟩
  intro V hV C hC hsquare hnot
  obtain ⟨w, hw, R, chosen, hgeometric, hterminal⟩ := hcomplete V hV C hC hsquare hnot
  have hword : w ∈ T.words := by
    apply (mem_boundedGeometricWords w).mpr
    refine ⟨?_, hw⟩
    intro hempty
    have hn := R.nonempty
    simpa [hempty] using hn
  refine ⟨w, hword, R, (fun j => Fintype.equivFin I (chosen j)), ?_, ?_⟩
  · intro j
    change catalogGeometric pieces connectors ((Fintype.equivFin I).symm
      (Fintype.equivFin I (chosen j))) = w.get j
    simpa only [Equiv.symm_apply_apply] using hgeometric j
  · intro j
    change Nonempty (TerminalSubarc (catalogLetter pieces connectors
      ((Fintype.equivFin I).symm (Fintype.equivFin I (chosen j)))) V R.curve
        (R.time j.castSucc) (R.time j.succ))
    simpa only [Equiv.symm_apply_apply] using hterminal j

#print axioms terminal_catalog_assembly_proof

end Hilbert16.Blueprint.Packages
