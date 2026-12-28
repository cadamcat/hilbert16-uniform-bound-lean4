import Mathlib.Data.Set.Card.Arithmetic
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Subdivision.Boundary.BoundaryEvents
import Hilbert16.Blueprint.Subdivision.Boundary.Image
import Hilbert16.Blueprint.Subdivision.Boundary.RegularBoundaryArc
import Hilbert16.Blueprint.Subdivision.Boundary.Tangent
import Hilbert16.Blueprint.Subdivision.Boundary.Transverse
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoundaryPassages.Crossings
import Hilbert16.Challenge
/-! # Bounds for tangential exceptions and boundary events -/

noncomputable section

namespace Hilbert16.BoundaryPassages

open Set Hilbert16.Blueprint

/-- Periodic orbits containing one of the specified nonsingular tangent arcs. -/
def tangentialExceptions {n : ℕ} (V : PolynomialVectorField)
    (arcs : Fin n → RegularBoundaryArc) : Set (Set Plane) :=
  {C | IsPeriodicOrbit V C ∧ ∃ j, (arcs j).Tangent V ∧ (arcs j).image ⊆ C}

theorem regularBoundaryArc_image_nonempty (A : RegularBoundaryArc) : A.image.Nonempty :=
  A.interval_nonempty.image A.curve

/-- One nonempty boundary arc can be contained in at most one periodic orbit. -/
theorem orbits_containing_arc_subsingleton (V : PolynomialVectorField) (A : RegularBoundaryArc) :
    {C | IsPeriodicOrbit V C ∧ A.image ⊆ C}.Subsingleton := by
  intro C hC D hD
  obtain ⟨x, hx⟩ := regularBoundaryArc_image_nonempty A
  exact periodic_orbits_eq_of_inter hC.1 hD.1 ⟨x, hC.2 hx, hD.2 hx⟩

/-- The number of tangential exceptions is bounded by the number of arcs. -/
theorem tangentialExceptions_encard {n : ℕ} (V : PolynomialVectorField)
    (arcs : Fin n → RegularBoundaryArc) : (tangentialExceptions V arcs).encard ≤ n := by
  have hsub : tangentialExceptions V arcs ⊆
      ⋃ j, {C | IsPeriodicOrbit V C ∧ (arcs j).image ⊆ C} := by
    rintro C ⟨hC, j, _, hj⟩
    exact mem_iUnion.mpr ⟨j, hC, hj⟩
  calc
    (tangentialExceptions V arcs).encard ≤
        (⋃ j, {C | IsPeriodicOrbit V C ∧ (arcs j).image ⊆ C}).encard := encard_mono hsub
    _ ≤ ∑ j, ({C | IsPeriodicOrbit V C ∧ (arcs j).image ⊆ C}).encard :=
      encard_iUnion_le_of_fintype _
    _ ≤ ∑ _j : Fin n, (1 : ℕ∞) := Finset.sum_le_sum fun j _ =>
      encard_le_one_iff_subsingleton.mpr (orbits_containing_arc_subsingleton V (arcs j))
    _ = n := by simp

/-- Away from the tangential exceptions, crossing and containment give a uniform event bound. -/
theorem boundary_events_encard {d a : ℕ} {A : PolynomialFieldFamily d a}
    {boundary : Space a → Set Plane} {N : ℕ} (events : BoundaryEvents A boundary N)
    (p : Space a) (C : Set Plane) (hC : IsPeriodicOrbit (A.field p) C) (hsquare : C ⊆ square)
    (hnot : C ∉ tangentialExceptions (A.field p) (events.arc p))
    (htrans : ∀ j, (events.arc p j).Transverse (A.field p) →
      (C ∩ (events.arc p j).image).Subsingleton)
    (htangent : ∀ j, (events.arc p j).Tangent (A.field p) →
      (C ∩ (events.arc p j).image).Nonempty → (events.arc p j).image ⊆ C) :
    (C ∩ boundary p).encard ≤ N := by
  have harc : ∀ j, (C ∩ (events.arc p j).image).Subsingleton := by
    intro j
    rcases events.classification p j with htr | htan | heq
    · exact htrans j htr
    · intro x hx y hy
      exact (hnot ⟨hC, j, htan, htangent j htan ⟨x, hx⟩⟩).elim
    · intro x hx y hy
      exact (periodic_orbit_nonzero hC hx.1 (heq x hx.2)).elim
  have hsub : C ∩ boundary p ⊆
      range (events.point p) ∪ ⋃ j, C ∩ (events.arc p j).image := by
    intro x hx
    rcases events.covers p C hC hsquare hx with hp | ha
    · exact Or.inl hp
    · obtain ⟨j, hj⟩ := mem_iUnion.mp ha
      exact Or.inr (mem_iUnion.mpr ⟨j, hx.1, hj⟩)
  have hp : (range (events.point p)).encard ≤ events.pointCount p := by
    simpa only [image_univ, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      using encard_image_le (events.point p) univ
  have ha : (⋃ j, C ∩ (events.arc p j).image).encard ≤ events.arcCount p := by
    calc
      _ ≤ ∑ j, (C ∩ (events.arc p j).image).encard := encard_iUnion_le_of_fintype _
      _ ≤ ∑ _j : Fin (events.arcCount p), (1 : ℕ∞) :=
        Finset.sum_le_sum fun j _ => encard_le_one_iff_subsingleton.mpr (harc j)
      _ = events.arcCount p := by simp
  calc
    _ ≤ (range (events.point p) ∪ ⋃ j, C ∩ (events.arc p j).image).encard := encard_mono hsub
    _ ≤ (range (events.point p)).encard + (⋃ j, C ∩ (events.arc p j).image).encard :=
      encard_union_le _ _
    _ ≤ (events.pointCount p : ℕ∞) + (events.arcCount p : ℕ∞) := add_le_add hp ha
    _ ≤ N := by exact_mod_cast events.bounded p

#print axioms tangentialExceptions_encard
#print axioms boundary_events_encard

end Hilbert16.BoundaryPassages
