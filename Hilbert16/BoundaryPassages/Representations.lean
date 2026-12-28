import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.GeometricLetter
import Hilbert16.Blueprint.Subdivision.Templates.GeometricWordRepresentation
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.BoundaryPassages.Counting
import Hilbert16.BoundaryPassages.Cutting
import Hilbert16.BoundaryPassages.PassageGeometry
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.Flows.PeriodicCurve
/-! # Actual word representations with bounded length -/

noncomputable section

namespace Hilbert16.BoundaryPassages

open Set Hilbert16.Blueprint

/-- A simple period interval has at most one extra event from its repeated endpoint. -/
theorem finite_period_events {z : ℝ → Plane} {T : ℝ} {B : Set Plane} {N : ℕ}
    (hsimple : Set.InjOn z (Ico 0 T)) (hcount : (range z ∩ B).encard ≤ N) :
    ∃ E : Finset ℝ, E.card ≤ N + 1 ∧
      ∀ t ∈ Icc 0 T, z t ∈ B → t ∈ E := by
  classical
  let E₀ : Set ℝ := Ico 0 T ∩ z ⁻¹' B
  have hc : E₀.encard ≤ N := (encard_le_encard_of_injOn
    (f := z) (s := E₀) (t := range z ∩ B)
    (fun t ht => ⟨⟨t, rfl⟩, ht.2⟩) (hsimple.mono inter_subset_left)).trans hcount
  have hfinite := finite_of_encard_le_coe hc
  have hcard : hfinite.toFinset.card ≤ N := by
    rw [hfinite.encard_eq_coe_toFinset_card] at hc
    exact_mod_cast hc
  refine ⟨insert T hfinite.toFinset, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcard 1), ?_⟩
  intro t ht hB
  rcases ht.2.lt_or_eq with hlt | rfl
  · exact Finset.mem_insert_of_mem (hfinite.mem_toFinset.mpr ⟨⟨ht.1, hlt⟩, hB⟩)
  · exact Finset.mem_insert_self _ _

/-- A subdivision by actual passages supplies the exact periodic word witness. -/
theorem representation_of_passage_subdivision {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (C : Set Plane) (z : ℝ → Plane) (T : ℝ) (hT : 0 < T)
    (hz : IsSolution V z) (hperiodic : Function.Periodic z T)
    (himage : C = range z) (hsimple : Set.InjOn z (Ico 0 T)) {n : ℕ}
    (part : IntervalSubdivision (fun u v => ∃ l, GeometricPassage S V z l u v) 0 T n) :
    ∃ w, w.length = n ∧ Nonempty (GeometricWordRepresentation S V C w) := by
  classical
  choose letter hletter using part.valid
  let w := List.ofFn letter
  have hw : w.length = n := List.length_ofFn
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    have hidx : (Fin.last n : Fin (n + 1)) = 0 := Fin.ext (by simpa [hn0])
    have hend := part.last
    rw [hidx, part.first] at hend
    linarith
  let time : Fin (w.length + 1) → ℝ := fun j =>
    part.time (Fin.cast (congrArg (· + 1) hw) j)
  have htimefirst : time 0 = 0 := part.first
  have htimelast : time (Fin.last w.length) = T := by
    change part.time (Fin.cast (congrArg (· + 1) hw) (Fin.last w.length)) = T
    rw [show Fin.cast (congrArg (· + 1) hw) (Fin.last w.length) = Fin.last n from Fin.ext hw]
    exact part.last
  have htimeinc : StrictMono time := by
    intro i j hij
    exact part.increasing hij
  have hget (j : Fin w.length) : w.get j = letter (Fin.cast hw j) := by
    simp only [w, List.get_ofFn]
  have hlink (j : Fin w.length) :
      GeometricPassage S V z (w.get j) (time j.castSucc) (time j.succ) := by
    rw [hget]
    exact hletter (Fin.cast hw j)
  refine ⟨w, hw, ⟨{
    degree := hV
    curve := z
    period := T
    period_positive := hT
    solution := hz
    periodic := hperiodic
    nonconstant := ?_
    image := himage
    simple := hsimple
    nonempty := by omega
    time := time
    time_first := htimefirst
    time_last := htimelast
    time_increasing := htimeinc
    admissible := ?_
    orientation := ?_ }⟩⟩
  · refine ⟨0, T / 2, ?_⟩
    intro heq
    have := hsimple (show (0 : ℝ) ∈ Ico 0 T from ⟨le_rfl, hT⟩)
      (show T / 2 ∈ Ico 0 T from ⟨by linarith, by linarith⟩) heq
    linarith
  · intro j
    have h := hlink j
    cases heq : w.get j <;> rw [heq] at h <;> exact h.1
  · intro j
    have h := hlink j
    cases heq : w.get j <;> rw [heq] at h <;> exact h.2

/-- A uniform event bound yields actual uniformly bounded passage representations. -/
theorem bounded_representation_of_event_bound {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (C : Set Plane) (hC : IsPeriodicOrbit V C) (hsquare : C ⊆ square) (N : ℕ)
    (hcount : (C ∩ {w | Fin.append (A.parameter V) (planeCoordinates w) ∈ S.boundary}).encard ≤ N) :
    ∃ w, w.length ≤ 3 * (N + 1) + 1 ∧ Nonempty (GeometricWordRepresentation S V C w) := by
  obtain ⟨z, T, hz, hT, hperiodic, himage, hsimple, hregular⟩ :=
    Packages.periodic_curve_proof V C hC
  obtain ⟨E, hE, hcover⟩ := finite_period_events hsimple (himage ▸ hcount)
  obtain ⟨n, hn, ⟨part⟩⟩ := exists_bounded_intervalSubdivision E
    (exists_intervalSubdivision_passages S V z (Hilbert16.Flows.IsSolution.continuous hz)
      hregular hT.le) (by
      intro x y hx hxy hy hfree
      apply boundary_free_passage S V hV z (Hilbert16.Flows.IsSolution.continuous hz) hxy.le
      · intro t ht
        exact hsquare (himage ▸ mem_range_self t)
      · intro t _
        exact hregular t
      · intro t ht hboundary
        have htE := hcover t ⟨hx.trans ht.1, ht.2.trans hy⟩ hboundary
        exact hfree t htE ht)
  obtain ⟨w, hw, hrepr⟩ := representation_of_passage_subdivision S V hV C z T hT hz
    hperiodic himage hsimple part
  exact ⟨w, hw.le.trans (hn.trans (by omega)), hrepr⟩

#print axioms finite_period_events
#print axioms representation_of_passage_subdivision
#print axioms bounded_representation_of_event_bound

end Hilbert16.BoundaryPassages
