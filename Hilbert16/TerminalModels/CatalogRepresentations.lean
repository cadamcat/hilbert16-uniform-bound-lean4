import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.GeometricLetter
import Hilbert16.Blueprint.Subdivision.Templates.GeometricWordRepresentation
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ConnectorCatalog
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoundaryPassages.Cutting
import Hilbert16.BoundaryPassages.PassageGeometry
import Hilbert16.BoundaryPassages.Representations
import Hilbert16.Challenge
import Hilbert16.Flows.PeriodicCurve
import Hilbert16.TerminalModels.CatalogPassages
/-! # Bounded periodic words retaining actual terminal subarcs -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.BoundaryPassages Set

/-- A subdivision with terminal witnesses gives a geometric word with the
same trajectory and time cuts, retaining every chosen terminal letter. -/
theorem catalog_representation_of_subdivision {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} (pieces : ∀ i, TerminalPieceCatalog (S.piece i)) (connectors : ConnectorCatalog d)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (C : Set Plane)
    (curve : ℝ → Plane) (period : ℝ) (hperiod : 0 < period) (hcurve : IsSolution V curve)
    (hperiodic : Function.Periodic curve period) (himage : C = range curve)
    (hsimple : Set.InjOn curve (Ico 0 period)) {n : ℕ}
    (part : IntervalSubdivision (CatalogPassage pieces connectors V curve) 0 period n) :
    ∃ w, w.length = n ∧ ∃ R : GeometricWordRepresentation S V C w,
      ∃ chosen : Fin w.length → CatalogIndex pieces connectors,
        (∀ j, catalogGeometric pieces connectors (chosen j) = w.get j) ∧
        ∀ j, Nonempty (TerminalSubarc (catalogLetter pieces connectors (chosen j)) V R.curve
          (R.time j.castSucc) (R.time j.succ)) := by
  classical
  have hstrict (j : Fin n) : part.time j.castSucc < part.time j.succ :=
    part.increasing (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)
  choose letter hgeometric hterminal using fun j => part.valid j (hstrict j)
  let w := List.ofFn (fun j => catalogGeometric pieces connectors (letter j))
  have hw : w.length = n := List.length_ofFn
  have hn : 0 < n := by
    by_contra h
    have hnzero : n = 0 := by omega
    have hidx : (Fin.last n : Fin (n + 1)) = 0 := Fin.ext (by simp [hnzero])
    have hend := part.last
    rw [hidx, part.first] at hend
    linarith only [hend, hperiod]
  let time : Fin (w.length + 1) → ℝ := fun j => part.time (Fin.cast (congrArg (· + 1) hw) j)
  have htimefirst : time 0 = 0 := part.first
  have htimelast : time (Fin.last w.length) = period := by
    change part.time (Fin.cast (congrArg (· + 1) hw) (Fin.last w.length)) = period
    rw [show Fin.cast (congrArg (· + 1) hw) (Fin.last w.length) = Fin.last n from Fin.ext hw]
    exact part.last
  have htimeinc : StrictMono time := fun i j hij => part.increasing hij
  have hget (j : Fin w.length) :
      w.get j = catalogGeometric pieces connectors (letter (Fin.cast hw j)) := by
    simp only [w, List.get_ofFn]
  have hlink (j : Fin w.length) :
      GeometricPassage S V curve (w.get j) (time j.castSucc) (time j.succ) := by
    rw [hget]
    exact hgeometric (Fin.cast hw j)
  let R : GeometricWordRepresentation S V C w := {
    degree := hV
    curve := curve
    period := period
    period_positive := hperiod
    solution := hcurve
    periodic := hperiodic
    nonconstant := by
      refine ⟨0, period / 2, ?_⟩
      intro heq
      have h := hsimple (show (0 : ℝ) ∈ Ico 0 period from ⟨le_rfl, hperiod⟩)
        (show period / 2 ∈ Ico 0 period from ⟨by linarith only [hperiod], by linarith only [hperiod]⟩) heq
      linarith only [h, hperiod]
    image := himage
    simple := hsimple
    nonempty := by omega
    time := time
    time_first := htimefirst
    time_last := htimelast
    time_increasing := htimeinc
    admissible := by
      intro j
      have h := hlink j
      cases heq : w.get j <;> rw [heq] at h <;> exact h.1
    orientation := by
      intro j
      have h := hlink j
      cases heq : w.get j <;> rw [heq] at h <;> exact h.2 }
  refine ⟨w, hw, R, (fun j => letter (Fin.cast hw j)), (fun j => (hget j).symm), ?_⟩
  intro j
  exact hterminal (Fin.cast hw j)

/-- The same event bound controls words after terminal witnesses are added
to the passage predicate. No extra link is introduced for kernel choices. -/
theorem bounded_catalog_representation_of_event_bound {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} (pieces : ∀ i, TerminalPieceCatalog (S.piece i)) (connectors : ConnectorCatalog d)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (C : Set Plane)
    (hC : IsPeriodicOrbit V C) (hsquare : C ⊆ square) (N : ℕ)
    (hcount : (C ∩ {z | Fin.append (A.parameter V) (planeCoordinates z) ∈ S.boundary}).encard ≤ N) :
    ∃ w, w.length ≤ 3 * (N + 1) + 1 ∧ ∃ R : GeometricWordRepresentation S V C w,
      ∃ chosen : Fin w.length → CatalogIndex pieces connectors,
        (∀ j, catalogGeometric pieces connectors (chosen j) = w.get j) ∧
        ∀ j, Nonempty (TerminalSubarc (catalogLetter pieces connectors (chosen j)) V R.curve
          (R.time j.castSucc) (R.time j.succ)) := by
  obtain ⟨curve, period, hcurve, hperiod, hperiodic, himage, hsimple, hregular⟩ :=
    Packages.periodic_curve_proof V C hC
  obtain ⟨E, hE, hcover⟩ := finite_period_events hsimple (himage ▸ hcount)
  obtain ⟨n, hn, ⟨part⟩⟩ := exists_bounded_intervalSubdivision E
    (exists_catalog_passage_subdivision pieces connectors V hV curve hcurve hregular hperiod.le) (by
      intro start finish hstart horder hfinish hfree
      apply boundary_free_catalog_passage pieces connectors V hV curve hcurve horder
      · intro t ht
        exact hsquare (himage ▸ mem_range_self t)
      · intro t _
        exact hregular t
      · intro t ht hboundary
        have htE := hcover t ⟨hstart.trans ht.1, ht.2.trans hfinish⟩ hboundary
        exact hfree t htE ht)
  obtain ⟨w, hw, R, chosen, hgeometric, hterminal⟩ := catalog_representation_of_subdivision
    pieces connectors V hV C curve period hperiod hcurve hperiodic himage hsimple part
  refine ⟨w, ?_, R, chosen, hgeometric, hterminal⟩
  omega

#print axioms catalog_representation_of_subdivision
#print axioms bounded_catalog_representation_of_event_bound

end Hilbert16.TerminalModels
