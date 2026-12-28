import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.GeometricLetter
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ConnectorCatalog
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoundaryPassages.Cutting
import Hilbert16.BoundaryPassages.PassageGeometry
import Hilbert16.BoundaryPassages.Templates
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
/-! # Closed passages with finite terminal letter choices -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.BoundaryPassages Set Filter
open scoped Topology

abbrev CatalogIndex {d a : ℕ} {A : PolynomialFieldFamily d a} {S : ScalarCover A}
    (pieces : ∀ i, TerminalPieceCatalog (S.piece i)) (connectors : ConnectorCatalog d) :=
  (Σ i : Fin S.count, Fin (pieces i).count × Bool) ⊕ (Fin connectors.count × Bool × Bool)

def catalogLetter {d a : ℕ} {A : PolynomialFieldFamily d a} {S : ScalarCover A}
    (pieces : ∀ i, TerminalPieceCatalog (S.piece i)) (connectors : ConnectorCatalog d) :
    CatalogIndex pieces connectors → TerminalLetter
  | .inl ⟨i, j, _⟩ => (pieces i).letter j
  | .inr ⟨j, _, _⟩ => connectors.letter j

def catalogGeometric {d a : ℕ} {A : PolynomialFieldFamily d a} {S : ScalarCover A}
    (pieces : ∀ i, TerminalPieceCatalog (S.piece i)) (connectors : ConnectorCatalog d) :
    CatalogIndex pieces connectors → GeometricLetter S.count
  | .inl ⟨i, _, forward⟩ => .interior i forward
  | .inr ⟨_, horizontal, forward⟩ => .connector horizontal forward

/-- The strict link predicate retains both its geometric label and its
actual terminal subarc witness. Weak links are allowed during subdivision. -/
def CatalogPassage {d a : ℕ} {A : PolynomialFieldFamily d a} {S : ScalarCover A}
    (pieces : ∀ i, TerminalPieceCatalog (S.piece i)) (connectors : ConnectorCatalog d)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ) : Prop :=
  start < finish → ∃ k : CatalogIndex pieces connectors,
    GeometricPassage S V curve (catalogGeometric pieces connectors k) start finish ∧
      Nonempty (TerminalSubarc (catalogLetter pieces connectors k) V curve start finish)

theorem exists_signed_physical_clock (v : Plane) (hv : v ≠ 0) :
    ∃ horizontal forward : Bool, 0 < clockSign forward * physicalClock horizontal v := by
  have hcomponent : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (Prod.ext h.1 h.2)
  rcases hcomponent with h | h
  · rcases lt_or_gt_of_ne h with h | h
    · exact ⟨true, false, by simpa [clockSign, physicalClock] using neg_pos.mpr h⟩
    · exact ⟨true, true, by simpa [clockSign, physicalClock] using h⟩
  · rcases lt_or_gt_of_ne h with h | h
    · exact ⟨false, false, by simpa [clockSign, physicalClock] using neg_pos.mpr h⟩
    · exact ⟨false, true, by simpa [clockSign, physicalClock] using h⟩

/-- Connector completeness and a nonzero physical component give a whole
time neighborhood on which all strict closed links have terminal witnesses. -/
theorem exists_local_catalog_passage {d a : ℕ} {A : PolynomialFieldFamily d a} {S : ScalarCover A}
    (pieces : ∀ i, TerminalPieceCatalog (S.piece i)) (connectors : ConnectorCatalog d)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane)
    (hcurve : IsSolution V curve) (t : ℝ) (hv : V.toFun (curve t) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ start finish,
      start ∈ Ioo (t - δ) (t + δ) → finish ∈ Ioo (t - δ) (t + δ) →
      CatalogPassage pieces connectors V curve start finish := by
  obtain ⟨δT, hδT, hterminal⟩ := connectors.complete V hV curve hcurve t hv
  obtain ⟨horizontal, forward, hpositive⟩ := exists_signed_physical_clock _ hv
  let U : Set Plane := {z | 0 < clockSign forward * physicalClock horizontal (V.toFun z)}
  have hU : IsOpen U := isOpen_lt continuous_const
    (continuous_const.mul ((physicalClock_continuous horizontal).comp
      (Hilbert16.Flows.PolynomialVectorField.contDiff V).continuous))
  have hnear : ∀ᶠ s in 𝓝 t, curve s ∈ U :=
    (hcurve t).continuousAt (hU.mem_nhds hpositive)
  obtain ⟨δV, hδV, hroom⟩ := Metric.mem_nhds_iff.mp hnear
  let δ := min δT δV
  have hδ : 0 < δ := lt_min hδT hδV
  refine ⟨δ, hδ, ?_⟩
  intro start finish hs hf horder
  have hδT' : δ ≤ δT := min_le_left _ _
  have hδV' : δ ≤ δV := min_le_right _ _
  obtain ⟨j, hj⟩ := hterminal start finish
    (by linarith only [hs.1, hδT']) horder (by linarith only [hf.2, hδT'])
  have hsub (s : ℝ) (hs' : s ∈ Icc start finish) : curve s ∈ U := by
    have hball : s ∈ Metric.ball t δV := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith only [hs.1, hf.2, hs'.1, hs'.2, hδV']
    exact hroom hball
  refine ⟨.inr (j, horizontal, forward), ?_, hj⟩
  exact ⟨⟨U, hU, hsub, fun z hz =>
    (mul_ne_zero_iff.mp (show 0 < clockSign forward * physicalClock horizontal (V.toFun z) from hz).ne').2⟩,
    hsub⟩

/-- A compact regular solution admits an initial subdivision with actual
terminal connector witnesses, before the event bound compresses it. -/
theorem exists_catalog_passage_subdivision {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} (pieces : ∀ i, TerminalPieceCatalog (S.piece i)) (connectors : ConnectorCatalog d)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane)
    (hcurve : IsSolution V curve) (hv : ∀ t, V.toFun (curve t) ≠ 0)
    {start finish : ℝ} (horder : start ≤ finish) :
    ∃ n, Nonempty (IntervalSubdivision (CatalogPassage pieces connectors V curve) start finish n) := by
  choose δ hδ hpassage using fun t => exists_local_catalog_passage pieces connectors V hV curve hcurve t (hv t)
  let room : ℝ → Set (Icc start finish) := fun t => {s | (s : ℝ) ∈ Ioo (t - δ t) (t + δ t)}
  apply intervalSubdivision_of_open_cover horder room
    (fun t => isOpen_Ioo.preimage continuous_subtype_val) ?_ ?_
  · intro s _
    exact mem_iUnion.mpr ⟨s, show (s : ℝ) ∈ Ioo ((s : ℝ) - δ s) ((s : ℝ) + δ s) from
      ⟨by linarith only [hδ s], by linarith only [hδ s]⟩⟩
  · intro t x y hsub hxy
    exact hpassage t x y (@hsub x ⟨le_rfl, hxy.le⟩) (@hsub y ⟨hxy.le, le_rfl⟩) hxy

/-- A boundary-free interval lies in one scalar piece, so its supplied
finite piece catalog furnishes an entire terminal link. -/
theorem boundary_free_catalog_passage {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} (pieces : ∀ i, TerminalPieceCatalog (S.piece i)) (connectors : ConnectorCatalog d)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (hcurve : IsSolution V curve)
    {start finish : ℝ} (horder : start < finish)
    (hsquare : ∀ t ∈ Icc start finish, curve t ∈ square)
    (hv : ∀ t ∈ Icc start finish, V.toFun (curve t) ≠ 0)
    (hboundary : ∀ t ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve t)) ∉ S.boundary) :
    CatalogPassage pieces connectors V curve start finish := by
  intro _
  have hcont := Hilbert16.Flows.IsSolution.continuous hcurve
  have hrecovery := A.recovery V hV
  have hstart : start ∈ Icc start finish := ⟨le_rfl, horder.le⟩
  obtain ⟨i, hi⟩ := (S.covers (A.parameter V) (curve start) (hsquare start hstart)
    (by simpa only [hrecovery] using hv start hstart)).resolve_left (hboundary start hstart)
  let R : Set Plane := {z | Fin.append (A.parameter V) (planeCoordinates z) ∈ (S.piece i).region}
  have hconnected : IsPreconnected (curve '' Icc start finish) := isPreconnected_Icc.image curve hcont.continuousOn
  have hsub : curve '' Icc start finish ⊆ R := subset_of_connected_avoids_frontier hconnected
    ((S.piece i).region_fiber_open _) ⟨curve start, ⟨start, hstart, rfl⟩, hi⟩ (by
      rintro z ⟨t, ht, rfl⟩ hfront
      exact hboundary t ht ((S.boundary_actual _ _).mpr ⟨i, hfront⟩))
  have hmaps : MapsTo curve (Icc start finish) R := fun t ht => hsub ⟨t, ht, rfl⟩
  obtain ⟨forward, hsign⟩ := exists_positive_clockSign (isConnected_Icc horder.le)
    ((scalar_clock_continuousOn (S.piece i) (A.parameter V)).comp hcont.continuousOn hmaps)
    (fun t ht => (S.piece i).clock_nonzero _ (hmaps ht))
  obtain ⟨j, hj⟩ := (pieces i).complete V curve start finish
    { degree := hV, solution := hcurve, ordered := horder, admissible := hmaps }
  exact ⟨.inl ⟨i, j, forward⟩, ⟨hmaps, hsign⟩, hj⟩

#print axioms exists_catalog_passage_subdivision
#print axioms boundary_free_catalog_passage

end Hilbert16.TerminalModels
