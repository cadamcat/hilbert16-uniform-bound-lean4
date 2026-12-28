import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Actual finite physical subdivisions by all radius alternatives -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a R : ℕ} {A : PolynomialFieldFamily d a}

def farRadiusPiece (P : ScalarIdentityPiece A) (s : PhysicalRadiusFamily P R)
    (H : ℝ) (b : Fin R → Bool) : ScalarIdentityPiece A :=
  restrictScalarPiece P (farRadiusRegion P s H b) (fun _ hx => hx.1)
    (farRadiusRegion_fiber_open P s H b) (farRadiusRegion_definable P s H b)

def comparableRadiusPiece (P : ScalarIdentityPiece A) (s : PhysicalRadiusFamily P R)
    (H : ℝ) (r : Fin R) : ScalarIdentityPiece A :=
  restrictScalarPiece P (comparableRadiusRegion P s H r) (fun _ hx => hx.1)
    (comparableRadiusRegion_fiber_open P s H r) (comparableRadiusRegion_definable P s H r)

abbrev RadiusCutIndex (R : ℕ) := (Fin R → Bool) ⊕ Fin R

def radiusCutEnumeration (R : ℕ) : RadiusCutIndex R ≃ Fin (Fintype.card (RadiusCutIndex R)) :=
  Fintype.equivFin _

def radiusCutPieceAt (P : ScalarIdentityPiece A) (s : PhysicalRadiusFamily P R)
    (H : ℝ) : RadiusCutIndex R → ScalarIdentityPiece A :=
  Sum.elim (farRadiusPiece P s H) (comparableRadiusPiece P s H)

def radiusCutPiece (P : ScalarIdentityPiece A) (s : PhysicalRadiusFamily P R)
    (H : ℝ) (k : Fin (Fintype.card (RadiusCutIndex R))) : ScalarIdentityPiece A :=
  radiusCutPieceAt P s H ((radiusCutEnumeration R).symm k)

/-- The overlapping open cuts cover every old point, including radius
equalities; all field identities are retained by restriction.
Source: 09-subdivision.tex:213–280. -/
@[irreducible] def radiusCutSubdivision (P : ScalarIdentityPiece A)
    (s : PhysicalRadiusFamily P R) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2) : ScalarPieceSubdivision P := by
  classical
  refine {
    count := Fintype.card (RadiusCutIndex R)
    piece := radiusCutPiece P s H
    subset := ?_
    dense := ?_ }
  · intro k x hx
    unfold radiusCutPiece radiusCutPieceAt at hx
    cases hc : (radiusCutEnumeration R).symm k <;>
      simp only [hc, Sum.elim_inl, Sum.elim_inr] at hx <;> exact hx.1
  · intro p z hz
    have hcover := radiusRegions_cover P s hH (Fin.append p (planeCoordinates z)) hz (hpos _ hz)
    have hmem : ∃ t : RadiusCutIndex R, Fin.append p (planeCoordinates z) ∈
        (radiusCutPieceAt P s H t).region := by
      rcases hcover with ⟨b, hb⟩ | ⟨r, hr⟩
      · exact ⟨Sum.inl b, hb⟩
      · exact ⟨Sum.inr r, hr⟩
    obtain ⟨t, ht⟩ := hmem
    apply mem_iUnion.mpr
    refine ⟨radiusCutEnumeration R t, ?_⟩
    have heq : radiusCutPiece P s H (radiusCutEnumeration R t) = radiusCutPieceAt P s H t :=
      congrArg (radiusCutPieceAt P s H) ((radiusCutEnumeration R).symm_apply_apply t)
    rw [heq]
    exact subset_closure ht

theorem radiusCutSubdivision_count (P : ScalarIdentityPiece A)
    (s : PhysicalRadiusFamily P R) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2) :
    (radiusCutSubdivision P s hH hpos).count = Fintype.card (RadiusCutIndex R) := by
  unfold radiusCutSubdivision
  rfl

theorem radiusCutSubdivision_piece_cast (P : ScalarIdentityPiece A)
    (s : PhysicalRadiusFamily P R) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (k : Fin (Fintype.card (RadiusCutIndex R))) :
    (radiusCutSubdivision P s hH hpos).piece
      (Fin.cast (radiusCutSubdivision_count P s hH hpos).symm k) = radiusCutPiece P s H k := by
  unfold radiusCutSubdivision
  rfl

theorem radiusCutSubdivision_cases (P : ScalarIdentityPiece A)
    (s : PhysicalRadiusFamily P R) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (k : Fin (radiusCutSubdivision P s hH hpos).count) :
    (∃ b, (radiusCutSubdivision P s hH hpos).piece k = farRadiusPiece P s H b) ∨
      ∃ r, (radiusCutSubdivision P s hH hpos).piece k = comparableRadiusPiece P s H r := by
  let k' := Fin.cast (radiusCutSubdivision_count P s hH hpos) k
  have heq : (radiusCutSubdivision P s hH hpos).piece k = radiusCutPiece P s H k' := by
    simpa only [k', Fin.cast_cast, Fin.cast_refl, id_eq] using
      radiusCutSubdivision_piece_cast P s hH hpos k'
  rw [heq]
  unfold radiusCutPiece radiusCutPieceAt
  cases (radiusCutEnumeration R).symm k' with
  | inl b => exact Or.inl ⟨b, rfl⟩
  | inr r => exact Or.inr ⟨r, rfl⟩

#print axioms farRadiusPiece
#print axioms comparableRadiusPiece
#print axioms radiusCutSubdivision
#print axioms radiusCutSubdivision_cases

end Hilbert16.ScalarSubdivision
