import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCoverRefinement
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDensity
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.RegularClockBands
/-! # Physical coverage after preparing and recentering the clock -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (AnalyticCellPartition PreparedFamily)

abbrev OpenClockCell {a : ℕ} {B : Set (Space (a + 1))}
    (D : AnalyticCellPartition B) :=
  {j : Fin D.count // ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ D.cell j}}

instance {a : ℕ} {B : Set (Space (a + 1))} (D : AnalyticCellPartition B) :
    Fintype (OpenClockCell D) := by
  classical
  exact Fintype.ofFinite _

def clockCellEnumeration {a : ℕ} {B : Set (Space (a + 1))}
    (D : AnalyticCellPartition B) : OpenClockCell D ≃ Fin (Fintype.card (OpenClockCell D)) :=
  Fintype.equivFin _

variable {d a N : ℕ} {A : PolynomialFieldFamily d a}

theorem openClockCells_dense (P : ScalarIdentityPiece A) {B : Set (Space (a + 1))}
    (D : AnalyticCellPartition B)
    (hbase : ∀ x ∈ P.region, clockBasePoint P x ∈ B) (p : Space a) :
    {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} ⊆
      closure {z : Plane | ∃ j : OpenClockCell D,
        Fin.append p (planeCoordinates z) ∈ preparedClockRegion P (D.cell j.val)} := by
  apply (scalarPiece_avoid_clock_levels_dense P
    (fun j => cellClockObstruction (D.analyticCell j)) p).trans
  apply closure_mono
  rintro z ⟨hz, havoid⟩
  obtain ⟨j, hj⟩ := (D.cover _).mp (hbase _ hz)
  have hmem : Fin.snoc p (P.coordinate (Fin.append p (planeCoordinates z))).1 ∈ D.cell j := by
    simpa only [clockBasePoint_append] using hj
  exact ⟨⟨j, cellClockObstruction_open (D.analyticCell j) p _ hmem (havoid j)⟩, hz, hj⟩

def preparedClockSubdivisionPiece (P : ScalarIdentityPiece A)
    {B : Set (Space (a + 1))} (D : AnalyticCellPartition B)
    {f : Fin N → Space (a + 1) → ℝ} (Q : ∀ j, PreparedFamily (D.cell j) f)
    (k : Fin (Fintype.card (OpenClockCell D))) : ScalarIdentityPiece A :=
  let j := (clockCellEnumeration D).symm k
  preparedClockPiece P (D.definableCell j.val) j.property (Q j.val)

/-- Graph clock cells are omitted through density, so both their points
and all old frontiers are retained on the actual new frontiers.
Source: 09-subdivision.tex:50–67,78–105. -/
@[irreducible] def preparedClockSubdivision (P : ScalarIdentityPiece A)
    {B : Set (Space (a + 1))} (D : AnalyticCellPartition B)
    {f : Fin N → Space (a + 1) → ℝ} (Q : ∀ j, PreparedFamily (D.cell j) f)
    (hbase : ∀ x ∈ P.region, clockBasePoint P x ∈ B) : ScalarPieceSubdivision P := by
  classical
  refine {
    count := Fintype.card (OpenClockCell D)
    piece := preparedClockSubdivisionPiece P D Q
    subset := fun _ _ hx => hx.1
    dense := ?_ }
  intro p
  apply (openClockCells_dense P D hbase p).trans
  apply closure_minimal
  · rintro z ⟨j, hj⟩
    apply mem_iUnion.mpr
    refine ⟨clockCellEnumeration D j, ?_⟩
    have heq : preparedClockSubdivisionPiece P D Q (clockCellEnumeration D j) =
        preparedClockPiece P (D.definableCell j.val) j.property (Q j.val) := by
      exact congrArg (fun j : OpenClockCell D =>
        preparedClockPiece P (D.definableCell j.val) j.property (Q j.val))
          ((clockCellEnumeration D).symm_apply_apply j)
    rw [heq]
    exact subset_closure hj
  · exact isClosed_iUnion_of_finite (fun _ => isClosed_closure)

theorem preparedClockSubdivision_count (P : ScalarIdentityPiece A)
    {B : Set (Space (a + 1))} (D : AnalyticCellPartition B)
    {f : Fin N → Space (a + 1) → ℝ} (Q : ∀ j, PreparedFamily (D.cell j) f)
    (hbase : ∀ x ∈ P.region, clockBasePoint P x ∈ B) :
    (preparedClockSubdivision P D Q hbase).count = Fintype.card (OpenClockCell D) := by
  unfold preparedClockSubdivision
  rfl

theorem preparedClockSubdivision_piece_cast (P : ScalarIdentityPiece A)
    {B : Set (Space (a + 1))} (D : AnalyticCellPartition B)
    {f : Fin N → Space (a + 1) → ℝ} (Q : ∀ j, PreparedFamily (D.cell j) f)
    (hbase : ∀ x ∈ P.region, clockBasePoint P x ∈ B)
    (k : Fin (Fintype.card (OpenClockCell D))) :
    (preparedClockSubdivision P D Q hbase).piece
      (Fin.cast (preparedClockSubdivision_count P D Q hbase).symm k) =
        preparedClockSubdivisionPiece P D Q k := by
  unfold preparedClockSubdivision
  rfl

def preparedClockCover (S : ScalarCover A) (N : Fin S.count → ℕ)
    (B : Fin S.count → Set (Space (a + 1))) (D : ∀ j, AnalyticCellPartition (B j))
    (f : ∀ j, Fin (N j) → Space (a + 1) → ℝ)
    (Q : ∀ j k, PreparedFamily ((D j).cell k) (f j))
    (hbase : ∀ j x, x ∈ (S.piece j).region → clockBasePoint (S.piece j) x ∈ B j) :
    ScalarCover A :=
  assembledCover S (fun j => preparedClockSubdivision (S.piece j) (D j) (Q j) (hbase j))

def preparedClockRefinement (S : ScalarCover A) (N : Fin S.count → ℕ)
    (B : Fin S.count → Set (Space (a + 1))) (D : ∀ j, AnalyticCellPartition (B j))
    (f : ∀ j, Fin (N j) → Space (a + 1) → ℝ)
    (Q : ∀ j k, PreparedFamily ((D j).cell k) (f j))
    (hbase : ∀ j x, x ∈ (S.piece j).region → clockBasePoint (S.piece j) x ∈ B j) :
    ScalarCoverRefinement S (preparedClockCover S N B D f Q hbase) :=
  assembledRefinement S (fun j => preparedClockSubdivision (S.piece j) (D j) (Q j) (hbase j))

#print axioms openClockCells_dense
#print axioms preparedClockSubdivision_piece_cast
#print axioms preparedClockRefinement

end Hilbert16.ScalarSubdivision
