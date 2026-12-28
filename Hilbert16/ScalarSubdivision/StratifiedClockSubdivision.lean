import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDensity
import Hilbert16.ScalarSubdivision.CoefficientStrata
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Physical clock refinements across all coefficient strata -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a r N : ℕ} {A : PolynomialFieldFamily d a}
    {B : Set (Space (a + 1))} {coefficient : Fin r → Space (a + 1) → ℝ}
    {S : RegularCoefficientStrata B coefficient} {f : Fin N → Space (a + 1) → ℝ}

abbrev OpenStratifiedClockCell (E : StratifiedPreparation S f) :=
  {k : Fin E.count // ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ E.cell k}}

instance (E : StratifiedPreparation S f) : Fintype (OpenStratifiedClockCell E) := by
  classical
  exact Fintype.ofFinite _

def stratifiedClockEnumeration (E : StratifiedPreparation S f) :
    OpenStratifiedClockCell E ≃ Fin (Fintype.card (OpenStratifiedClockCell E)) :=
  Fintype.equivFin _

theorem openStratifiedClockCells_dense (P : ScalarIdentityPiece A)
    (E : StratifiedPreparation S f)
    (hbase : ∀ x ∈ P.region, clockBasePoint P x ∈ B) (p : Space a) :
    {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} ⊆
      closure {z : Plane | ∃ k : OpenStratifiedClockCell E,
        Fin.append p (planeCoordinates z) ∈ preparedClockRegion P (E.cell k.val)} := by
  apply (scalarPiece_avoid_clock_levels_dense P
    (fun k => cellClockObstruction (E.analyticCell k)) p).trans
  apply closure_mono
  rintro z ⟨hz, havoid⟩
  have ht : (clockBasePoint P (Fin.append p (planeCoordinates z))) (Fin.last a) ≠ 0 := by
    simpa only [clockBasePoint_append, Fin.snoc_last] using ne_of_gt (P.positive_clock _ hz)
  obtain ⟨k, hk⟩ := (E.covers _).mp ⟨hbase _ hz, ht⟩
  have hmem : Fin.snoc p (P.coordinate (Fin.append p (planeCoordinates z))).1 ∈ E.cell k := by
    simpa only [clockBasePoint_append] using hk
  exact ⟨⟨k, cellClockObstruction_open (E.analyticCell k) p _ hmem (havoid k)⟩, hz, hk⟩

def stratifiedClockSubdivisionPiece (P : ScalarIdentityPiece A)
    (E : StratifiedPreparation S f)
    (k : Fin (Fintype.card (OpenStratifiedClockCell E))) : ScalarIdentityPiece A :=
  let j := (stratifiedClockEnumeration E).symm k
  preparedClockPiece P (E.definableCell j.val) j.property (E.prepared j.val)

/-- Preparation on separate coefficient strata still yields a single
finite dense physical subdivision, retaining the actual old frontiers.
Source: 09-subdivision.tex:158–204. -/
@[irreducible] def stratifiedClockSubdivision (P : ScalarIdentityPiece A)
    (E : StratifiedPreparation S f)
    (hbase : ∀ x ∈ P.region, clockBasePoint P x ∈ B) : ScalarPieceSubdivision P := by
  classical
  refine {
    count := Fintype.card (OpenStratifiedClockCell E)
    piece := stratifiedClockSubdivisionPiece P E
    subset := fun _ _ hx => hx.1
    dense := ?_ }
  intro p
  apply (openStratifiedClockCells_dense P E hbase p).trans
  apply closure_minimal
  · rintro z ⟨j, hj⟩
    apply mem_iUnion.mpr
    refine ⟨stratifiedClockEnumeration E j, ?_⟩
    have heq : stratifiedClockSubdivisionPiece P E (stratifiedClockEnumeration E j) =
        preparedClockPiece P (E.definableCell j.val) j.property (E.prepared j.val) :=
      congrArg (fun j : OpenStratifiedClockCell E =>
        preparedClockPiece P (E.definableCell j.val) j.property (E.prepared j.val))
          ((stratifiedClockEnumeration E).symm_apply_apply j)
    rw [heq]
    exact subset_closure hj
  · exact isClosed_iUnion_of_finite (fun _ => isClosed_closure)

theorem stratifiedClockSubdivision_count (P : ScalarIdentityPiece A)
    (E : StratifiedPreparation S f)
    (hbase : ∀ x ∈ P.region, clockBasePoint P x ∈ B) :
    (stratifiedClockSubdivision P E hbase).count =
      Fintype.card (OpenStratifiedClockCell E) := by
  unfold stratifiedClockSubdivision
  rfl

theorem stratifiedClockSubdivision_piece_cast (P : ScalarIdentityPiece A)
    (E : StratifiedPreparation S f)
    (hbase : ∀ x ∈ P.region, clockBasePoint P x ∈ B)
    (k : Fin (Fintype.card (OpenStratifiedClockCell E))) :
    (stratifiedClockSubdivision P E hbase).piece
      (Fin.cast (stratifiedClockSubdivision_count P E hbase).symm k) =
        stratifiedClockSubdivisionPiece P E k := by
  unfold stratifiedClockSubdivision
  rfl

theorem stratifiedClockSubdivision_piece (P : ScalarIdentityPiece A)
    (E : StratifiedPreparation S f)
    (hbase : ∀ x ∈ P.region, clockBasePoint P x ∈ B)
    (k : Fin (stratifiedClockSubdivision P E hbase).count) :
    ∃ j : OpenStratifiedClockCell E,
      (stratifiedClockSubdivision P E hbase).piece k =
        preparedClockPiece P (E.definableCell j.val) j.property (E.prepared j.val) := by
  let k' := Fin.cast (stratifiedClockSubdivision_count P E hbase) k
  have heq : (stratifiedClockSubdivision P E hbase).piece k =
      stratifiedClockSubdivisionPiece P E k' := by
    simpa only [k', Fin.cast_cast, Fin.cast_refl, id_eq] using
      stratifiedClockSubdivision_piece_cast P E hbase k'
  exact ⟨(stratifiedClockEnumeration E).symm k', heq⟩

theorem stratifiedClockSubdivision_positive_state (P : ScalarIdentityPiece A)
    (E : StratifiedPreparation S f)
    (hbase : ∀ x ∈ P.region, clockBasePoint P x ∈ B)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (k : Fin (stratifiedClockSubdivision P E hbase).count) (x : Space (a + 2))
    (hx : x ∈ ((stratifiedClockSubdivision P E hbase).piece k).region) :
    0 < (((stratifiedClockSubdivision P E hbase).piece k).coordinate x).2 := by
  obtain ⟨j, hj⟩ := stratifiedClockSubdivision_piece P E hbase k
  rw [hj] at hx ⊢
  exact hpos x hx.1

#print axioms stratifiedClockSubdivision_piece
#print axioms stratifiedClockSubdivision
#print axioms stratifiedClockSubdivision_positive_state

end Hilbert16.ScalarSubdivision
