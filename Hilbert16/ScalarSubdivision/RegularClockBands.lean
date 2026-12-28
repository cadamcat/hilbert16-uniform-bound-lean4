import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDensity
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.RegularPoles
/-! # Dense physical coverage by the open clock bands of regular pole bases -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (IsAnalyticCell)

def cellClockObstruction {a : ℕ} {B : Set (Space (a + 1))} (hB : IsAnalyticCell B) :
    Space a → ℝ := by
  classical
  by_cases hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ B}
  · exact fun _ => 0
  · exact ((analyticCell_open_clock_or_graph hB).resolve_left hopen).choose

theorem cellClockObstruction_open {a : ℕ} {B : Set (Space (a + 1))}
    (hB : IsAnalyticCell B) (p : Space a) (t : ℝ) (ht : Fin.snoc p t ∈ B)
    (hne : t ≠ cellClockObstruction hB p) :
    ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ B} := by
  classical
  by_contra hopen
  apply hne
  have hgraph := ((analyticCell_open_clock_or_graph hB).resolve_left hopen).choose_spec p t ht
  simpa only [cellClockObstruction, dif_neg hopen] using hgraph

abbrev OpenPoleBand {a : ℕ} {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f) :=
  {j : Fin F.count // ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ F.base j}}

instance {a : ℕ} {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f) : Finite (OpenPoleBand F) :=
  inferInstanceAs (Finite {j : Fin F.count // _})

theorem regularPoleBands_dense {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f)
    (hnonzero : ∀ p z, Fin.append p (planeCoordinates z) ∈ P.region →
      Fin.snoc p (P.coordinate (Fin.append p (planeCoordinates z))).1 ∈ polynomialNonzeroBase f)
    (p : Space a) :
    {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} ⊆
      closure {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region ∧
        ∃ j : OpenPoleBand F,
          clockBasePoint P (Fin.append p (planeCoordinates z)) ∈ F.base j.val} := by
  have hd := scalarPiece_avoid_clock_levels_dense P (fun j => cellClockObstruction (F.baseCell j)) p
  apply hd.trans
  apply closure_mono
  rintro z ⟨hz, havoid⟩
  obtain ⟨j, hj⟩ := (F.covers _).mp (hnonzero p z hz)
  refine ⟨hz, ⟨j, cellClockObstruction_open (F.baseCell j) p _ hj (havoid j)⟩, ?_⟩
  simpa only [clockBasePoint_append] using hj

#print axioms cellClockObstruction_open
#print axioms regularPoleBands_dense

end Hilbert16.ScalarSubdivision
