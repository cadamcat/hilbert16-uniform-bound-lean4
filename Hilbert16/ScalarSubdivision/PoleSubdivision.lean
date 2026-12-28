import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
/-! # Finite nearest-pole subdivisions across all regular clock bands -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

abbrev poleBandCenterCount {a : ℕ} {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f) (j : OpenPoleBand F) : ℕ :=
  F.degree j.val + 1

/-- Adjoining the zero center also handles constant denominators. Every
actual pole remains among the competing centers. -/
def regularPoleBandCenters {a : ℕ} {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f) (j : OpenPoleBand F) :
    ClockBandCenters a (poleBandCenterCount F j) where
  base := F.base j.val
  base_definable := F.baseDefinable j.val
  fiber_open := j.property
  center i := Fin.lastCases (fun _ => 0) (fun k v => (F.pole j.val k v).re) i
  center_definable i := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa [Fin.lastCases] using globallySubanalytic_polynomialGraphOn (F.baseDefinable j.val) 0
    · simpa [Fin.lastCases] using F.pole_real_definable j.val k
  center_analytic i := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa [Fin.lastCases] using (analyticOn_const : AnalyticOn ℝ (fun _ : Space (a + 1) => (0 : ℝ)) (F.base j.val))
    · have ha : AnalyticOn ℝ (fun v => (F.pole j.val k v).re) (F.base j.val) := by
        intro v hv
        exact (Complex.reCLM.analyticAt _).comp_analyticWithinAt (F.pole_analytic j.val k v hv)
      simpa [Fin.lastCases] using ha

theorem regularPoleBandCenters_base {a : ℕ} {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f) (j : OpenPoleBand F) :
    (regularPoleBandCenters F j).base = F.base j.val := rfl

theorem poleBandCenterCount_positive {a : ℕ} {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f) (j : OpenPoleBand F) :
    0 < poleBandCenterCount F j := Nat.succ_pos _

abbrev PoleSubdivisionIndex {a : ℕ} {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f) :=
  (j : OpenPoleBand F) × (Fin (poleBandCenterCount F j) × Bool)

instance {a : ℕ} {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f) : Fintype (PoleSubdivisionIndex F) := by
  classical
  letI : Fintype (OpenPoleBand F) := Fintype.ofFinite _
  exact inferInstanceAs (Fintype ((j : OpenPoleBand F) × (Fin (poleBandCenterCount F j) × Bool)))

def poleSubdivisionCount {a : ℕ} {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f) : ℕ := Fintype.card (PoleSubdivisionIndex F)

def poleSubdivisionEnumeration {a : ℕ} {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f) :
    PoleSubdivisionIndex F ≃ Fin (poleSubdivisionCount F) := Fintype.equivFin _

def poleSubdivisionPiece {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f) (k : Fin (poleSubdivisionCount F)) :
    ScalarIdentityPiece A :=
  let t := (poleSubdivisionEnumeration F).symm k
  nearestCenterPiece P (regularPoleBandCenters F t.1) t.2

def NonzeroClockFibers {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (f : MvPolynomial (Fin (a + 1 + 1)) ℝ) : Prop :=
  ∀ (p : Space a) (z : Plane), Fin.append p (planeCoordinates z) ∈ P.region →
    Fin.snoc p (P.coordinate (Fin.append p (planeCoordinates z))).1 ∈ polynomialNonzeroBase f

@[irreducible] def polePieceSubdivision {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f)
    (hnonzero : NonzeroClockFibers P f) :
    ScalarPieceSubdivision P := by
  classical
  let I := PoleSubdivisionIndex F
  let e := poleSubdivisionEnumeration F
  let pieceAt (t : I) := nearestCenterPiece P (regularPoleBandCenters F t.1) t.2
  let Q := poleSubdivisionPiece P F
  refine {
    count := poleSubdivisionCount F
    piece := Q
    subset := fun k x hx => (physicalFiberInterior_subset _ hx).1.1
    dense := ?_ }
  intro p
  apply (regularPoleBands_dense P F hnonzero p).trans
  apply closure_minimal
  · rintro z ⟨hz, j, hj⟩
    have hbase : Fin.append p (planeCoordinates z) ∈
        centerBaseRegion P (regularPoleBandCenters F j) := by
      refine ⟨hz, ?_⟩
      rwa [regularPoleBandCenters_base]
    obtain ⟨i, hi⟩ := nearestCenterPiece_covers P (regularPoleBandCenters F j)
      (poleBandCenterCount_positive F j) p z hbase
    apply mem_iUnion.mpr
    refine ⟨e ⟨j, i⟩, ?_⟩
    have hQ : Q (e ⟨j, i⟩) = pieceAt ⟨j, i⟩ :=
      congrArg pieceAt (e.symm_apply_apply ⟨j, i⟩)
    rw [hQ]
    rcases hi with hi | hi
    · exact subset_closure hi
    · exact frontier_subset_closure hi
  · exact isClosed_iUnion_of_finite (fun _ => isClosed_closure)

theorem polePieceSubdivision_count {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f)
    (hnonzero : NonzeroClockFibers P f) :
    (polePieceSubdivision P F hnonzero).count = poleSubdivisionCount F := by
  unfold polePieceSubdivision
  rfl

theorem polePieceSubdivision_piece_cast {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f)
    (hnonzero : NonzeroClockFibers P f)
    (k : Fin (poleSubdivisionCount F)) :
    (polePieceSubdivision P F hnonzero).piece
      (Fin.cast (polePieceSubdivision_count P F hnonzero).symm k) = poleSubdivisionPiece P F k := by
  unfold polePieceSubdivision
  rfl

#print axioms polePieceSubdivision_piece_cast
#print axioms regularPoleBandCenters
#print axioms polePieceSubdivision

end Hilbert16.ScalarSubdivision
