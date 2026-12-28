import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
/-! # Finite nearest-pole subdivisions across all regular clock bands -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

abbrev poleBandCenterCount_w {a : ℕ} {f : PolyFamily_w (a + 1)}
    (F : RegularPolynomialFactorizations_w f) (j : OpenPoleBand_w F) : ℕ :=
  F.degree j.val + 1

/-- Adjoining the zero center also handles constant denominators. Every
actual pole remains among the competing centers. -/
def regularPoleBandCenters_w {a : ℕ} {f : PolyFamily_w (a + 1)}
    (F : RegularPolynomialFactorizations_w f) (j : OpenPoleBand_w F) :
    ClockBandCenters a (poleBandCenterCount_w F j) where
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

theorem regularPoleBandCenters_base_w {a : ℕ} {f : PolyFamily_w (a + 1)}
    (F : RegularPolynomialFactorizations_w f) (j : OpenPoleBand_w F) :
    (regularPoleBandCenters_w F j).base = F.base j.val := rfl

theorem poleBandCenterCount_positive_w {a : ℕ} {f : PolyFamily_w (a + 1)}
    (F : RegularPolynomialFactorizations_w f) (j : OpenPoleBand_w F) :
    0 < poleBandCenterCount_w F j := Nat.succ_pos _

abbrev PoleSubdivisionIndex_w {a : ℕ} {f : PolyFamily_w (a + 1)}
    (F : RegularPolynomialFactorizations_w f) :=
  (j : OpenPoleBand_w F) × (Fin (poleBandCenterCount_w F j) × Bool)

instance {a : ℕ} {f : PolyFamily_w (a + 1)}
    (F : RegularPolynomialFactorizations_w f) : Fintype (PoleSubdivisionIndex_w F) := by
  classical
  letI : Fintype (OpenPoleBand_w F) := Fintype.ofFinite _
  exact inferInstanceAs (Fintype ((j : OpenPoleBand_w F) × (Fin (poleBandCenterCount_w F j) × Bool)))

def poleSubdivisionCount_w {a : ℕ} {f : PolyFamily_w (a + 1)}
    (F : RegularPolynomialFactorizations_w f) : ℕ := Fintype.card (PoleSubdivisionIndex_w F)

def poleSubdivisionEnumeration_w {a : ℕ} {f : PolyFamily_w (a + 1)}
    (F : RegularPolynomialFactorizations_w f) :
    PoleSubdivisionIndex_w F ≃ Fin (poleSubdivisionCount_w F) := Fintype.equivFin _

def poleSubdivisionPiece_w {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {f : PolyFamily_w (a + 1)}
    (F : RegularPolynomialFactorizations_w f) (k : Fin (poleSubdivisionCount_w F)) :
    ScalarIdentityPiece A :=
  let t := (poleSubdivisionEnumeration_w F).symm k
  nearestCenterPiece P (regularPoleBandCenters_w F t.1) t.2

#print axioms regularPoleBandCenters_w
end Hilbert16.ScalarSubdivision
