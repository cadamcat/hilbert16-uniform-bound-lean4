import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.ScalarSubdivision.PoleSubdivision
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

abbrev PoleSubdivisionIndex_w {a : ℕ} {f : PolyFamily_w (a + 1)}
    (F : RegularPolynomialFactorizations_w f) :=
  (j : OpenPoleBand_w F) × (Fin (poleBandCenterCount_w F j) × Bool)

instance {a : ℕ} {f : PolyFamily_w (a + 1)}
    (F : RegularPolynomialFactorizations_w f) : Fintype (PoleSubdivisionIndex_w F) := by
  classical
  letI : Fintype (OpenPoleBand_w F) := Fintype.ofFinite _
  exact inferInstanceAs (Fintype ((j : OpenPoleBand_w F) × (Fin (poleBandCenterCount_w F j) × Bool)))

end Hilbert16.ScalarSubdivision
