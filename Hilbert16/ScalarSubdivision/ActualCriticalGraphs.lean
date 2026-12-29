import Hilbert16.Blueprint.Interfaces.AnalyticCellRefinement
import Hilbert16.ScalarSubdivision.DefinableBoxScales
/-! # Finite regular critical graphs on actual scalar coordinate images -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn AnalyticCellRefinement)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem scalarBoxScale_positive_onBase (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {q : Space (a + 1)} (hq : q ∈ scalarClockDomain P) :
    0 < scalarBoxScale P B (Fin.init q) (q (Fin.last a)) := by
  obtain ⟨t, x, hx, hxy⟩ := hq
  have hparam := congrArg (fun y : Space (a + 2) => Fin.init (Fin.init y)) hxy
  have hclock := congrArg (fun y : Space (a + 2) => (Fin.init y) (Fin.last a)) hxy
  simp only [scalarCoordinateTuple_eq_snoc, Fin.init_snoc, Fin.snoc_last] at hparam hclock
  simpa only [hparam, hclock] using scalarBoxScale_positive P B hx

end Hilbert16.ScalarSubdivision
