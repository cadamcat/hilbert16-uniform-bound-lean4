import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.ScalarSubdivision.RegularClockBands
/-! # Dense physical coverage by the open clock bands of regular pole bases -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (IsAnalyticCell)

abbrev OpenPoleBand_w {a : ℕ} {f : PolyFamily_w (a + 1)}
    (F : RegularPolynomialFactorizations_w f) :=
  {j : Fin F.count // ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ F.base j}}

instance {a : ℕ} {f : PolyFamily_w (a + 1)}
    (F : RegularPolynomialFactorizations_w f) : Finite (OpenPoleBand_w F) :=
  inferInstanceAs (Finite {j : Fin F.count // _})

end Hilbert16.ScalarSubdivision
