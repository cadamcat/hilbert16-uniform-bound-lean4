import Hilbert16.Blueprint.FlagGeometry
/-! # The common clock on the real chart ray -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint
open scoped Topology

/-- Every logarithm eventually exceeds the smallest logarithm on the same
path, which is the common clock `exp u`. Source: `02-flags.tex:288–295,366–385`. -/
theorem referenceLog_eventually_ge_clock {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (i : Fin m) :
    ∀ᶠ u in atTop, Real.exp u ≤ P.referenceLog i u := by
  have hi : i ≤ P.smallestNode := Fin.le_def.mpr (by have := P.smallest_last; omega)
  rcases hi.eq_or_lt with rfl | hi'
  · exact (eventually_gt_atTop P.start).mono fun u hu => (P.smallest_log u hu).ge
  · filter_upwards [eventually_gt_atTop P.start,
      (G.gap_diverges i P.smallestNode hi').eventually_ge_atTop 0] with u hu hgap
    rw [← P.smallest_log u hu]
    exact sub_nonneg.mp hgap

#print axioms referenceLog_eventually_ge_clock

end Hilbert16.FramePolynomial.ChartRoomAssembly
