import Mathlib.Analysis.Real.Pi.Bounds
/-!
# A numerical upper bound for `π`
-/

namespace Hilbert16.AdditiveA

/-- `π < 3.15`, as used for the phase margins of the band rooms. -/
theorem band_pi_lt : Real.pi < 3.15 := Real.pi_lt_d2

end Hilbert16.AdditiveA
