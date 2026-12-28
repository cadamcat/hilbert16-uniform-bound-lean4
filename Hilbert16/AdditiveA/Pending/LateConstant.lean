import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# Constant arrays are late
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `flagConstant m g = constantHom _ _ (ordinaryGermAt b g)` is supported on the zero
exponent (`Retest.CoefficientArray.coeff_constantHom`), whose coordinates vanish
(`exponentOfCoordinates_zero`, `exponentCoordinates_ofCoordinates`). -/
/-- A constant array is late after every node. -/
theorem ArrayLate.flagConstant (i : Fin m) (g : Space n → ℂ) :
    ArrayLate i (OneRateLayers.flagConstant m (b := b) g) := by
  intro ν hν j _
  have hzero : ν = 0 := by
    by_contra hν0
    apply hν
    simp [OneRateLayers.flagConstant, CoefficientArray.coeff_constantHom, hν0]
  rw [hzero, ← exponentOfCoordinates_zero, exponentCoordinates_ofCoordinates]
  rfl

end Hilbert16.AdditiveA
