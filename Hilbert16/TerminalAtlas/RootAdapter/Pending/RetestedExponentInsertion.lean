import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.PrefixSupport
/-! # The exponent map of a retained-coordinate retest

The insertion map extends the old exponent by zero at the added nodes.
Source: `04-calculus.tex:1107–1117`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint.RetestCoordinates

open Set Hilbert16.CleanRoom Hilbert16.FlagSequences

variable {m n k M N L : ℕ} {F : FlagSignature m k} {F' : FlagSignature M L}
  {b : Space n} {b' : Space N} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}

/-- The scale insertion used in the Taylor retest is the zero extension
of exponents along the retained nodes. -/
theorem insertion_map_eq_raiseExponent (R : RetestCoordinates D D') (ν : Retest.FlagExponent m) :
    R.insertion.map ν = raiseExponent R.oldNode ν := by
  apply (exponentCoordinateEquiv M).symm.injective
  change exponentCoordinates M (R.insertion.map ν) = exponentCoordinates M (raiseExponent R.oldNode ν)
  rw [raiseExponent, exponentCoordinates_ofCoordinates]
  funext j
  by_cases retained : j ∈ range R.oldNode
  · obtain ⟨i, rfl⟩ := retained
    rw [extendScaleCoefficient_old]
    simpa only [exponentOfCoordinates_coordinates] using R.exponent_coordinates (exponentCoordinates m ν) i
  · rw [extendScaleCoefficient_new _ _ _ retained]
    simpa only [exponentOfCoordinates_coordinates] using R.exponent_zero_elsewhere (exponentCoordinates m ν) j retained

#print axioms insertion_map_eq_raiseExponent

end Hilbert16.Blueprint.RetestCoordinates
