import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Retest.FlagInsertion
/-!
# Retest insertions are linear on exponent coordinates
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

/- Proof sketch. `funext j'`. If `j' = R.oldNode i`, both sides are `α * v i` by
`R.exponent_coordinates` (applied to `α • v` and to `v`). Otherwise both sides vanish by
`R.exponent_zero_elsewhere`. -/
/-- The exponent coordinates of an inserted scaled exponent are the scaled inserted
coordinates. -/
theorem retest_insertion_smul (R : RetestCoordinates D D') (α : ℝ) (v : Space m) :
    exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m (α • v))) =
      α • exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m v)) := by
  funext j'
  change exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m (α • v))) j' =
    α * exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m v)) j'
  by_cases hj' : j' ∈ Set.range R.oldNode
  · obtain ⟨i, rfl⟩ := hj'
    rw [R.exponent_coordinates (α • v) i, R.exponent_coordinates v i]
    rfl
  · rw [R.exponent_zero_elsewhere (α • v) j' hj',
      R.exponent_zero_elsewhere v j' hj']
    simp

end Hilbert16.AdditiveA
