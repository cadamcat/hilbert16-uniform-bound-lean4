import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Late arrays are closed under products
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `Retest.CoefficientArray.support_mul_subset`: an exponent of the product is
`μ + ν` with `μ, ν` in the two supports; `exponentCoordinates` is additive (prove
`exponentCoordinates m (μ + ν) = exponentCoordinates m μ + exponentCoordinates m ν` by induction on
`m` as in `EliminationNormalization/LeadingNormalization.lean` `exponentCoordinates_add`), so both
coordinates vanish at `j ≤ i`. -/
private theorem exponentCoordinates_add_local (m : ℕ) (x y : FlagExponent m) :
    exponentCoordinates m (x + y) = exponentCoordinates m x + exponentCoordinates m y := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have hhead : (ofLex (x + y)).1 = (ofLex x).1 + (ofLex y).1 := rfl
    have htail : (ofLex (x + y)).2 = (ofLex x).2 + (ofLex y).2 := rfl
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [exponentCoordinates, Fin.cons_zero, Pi.add_apply, hhead]
    · intro j
      simp only [exponentCoordinates, Fin.cons_succ, Pi.add_apply, htail, ih]

/-- The product of two arrays late after `i` is late after `i`. -/
theorem ArrayLate.mul {i : Fin m} {x y : FlagArray m n b} (hx : ArrayLate i x) (hy : ArrayLate i y) :
    ArrayLate i (x * y) := by
  intro ν hν j hj
  obtain ⟨μ, hμ, η, hη, hsum⟩ := CoefficientArray.support_mul_subset x y hν
  calc
    exponentCoordinates m ν j =
        (exponentCoordinates m μ + exponentCoordinates m η) j := by
          rw [← hsum, exponentCoordinates_add_local]
    _ = 0 := by
      simp [hx μ hμ j hj, hy η hη j hj]

end Hilbert16.AdditiveA
