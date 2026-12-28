import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.PrefixSupport
/-!
# Inserted exponents of a negated vector
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

/- Proof sketch. `exponentOfCoordinates m (-v) = -exponentOfCoordinates m v` by induction on `m` (`exponentOfCoordinates` is `toLex (v 0, _ (Fin.tail v))`, negation in `ℝ ×ₗ _` is componentwise); `e.map` is the additive map `Retest.FlagInsertion.addMonoidHom e` (`Retest/InsertionTransport.lean`), so it commutes with negation; `exponentCoordinates` commutes with negation by the same induction. -/
/-- The inserted exponent coordinates of `-v` are the negatives of those of `v`. -/
theorem exponentCoordinates_insert_neg {m m' : ℕ} (e : Retest.FlagInsertion m m') (v : Space m) :
    exponentCoordinates m' (e.map (exponentOfCoordinates m (-v))) =
      -exponentCoordinates m' (e.map (exponentOfCoordinates m v)) := by
  induction e with
  | empty =>
      exact Subsingleton.elim _ _
  | @keep m m' e ih =>
      have htail : Fin.tail (-v) = -Fin.tail v := by
        ext i
        rfl
      simp only [Retest.FlagInsertion.map, exponentOfCoordinates,
        exponentCoordinates, ofLex_toLex]
      rw [htail, ih (Fin.tail v)]
      ext i
      cases i using Fin.cases <;> simp
  | @skip m m' e ih =>
      simp only [Retest.FlagInsertion.map, exponentCoordinates]
      ext i
      cases i using Fin.cases with
      | zero => simp
      | succ i => exact congrFun (ih v) i

end Hilbert16.OneRateLayers
