import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Retest.PrefixSupport
/-!
# Exponent tuples with a positive first nonzero coordinate are positive
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Induction on `m` with `exponentOfCoordinates (m+1) v = toLex (v 0, …(Fin.tail v))`
and the lexicographic order on `ℝ ×ₗ FlagExponent m` (`Prod.Lex.lt_iff`): if `j = 0` the head
`v 0` is positive; otherwise `v 0 = 0` and the tail `Fin.tail v` has its first nonzero coordinate
`j - 1` positive (induction hypothesis), and `exponentOfCoordinates_zero` gives the zero
comparison. -/
/-- An exponent tuple whose first nonzero coordinate is positive is positive in the
lexicographic flag order. -/
theorem exponent_positive_of_leading (v : Space m) (j : Fin m) (hj : 0 < v j)
    (hzero : ∀ l, l < j → v l = 0) : 0 < exponentOfCoordinates m v := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [← exponentOfCoordinates_zero (m + 1)]
    change toLex (0, exponentOfCoordinates m 0) <
      toLex (v 0, exponentOfCoordinates m (Fin.tail v))
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases hj0 : j = 0
    · exact Or.inl (by simpa [hj0] using hj)
    · have hjpos : 0 < j.val := by
        have hjne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
      have hzeroHead : v 0 = 0 := hzero 0 (by exact hjpos)
      let j' : Fin m := ⟨j.val - 1, by omega⟩
      have hj' : j'.succ = j := by
        apply Fin.ext
        dsimp [j']
        omega
      refine Or.inr ⟨?_, ?_⟩
      · simpa [hzeroHead]
      · rw [exponentOfCoordinates_zero m]
        apply ih (Fin.tail v) j'
        · simpa only [Fin.tail, hj'] using hj
        · intro l hl
          apply hzero l.succ
          rw [← hj']
          exact Fin.succ_lt_succ_iff.mpr hl

end Hilbert16.AdditiveA
