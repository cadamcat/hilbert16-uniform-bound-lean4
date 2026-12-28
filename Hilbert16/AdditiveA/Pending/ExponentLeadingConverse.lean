import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Retest.PrefixSupport
/-!
# A positive exponent tuple has a positive first nonzero coordinate
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology Pointwise

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/- Proof sketch. Induction on `m` with `Prod.Lex.lt_iff` on
`toLex (v 0, exponentOfCoordinates m (Fin.tail v))`: either `0 < v 0` (take `j = 0`), or `v 0 = 0` and the
tail is positive (induction hypothesis gives `j'`; take `j = j'.succ`, earlier coordinates are `v 0 = 0` and
tail coordinates). -/
/-- A positive exponent tuple has a first nonzero coordinate, and it is positive. -/
theorem exponent_leading_of_positive (v : Space m) (hv : 0 < exponentOfCoordinates m v) :
    ∃ j, 0 < v j ∧ ∀ l, l < j → v l = 0 := by
  induction m with
  | zero =>
    have heq : exponentOfCoordinates 0 v = 0 := rfl
    rw [heq] at hv
    exact False.elim (lt_irrefl 0 hv)
  | succ m ih =>
    have hsplit := Prod.Lex.lt_iff.mp hv
    have hzero : ofLex (0 : Retest.FlagExponent (m + 1)) =
        ((0 : ℝ), (0 : Retest.FlagExponent m)) := rfl
    simp only [hzero, exponentOfCoordinates, ofLex_toLex] at hsplit
    rcases hsplit with hhead | ⟨hhead, htail⟩
    · refine ⟨0, hhead, ?_⟩
      intro l hl
      exact (Nat.not_lt_zero l.val (Fin.lt_def.mp hl)).elim
    · have hhead0 : v 0 = 0 := hhead.symm
      obtain ⟨j', hj'pos, hj'zero⟩ := ih (Fin.tail v) htail
      refine ⟨j'.succ, hj'pos, ?_⟩
      intro l hl
      cases l using Fin.cases with
      | zero => exact hhead0
      | succ l' =>
        have hl' : l' < j' := Fin.succ_lt_succ_iff.mp hl
        exact hj'zero l' hl'

end Hilbert16.AdditiveA
