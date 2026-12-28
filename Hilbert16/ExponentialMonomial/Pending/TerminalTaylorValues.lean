import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.ExponentialMonomial.TerminalTaylorValuation
import Hilbert16.Retest.FormalArray
/-! # Terminal Taylor sums in the common coefficient valuation -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

/-- A single full-length term equals its value under the terminal valuation:
the factor list and the background powers are evaluated at the same ordinary
point, and no rate survives the filter at depth `m`. -/
private theorem leafTermValue_eq_value_terminalTermValuation {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (sign : Bool) (τ : TaylorTerm m m) (z : ComplexSpace n) :
    leafTermValue C sign τ z = τ.value (terminalTermValuation C sign z) := by
  have hfilter : (Finset.univ.filter (fun l : Fin m => m ≤ l.val)) = ∅ :=
    Finset.filter_false_of_mem fun l _ h => absurd h (Nat.not_le.mpr l.isLt)
  simp only [leafTermValue, TaylorTerm.value, terminalTermValuation, hfilter,
    Finset.sum_empty, neg_zero, Complex.exp_zero, mul_one]

/-- The terminal Taylor value uses one valuation independent of its term list.
Unfold leafValue, leafTermValue, TaylorTerm.value and terminalTermValuation.
The rate filter is empty because every l : Fin m has l.val < m; its exponential
is one. The factor products and background exponentials then coincide.
Source: 04-calculus.tex:141–158,337–346. -/
theorem leafValue_eq_terminalTermValues {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (sign : Bool) (terms : List (TaylorTerm m m)) (z : ComplexSpace n) :
    leafValue C sign terms z =
      (terms.map fun τ => τ.value (terminalTermValuation C sign z)).sum := by
  simp only [leafValue]
  exact congrArg List.sum
    (List.map_congr_left fun τ _ => leafTermValue_eq_value_terminalTermValuation C sign τ z)

end Hilbert16.ExponentialMonomial
