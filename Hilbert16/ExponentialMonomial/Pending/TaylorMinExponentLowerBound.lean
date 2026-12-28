import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

/- Source: 04-calculus.tex:245–277,315–346.
Induct on the original finite list. Its folded minimum is bounded by the
head exponent and by the tail folded minimum. Empty support is vacuous;
the sentinel1 is retained, with no sign assumption on the exponents.
-/
/-- minExponent lowerBound.
Source: 04-calculus.tex:245–277,315–346. -/
theorem TaylorSeries.minExponent_lowerBound
    (x : TaylorSeries m d) : TaylorSeries.LowerBound (TaylorSeries.minExponent x) x := by
  induction x with
  | nil =>
      simp [TaylorSeries.LowerBound, TaylorSeries.minExponent]
  | cons a xs ih =>
      intro p hp
      change min a.1 ((xs.map Prod.fst).foldr min 1) ≤ p.1
      rcases List.mem_cons.mp hp with hp | hp
      · rw [hp]
        exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih p hp)

end Hilbert16.ExponentialMonomial
