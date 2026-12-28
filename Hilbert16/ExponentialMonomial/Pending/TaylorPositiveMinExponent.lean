import Hilbert16.ExponentialMonomial.Pending.TaylorMinExponentLowerBound
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

/- Source: 04-calculus.tex:245–277,315–346.
Induct on the finite list. The empty minimum is1, and min of two strictly
positive numbers is strictly positive. Positive x supplies the head and tail
conditions, independently of coefficient values.
-/
/-- minExponent pos.
Source: 04-calculus.tex:245–277,315–346. -/
theorem TaylorSeries.minExponent_pos
    (x : TaylorSeries m d) (hx : TaylorSeries.Positive x) :
    0 < TaylorSeries.minExponent x := by
  induction x with
  | nil =>
      simp [TaylorSeries.minExponent]
  | cons a x ih =>
      have ha : 0 < a.1 := hx a (by simp)
      have hx' : TaylorSeries.Positive x := by
        intro p hp
        exact hx p (by simp [hp])
      have htail : 0 < TaylorSeries.minExponent x := ih hx'
      simpa [TaylorSeries.minExponent] using (lt_min ha htail)

end Hilbert16.ExponentialMonomial
