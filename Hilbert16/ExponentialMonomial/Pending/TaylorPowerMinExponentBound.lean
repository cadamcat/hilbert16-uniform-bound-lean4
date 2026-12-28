import Hilbert16.ExponentialMonomial.Pending.TaylorMinExponentLowerBound
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorTerms
noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem foldr_min_le_of_mem {l : List ℝ} {a : ℝ} (ha : a ∈ l) :
    l.foldr min 1 ≤ a := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
      simp only [List.mem_cons] at ha
      simp only [List.foldr_cons]
      rcases ha with rfl | ha
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih ha)

private theorem minExponent_lowerBound_local (x : TaylorSeries m d) :
    TaylorSeries.LowerBound (TaylorSeries.minExponent x) x := by
  intro p hp
  change (x.map Prod.fst).foldr min 1 ≤ p.1
  exact foldr_min_le_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)

/- Source: 04-calculus.tex:245–277,315–346.
Induct on r, starting with lowerBound_one. Apply lowerBound_mulTrunc to
the induction hypothesis and minExponent_lowerBound; normalize
r*delta+delta=(r+1)*delta. This bound itself needs no positivity.
-/
/-- powTrunc minExponent lowerBound.
Source: 04-calculus.tex:245–277,315–346. -/
theorem TaylorSeries.powTrunc_minExponent_lowerBound
    (M : ℝ) (x : TaylorSeries m d) (r : ℕ) :
    TaylorSeries.LowerBound ((r : ℝ) * TaylorSeries.minExponent x)
      (TaylorSeries.powTrunc M x r) := by
  induction r with
  | zero =>
      simpa [TaylorSeries.powTrunc] using
        (TaylorSeries.lowerBound_one : TaylorSeries.LowerBound 0 (TaylorSeries.one : TaylorSeries m d))
  | succ r ih =>
      have h := TaylorSeries.lowerBound_mulTrunc (M := M) ih
        (minExponent_lowerBound_local x)
      simpa [TaylorSeries.powTrunc, Nat.cast_add, add_mul, one_mul] using h

end Hilbert16.ExponentialMonomial
