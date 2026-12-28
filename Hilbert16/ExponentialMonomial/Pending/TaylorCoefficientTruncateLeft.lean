import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Removing left product terms that cannot reach a given exponent -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

variable {m d : ℕ}

/- Source: 04-calculus.tex:245–268,292–303,315–346.
Induct on the original left list. A retained entry has the identical filtered
product list. For a discarded exponent a>=M, every right exponent b>=L has
 a+b>=M+L>c, so its entire coeffAt filter is empty. Distribute coeffAt over
the defining flatMap append. No coefficient, sign or multiplicity is erased.
-/
/-- A left truncation preserves the exact product coefficient whenever the
right support lower bound keeps every discarded term above that coefficient.
Source: 04-calculus.tex:245–268,292–303,315–346. -/
theorem TaylorSeries.coeffAt_mul_truncate_left (M L c : ℝ)
    (x y : TaylorSeries m d) (hy : TaylorSeries.LowerBound L y)
    (hc : c < M + L) :
    TaylorSeries.coeffAt c (TaylorSeries.mul (TaylorSeries.truncate M x) y) =
      TaylorSeries.coeffAt c (TaylorSeries.mul x y) := by
  induction x with
  | nil => rfl
  | cons p xs ih =>
      by_cases hp : p.1 < M
      · have htruncate : TaylorSeries.truncate M (p :: xs) =
            p :: TaylorSeries.truncate M xs := by
          simp [TaylorSeries.truncate, hp]
        have hmulLeft :
            TaylorSeries.mul (p :: TaylorSeries.truncate M xs) y =
              y.map (fun q => (p.1 + q.1, p.2.mul q.2)) ++
                TaylorSeries.mul (TaylorSeries.truncate M xs) y := rfl
        have hmulRight :
            TaylorSeries.mul (p :: xs) y =
              y.map (fun q => (p.1 + q.1, p.2.mul q.2)) ++
                TaylorSeries.mul xs y := rfl
        rw [htruncate, hmulLeft, hmulRight]
        simp only [TaylorSeries.coeffAt_append, ih]
      · have htruncate : TaylorSeries.truncate M (p :: xs) =
            TaylorSeries.truncate M xs := by
          simp [TaylorSeries.truncate, hp]
        have hmulRight :
            TaylorSeries.mul (p :: xs) y =
              y.map (fun q => (p.1 + q.1, p.2.mul q.2)) ++
                TaylorSeries.mul xs y := rfl
        have hpM : M ≤ p.1 := le_of_not_gt hp
        have hhead :
            TaylorSeries.coeffAt c
              (y.map (fun q => (p.1 + q.1, p.2.mul q.2))) = [] := by
          unfold TaylorSeries.coeffAt
          have hfilter :
              List.filter (fun r : ℝ × TaylorTerm m d => decide (r.1 = c))
                (y.map (fun q => (p.1 + q.1, p.2.mul q.2))) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro r hr
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
            have hsum : c < p.1 + q.1 :=
              lt_of_lt_of_le hc (add_le_add hpM (hy q hq))
            simpa using (ne_of_gt hsum)
          simp [hfilter]
        rw [htruncate, hmulRight]
        simp only [TaylorSeries.coeffAt_append, hhead, List.nil_append, ih]

end Hilbert16.ExponentialMonomial
