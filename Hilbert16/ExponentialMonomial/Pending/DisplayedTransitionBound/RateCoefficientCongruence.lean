import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalPositiveCoefficients
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowExpSubOne
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowProductTruncate
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-! # Rate-difference coefficients from equal background increments -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d k : ℕ}

/-- Appending coefficient-equivalent lists preserves their multiplicities. -/
theorem TaylorSeries.CoefficientsEqBelow.append
    (v : TermValuation m d) (N : ℝ) (x x' y y' : TaylorSeries m d)
    (hxx : CoefficientsEqBelow v N x x') (hyy : CoefficientsEqBelow v N y y') :
    CoefficientsEqBelow v N (x ++ y) (x' ++ y') := by
  intro c hc
  have hv (a b : TaylorSeries m d) : coefficientValue v c (a ++ b) =
      coefficientValue v c a + coefficientValue v c b := by
    simp [coefficientValue, coeffAt_append, List.map_append, List.sum_append]
  rw [hv, hv, hxx c hc, hyy c hc]

/-- Finite sums of coefficient-equivalent series have the same evaluated
coefficients, without identifying their lists or supports. -/
theorem TaylorSeries.CoefficientsEqBelow.flatMap {α : Type}
    (v : TermValuation m d) (N : ℝ) (xs : List α) (f g : α → TaylorSeries m d)
    (hfg : ∀ a ∈ xs, CoefficientsEqBelow v N (f a) (g a)) :
    CoefficientsEqBelow v N (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact fun _ _ => rfl
  | cons a xs ih =>
    exact TaylorSeries.CoefficientsEqBelow.append v N _ _ _ _
      (hfg a List.mem_cons_self) (ih fun b hb => hfg b (List.mem_cons_of_mem a hb))

/-- Descending rate expansion preserves coefficient agreement of the
positive background increments up to either formal truncation budget. -/
theorem BandExpansion.rateDifference_coefficients_congr
    (F : FlagSignature m k) (v : TermValuation m (d + 1)) (K1 K2 : BandChildren m d)
    (N M1 M2 : ℝ) (hN1 : N ≤ M1) (hN2 : N ≤ M2)
    (hinc : ∀ l, TaylorSeries.CoefficientsEqBelow v N (backgroundIncrement K1 l) (backgroundIncrement K2 l))
    (l : Fin m) :
    TaylorSeries.CoefficientsEqBelow v N (rateDifference F K1 M1 l) (rateDifference F K2 M2 l) := by
  induction hdiff : m - l.val using Nat.strong_induction_on generalizing l with
  | _ r ih =>
    rw [rateDifference, rateDifference]
    split_ifs with hfree
    · exact fun _ _ => rfl
    · let X1 : TaylorSeries m (d + 1) :=
        (List.finRange m).attach.flatMap (fun q =>
          if _h : l < q.1 then TaylorSeries.smul (F.coefficient l q.1 : ℂ) (rateDifference F K1 M1 q.1)
          else []) ++ backgroundIncrement K1 l
      let X2 : TaylorSeries m (d + 1) :=
        (List.finRange m).attach.flatMap (fun q =>
          if _h : l < q.1 then TaylorSeries.smul (F.coefficient l q.1 : ℂ) (rateDifference F K2 M2 q.1)
          else []) ++ backgroundIncrement K2 l
      have hlater : TaylorSeries.CoefficientsEqBelow v N
          ((List.finRange m).attach.flatMap (fun q =>
            if _h : l < q.1 then TaylorSeries.smul (F.coefficient l q.1 : ℂ) (rateDifference F K1 M1 q.1)
            else []))
          ((List.finRange m).attach.flatMap (fun q =>
            if _h : l < q.1 then TaylorSeries.smul (F.coefficient l q.1 : ℂ) (rateDifference F K2 M2 q.1)
            else [])) := by
        apply TaylorSeries.CoefficientsEqBelow.flatMap
        intro q _
        by_cases hq : l < q.1
        · have hrec : TaylorSeries.CoefficientsEqBelow v N
              (rateDifference F K1 M1 q.1) (rateDifference F K2 M2 q.1) :=
            ih (m - q.1.val) (by omega) q.1 rfl
          simpa only [dite_eq_left hq] using
            TaylorSeries.CoefficientsEqBelow.smul v N (F.coefficient l q.1 : ℂ) _ _ hrec
        · intro c hc
          simp [hq, TaylorSeries.coefficientValue]
      have hX : TaylorSeries.CoefficientsEqBelow v N X1 X2 :=
        TaylorSeries.CoefficientsEqBelow.append v N _ _ _ _ hlater (hinc l)
      have hpositive (K : BandChildren m d) (M : ℝ) : TaylorSeries.Positive
          ((List.finRange m).attach.flatMap (fun q =>
            if _h : l < q.1 then TaylorSeries.smul (F.coefficient l q.1 : ℂ) (rateDifference F K M q.1)
            else []) ++ backgroundIncrement K l) := by
        apply TaylorSeries.positive_append
        · apply TaylorSeries.positive_flatMap
          intro q _
          split_ifs
          · exact TaylorSeries.positive_smul _ (rateDifference_positive F K M q.1)
          · exact TaylorSeries.positive_nil
        · exact backgroundIncrement_positive K l
      have hexp := TaylorSeries.CoefficientsEqBelow.expSubOne v N M1 M2 X1 X2 hN1 hN2
        (hpositive K1 M1) (hpositive K2 M2) hX
      have hscale : TaylorSeries.LowerBound 0
          ([(0, dependentScale F l)] : TaylorSeries m (d + 1)) := by
        intro p hp
        rcases List.mem_singleton.mp hp with rfl
        exact le_rfl
      exact TaylorSeries.CoefficientsEqBelow.mulTrunc v N M1 M2 0 0 _ _ _ _ hN1 hN2
        hscale hscale
        (TaylorSeries.lowerBound_expSubOne (hpositive K1 M1).lowerBound)
        (TaylorSeries.lowerBound_expSubOne (hpositive K2 M2).lowerBound)
        (fun _ _ => rfl) (by simpa only [sub_zero] using hexp)

end Hilbert16.ExponentialMonomial
