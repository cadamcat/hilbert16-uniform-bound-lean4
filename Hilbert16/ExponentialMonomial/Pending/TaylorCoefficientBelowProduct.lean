import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientProductCongruence
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientTruncateLeft
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientTruncateRight
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem coefficientValue_truncate_eq_of_coefficientsEqBelow
    (v : TermValuation m d) (M : ℝ) (x y : TaylorSeries m d)
    (hxy : TaylorSeries.CoefficientsEqBelow v M x y) (c : ℝ) :
    TaylorSeries.coefficientValue v c (TaylorSeries.truncate M x) =
      TaylorSeries.coefficientValue v c (TaylorSeries.truncate M y) := by
  by_cases hc : c < M
  · unfold TaylorSeries.coefficientValue
    rw [TaylorSeries.coeffAt_truncate hc, TaylorSeries.coeffAt_truncate hc]
    exact hxy c hc
  · have hnil (z : TaylorSeries m d) :
        TaylorSeries.coeffAt c (TaylorSeries.truncate M z) = [] := by
      unfold TaylorSeries.coeffAt TaylorSeries.truncate
      have hfilter :
          (z.filter (fun p => decide (p.1 < M))).filter
              (fun p => decide (p.1 = c)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p hp hpeq
        simp only [List.mem_filter, decide_eq_true_eq] at hp
        simp only [decide_eq_true_eq] at hpeq
        rcases hp with ⟨hp, hlt⟩
        exact hc (hpeq ▸ hlt)
      simp [hfilter]
    unfold TaylorSeries.coefficientValue
    rw [hnil x, hnil y]

/- Source: 04-calculus.tex:245–277,315–346.
The agreement lemma follows by truncating both inputs at the complementary
lower bound. The four literal product truncations then leave precisely these
two truncated inputs for coefficientValue_mul_congr.
-/

/- Source: 04-calculus.tex:245–277,315–346.
At c<M truncate both left lists at M-Ly and both right lists at M-Lx.
The literal left/right truncation lemmas preserve this coefficient, including
negative supports. The truncated inputs agree at EVERY evaluated coefficient:
below their cutoffs use hxx/hyy, and above them both lists are empty there.
Apply coefficientValue_mul_congr. Keep all four lower-bound hypotheses.
-/
/-- mul.
Source: 04-calculus.tex:245–277,315–346. -/
theorem TaylorSeries.CoefficientsEqBelow.mul
    (v : TermValuation m d) (M Lx Ly : ℝ) (x x' y y' : TaylorSeries m d)
    (hx : TaylorSeries.LowerBound Lx x) (hx' : TaylorSeries.LowerBound Lx x')
    (hy : TaylorSeries.LowerBound Ly y) (hy' : TaylorSeries.LowerBound Ly y')
    (hxx : TaylorSeries.CoefficientsEqBelow v (M - Ly) x x')
    (hyy : TaylorSeries.CoefficientsEqBelow v (M - Lx) y y') :
    TaylorSeries.CoefficientsEqBelow v M (TaylorSeries.mul x y) (TaylorSeries.mul x' y') := by
  intro c hc
  let xcut := TaylorSeries.truncate (M - Ly) x
  let x'cut := TaylorSeries.truncate (M - Ly) x'
  let ycut := TaylorSeries.truncate (M - Lx) y
  let y'cut := TaylorSeries.truncate (M - Lx) y'
  have hxc : ∀ t, TaylorSeries.coefficientValue v t xcut =
      TaylorSeries.coefficientValue v t x'cut := by
    intro t
    exact coefficientValue_truncate_eq_of_coefficientsEqBelow v (M - Ly) x x' hxx t
  have hyc : ∀ t, TaylorSeries.coefficientValue v t ycut =
      TaylorSeries.coefficientValue v t y'cut := by
    intro t
    exact coefficientValue_truncate_eq_of_coefficientsEqBelow v (M - Lx) y y' hyy t
  have hmulcut := TaylorSeries.coefficientValue_mul_congr v xcut x'cut ycut y'cut hxc hyc c
  have hleft : TaylorSeries.coefficientValue v c (TaylorSeries.mul xcut y) =
      TaylorSeries.coefficientValue v c (TaylorSeries.mul x y) := by
    unfold TaylorSeries.coefficientValue
    rw [TaylorSeries.coeffAt_mul_truncate_left (M - Ly) Ly c x y hy (by linarith)]
  have hleft' : TaylorSeries.coefficientValue v c (TaylorSeries.mul x'cut y') =
      TaylorSeries.coefficientValue v c (TaylorSeries.mul x' y') := by
    unfold TaylorSeries.coefficientValue
    rw [TaylorSeries.coeffAt_mul_truncate_left (M - Ly) Ly c x' y' hy' (by linarith)]
  have hxcut : TaylorSeries.LowerBound Lx xcut := by
    exact TaylorSeries.lowerBound_truncate hx
  have hx'cut : TaylorSeries.LowerBound Lx x'cut := by
    exact TaylorSeries.lowerBound_truncate hx'
  have hright : TaylorSeries.coefficientValue v c (TaylorSeries.mul xcut ycut) =
      TaylorSeries.coefficientValue v c (TaylorSeries.mul xcut y) := by
    unfold TaylorSeries.coefficientValue
    rw [TaylorSeries.coeffAt_mul_truncate_right Lx (M - Lx) c xcut y hxcut (by linarith)]
  have hright' : TaylorSeries.coefficientValue v c (TaylorSeries.mul x'cut y'cut) =
      TaylorSeries.coefficientValue v c (TaylorSeries.mul x'cut y') := by
    unfold TaylorSeries.coefficientValue
    rw [TaylorSeries.coeffAt_mul_truncate_right Lx (M - Lx) c x'cut y' hx'cut (by linarith)]
  calc
    TaylorSeries.coefficientValue v c (TaylorSeries.mul x y) =
        TaylorSeries.coefficientValue v c (TaylorSeries.mul xcut y) := hleft.symm
    _ = TaylorSeries.coefficientValue v c (TaylorSeries.mul xcut ycut) := hright.symm
    _ = TaylorSeries.coefficientValue v c (TaylorSeries.mul x'cut y'cut) := hmulcut
    _ = TaylorSeries.coefficientValue v c (TaylorSeries.mul x'cut y') := hright'
    _ = TaylorSeries.coefficientValue v c (TaylorSeries.mul x' y') := hleft'

end Hilbert16.ExponentialMonomial
