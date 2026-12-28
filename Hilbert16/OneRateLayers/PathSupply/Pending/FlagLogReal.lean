import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

/- Proof sketch. `flagLogVector F B lam = (flagLogStep F B lam)^[m] 0`. Induction on `d`: every
entry of `(flagLogStep F B lam)^[d] 0` has zero imaginary part. Base: `0`. Step
(`Function.iterate_succ_apply'`, unfold `flagLogStep`, split the `dite`): a free entry is
`(lam l : ℂ)` with `Complex.ofReal_im`; a dependent entry is
`∑ j, (c : ℂ) * exp (L j) + (B i : ℂ)`; with `L j = ((L j).re : ℂ)` (`Complex.ext` from the
induction hypothesis) each `exp (L j)` is `((Real.exp (L j).re : ℝ) : ℂ)` (`Complex.ofReal_exp`),
so `Complex.im_sum`, `Complex.mul_im`, `Complex.ofReal_im` give `0`. -/
/-- With real backgrounds and real free logarithms all triangular logarithms are real. -/
theorem flagLogVector_im_eq_zero {m k : ℕ} (F : FlagSignature m k) (B : Fin m → ℝ)
    (lam : Fin k → ℝ) (i : Fin m) :
    (flagLogVector F (fun l => (B l : ℂ)) (fun l => (lam l : ℂ)) i).im = 0 := by
  let T := flagLogStep F (fun l => (B l : ℂ)) (fun l => (lam l : ℂ))
  have hiter : ∀ d (i : Fin m), ((T^[d] 0) i).im = 0 := by
    intro d
    induction d with
    | zero =>
        intro i
        simp
    | succ d ih =>
        intro i
        rw [Function.iterate_succ_apply']
        change (if h : i ∈ Set.range F.freeNode then
          (fun l => (lam l : ℂ)) (Classical.choose h)
          else ∑ j, (F.coefficient i j : ℂ) * Complex.exp ((T^[d] 0) j) + (B i : ℂ)).im = 0
        by_cases hfree : i ∈ Set.range F.freeNode
        · rw [dite_eq_left hfree]
          simp [Complex.ofReal_im]
        · rw [dite_eq_right hfree]
          rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_sum]
          apply Finset.sum_eq_zero
          intro j hj
          have hprev := ih j
          have hprev_real : (T^[d] 0) j = (((T^[d] 0) j).re : ℂ) := by
            apply Complex.ext
            · simp
            · exact hprev
          rw [hprev_real, ← Complex.ofReal_exp]
          simp
  simpa [flagLogVector, T] using hiter m i

end Hilbert16.OneRateLayers.PathSupply
