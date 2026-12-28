import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.FlagLogDependent
import Hilbert16.OneRateLayers.Pending.FlagLogFree
import Hilbert16.TerminalAtlas.OrdinaryBackgroundScale
noncomputable section

namespace Hilbert16.TerminalAtlas

open Hilbert16.Blueprint Hilbert16.OneRateLayers

/- Induct on the finite iterate defining flagLogVector: real inputs stay
real under sums, products and complex exponentials. Then project the
existing free and dependent logarithm equations to real parts, using
Complex.exp_ofReal for the now real logarithms. -/
private lemma flagLogStep_iterate_im_zero {m k : ℕ} (F : FlagSignature m k)
    (background : Space m) (freeLog : Space k) (n : ℕ) (i : Fin m) :
    (((flagLogStep F (fun j => (background j : ℂ)) (fun l => (freeLog l : ℂ)))^[n] 0) i).im = 0 := by
  induction n generalizing i with
  | zero =>
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    dsimp [flagLogStep]
    split_ifs with h
    · simp
    · simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [Complex.im_ofReal_mul]
      have hL : ((flagLogStep F (fun j => (background j : ℂ))
          (fun l => (freeLog l : ℂ)))^[n] 0 j) =
          ((((flagLogStep F (fun j => (background j : ℂ))
          (fun l => (freeLog l : ℂ)))^[n] 0 j).re : ℝ) : ℂ) := by
        apply Complex.ext
        · rfl
        · simp [ih j]
      rw [hL, Complex.exp_ofReal_im, mul_zero]

/-- Real inputs give the same real triangular logarithm equations.
Source: 02-flags.tex:25–49. -/
theorem realFlagLogVector_equations {m k : ℕ} (F : FlagSignature m k)
    (background : Space m) (freeLog : Space k) :
    (∀ i, (flagLogVector F (fun j => (background j : ℂ))
      (fun l => (freeLog l : ℂ)) i).im = 0) ∧
    (∀ l, realFlagLogVector F background freeLog (F.freeNode l) = freeLog l) ∧
    (∀ i, i ∉ Set.range F.freeNode → realFlagLogVector F background freeLog i =
      ∑ j, F.coefficient i j * Real.exp (realFlagLogVector F background freeLog j) +
        background i) := by
  have h1 : ∀ i, (flagLogVector F (fun j => (background j : ℂ))
      (fun l => (freeLog l : ℂ)) i).im = 0 := by
    intro i
    exact flagLogStep_iterate_im_zero F background freeLog m i
  have h2 : ∀ l, realFlagLogVector F background freeLog (F.freeNode l) = freeLog l := by
    intro l
    dsimp [realFlagLogVector]
    rw [flagLogVector_free F (fun j => (background j : ℂ)) (fun l => (freeLog l : ℂ)) l]
    simp
  have h3 : ∀ i, i ∉ Set.range F.freeNode → realFlagLogVector F background freeLog i =
      ∑ j, F.coefficient i j * Real.exp (realFlagLogVector F background freeLog j) +
        background i := by
    intro i hi
    have hdep := flagLogVector_dependent F (fun j => (background j : ℂ))
      (fun l => (freeLog l : ℂ)) hi
    have hreal (j : Fin m) :
        flagLogVector F (fun j => (background j : ℂ)) (fun l => (freeLog l : ℂ)) j =
          ((realFlagLogVector F background freeLog j : ℝ) : ℂ) := by
      apply Complex.ext
      · rfl
      · simp [h1 j]
    have hexp (j : Fin m) :
        (Complex.exp (flagLogVector F (fun j => (background j : ℂ))
          (fun l => (freeLog l : ℂ)) j)).re =
          Real.exp (realFlagLogVector F background freeLog j) := by
      rw [hreal j, Complex.exp_ofReal_re]
    have h_re := congrArg Complex.re hdep
    rw [Complex.add_re, Complex.re_sum, Complex.ofReal_re] at h_re
    change (flagLogVector F (fun j => (background j : ℂ))
      (fun l => (freeLog l : ℂ)) i).re = _
    rw [h_re]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.re_ofReal_mul, hexp j]
  exact ⟨h1, h2, h3⟩

end Hilbert16.TerminalAtlas
