import Hilbert16.ScalarSubdivision.DefinablePowers
/-! # Definable finite nonnegative maxima -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

def nonnegativeMaximum : (m : ℕ) → (Fin m → ℝ) → ℝ
  | 0, _ => 0
  | m + 1, f => max (nonnegativeMaximum m (fun j => f j.castSucc)) (f (Fin.last m))

theorem nonnegativeMaximum_nonneg (m : ℕ) (f : Fin m → ℝ) :
    0 ≤ nonnegativeMaximum m f := by
  induction m with
  | zero => exact le_refl 0
  | succ m ih => exact (ih _).trans (le_max_left _ _)

theorem le_nonnegativeMaximum (m : ℕ) (f : Fin m → ℝ) (j : Fin m) :
    f j ≤ nonnegativeMaximum m f := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    exact Fin.lastCases (le_max_right _ _)
      (fun k => (ih (fun i => f i.castSucc) k).trans (le_max_left _ _)) j

theorem exists_eq_nonnegativeMaximum (m : ℕ) (f : Fin m → ℝ)
    (hpos : 0 < nonnegativeMaximum m f) : ∃ j, f j = nonnegativeMaximum m f := by
  induction m with
  | zero => exact (lt_irrefl (0 : ℝ) hpos).elim
  | succ m ih =>
    rcases le_total (nonnegativeMaximum m (fun j => f j.castSucc)) (f (Fin.last m)) with h | h
    · exact ⟨Fin.last m, (max_eq_right h).symm⟩
    · have hprev : 0 < nonnegativeMaximum m (fun j => f j.castSucc) := by
        simpa only [nonnegativeMaximum, max_eq_left h] using hpos
      obtain ⟨j, hj⟩ := ih _ hprev
      exact ⟨j.castSucc, by simpa only [nonnegativeMaximum, max_eq_left h] using hj⟩

theorem globallySubanalyticOn_max {n : ℕ} {U : Set (Space n)} {f g : Space n → ℝ}
    (hf : GloballySubanalyticOn U f) (hg : GloballySubanalyticOn U g) :
    GloballySubanalyticOn U (fun x => max (f x) (g x)) := by
  have hdiff := globallySubanalyticOn_signed_sub hf hg 1
  simp only [one_mul] at hdiff
  have habs := globallySubanalyticOn_abs hdiff
  have h := globallySubanalyticOn_polynomial_operation (globallySubanalyticOn_domain hf)
    ![f, g, fun x => |f x - g x|] (fun j => by fin_cases j <;> assumption)
    (MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2))
  have heq (x : Space n) : MvPolynomial.eval (fun j => ![f, g, fun x => |f x - g x|] j x)
      (MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)) =
        max (f x) (g x) := by
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_add,
      MvPolynomial.eval_X]
    change (1 / 2 : ℝ) * (f x + g x + |f x - g x|) = max (f x) (g x)
    rcases le_total (f x) (g x) with hfg | hgf
    · rw [max_eq_right hfg, abs_of_nonpos (sub_nonpos.mpr hfg)]
      ring
    · rw [max_eq_left hgf, abs_of_nonneg (sub_nonneg.mpr hgf)]
      ring
  simpa only [heq] using h

theorem globallySubanalyticOn_nonnegativeMaximum {n m : ℕ} {U : Set (Space n)}
    (hU : GloballySubanalytic U) (f : Fin m → Space n → ℝ)
    (hf : ∀ j, GloballySubanalyticOn U (f j)) :
    GloballySubanalyticOn U (fun x => nonnegativeMaximum m (fun j => f j x)) := by
  induction m with
  | zero => simpa only [nonnegativeMaximum, map_zero] using
      globallySubanalytic_polynomialGraphOn hU (0 : MvPolynomial (Fin n) ℝ)
  | succ m ih => exact globallySubanalyticOn_max (ih _ (fun j => hf j.castSucc)) (hf (Fin.last m))

end Hilbert16.ScalarSubdivision
