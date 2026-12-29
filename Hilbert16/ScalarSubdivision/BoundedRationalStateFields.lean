import Hilbert16.ScalarSubdivision.ContactAnalyticField
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Joint bounded analytic fields for finite rational coefficient data -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def rationalStateNumerator (M q : ℕ) (x : ComplexSpace ((M + 1) + (q + 1) + 1)) : ℂ :=
  ∑ k : Fin (M + 1), x (Fin.castAdd 1 (Fin.castAdd (q + 1) k)) *
    x (Fin.natAdd ((M + 1) + (q + 1)) (0 : Fin 1)) ^ k.val

def rationalStateDenominator (M q : ℕ) (x : ComplexSpace ((M + 1) + (q + 1) + 1)) : ℂ :=
  ∑ k : Fin (q + 1), x (Fin.castAdd 1 (Fin.natAdd (M + 1) k)) *
    x (Fin.natAdd ((M + 1) + (q + 1)) (0 : Fin 1)) ^ k.val

def rationalStateFunction (M q : ℕ) (x : ComplexSpace ((M + 1) + (q + 1) + 1)) : ℂ :=
  rationalStateNumerator M q x / rationalStateDenominator M q x

def rationalStateDomain (M q : ℕ) : Set (ComplexSpace ((M + 1) + (q + 1) + 1)) :=
  {x | rationalStateDenominator M q x ≠ 0}

theorem rationalStateNumerator_analytic (M q : ℕ) (x : ComplexSpace ((M + 1) + (q + 1) + 1)) :
    AnalyticAt ℂ (rationalStateNumerator M q) x := by
  apply Finset.analyticAt_fun_sum
  intro k _
  exact ((ContinuousLinearMap.proj (R := ℂ) _).analyticAt x).mul
    (((ContinuousLinearMap.proj (R := ℂ) _).analyticAt x).pow k.val)

theorem rationalStateDenominator_analytic (M q : ℕ) (x : ComplexSpace ((M + 1) + (q + 1) + 1)) :
    AnalyticAt ℂ (rationalStateDenominator M q) x := by
  apply Finset.analyticAt_fun_sum
  intro k _
  exact ((ContinuousLinearMap.proj (R := ℂ) _).analyticAt x).mul
    (((ContinuousLinearMap.proj (R := ℂ) _).analyticAt x).pow k.val)

theorem rationalStateDomain_open (M q : ℕ) : IsOpen (rationalStateDomain M q) :=
  isOpen_ne_fun (continuous_iff_continuousAt.mpr (fun x => (rationalStateDenominator_analytic M q x).continuousAt))
    continuous_const

theorem rationalStateFunction_analytic (M q : ℕ) :
    AnalyticOnNhd ℂ (rationalStateFunction M q) (rationalStateDomain M q) := by
  intro x hx
  exact (rationalStateNumerator_analytic M q x).div (rationalStateDenominator_analytic M q x) hx

theorem rationalStateNumerator_complexify (M q : ℕ) (x : Space ((M + 1) + (q + 1) + 1)) :
    rationalStateNumerator M q (complexify x) =
      ((∑ k : Fin (M + 1), x (Fin.castAdd 1 (Fin.castAdd (q + 1) k)) *
        x (Fin.natAdd ((M + 1) + (q + 1)) (0 : Fin 1)) ^ k.val : ℝ) : ℂ) := by
  simp only [rationalStateNumerator, complexify, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow]

theorem rationalStateDenominator_complexify (M q : ℕ) (x : Space ((M + 1) + (q + 1) + 1)) :
    rationalStateDenominator M q (complexify x) =
      ((∑ k : Fin (q + 1), x (Fin.castAdd 1 (Fin.natAdd (M + 1) k)) *
        x (Fin.natAdd ((M + 1) + (q + 1)) (0 : Fin 1)) ^ k.val : ℝ) : ℂ) := by
  simp only [rationalStateDenominator, complexify, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow]

theorem rationalStateFunction_real (M q : ℕ) (x : Space ((M + 1) + (q + 1) + 1)) :
    (rationalStateFunction M q (complexify x)).im = 0 := by
  rw [rationalStateFunction, rationalStateNumerator_complexify, rationalStateDenominator_complexify,
    ← Complex.ofReal_div]
  rfl

theorem rationalStateFunction_arguments (M q : ℕ) (c : Space (M + 1)) (b : Space (q + 1)) (z : ℝ) :
    rationalStateFunction M q (complexify (stateProfileArguments c b z)) =
      (((∑ k : Fin (M + 1), c k * z ^ k.val) /
        (∑ k : Fin (q + 1), b k * z ^ k.val) : ℝ) : ℂ) := by
  rw [rationalStateFunction, rationalStateNumerator_complexify, rationalStateDenominator_complexify,
    ← Complex.ofReal_div]
  simp only [stateProfileArguments, Fin.append_left, Fin.append_right]

end Hilbert16.ScalarSubdivision
