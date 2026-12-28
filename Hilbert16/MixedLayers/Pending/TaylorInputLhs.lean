import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
/-!
# Taylor coefficients of an Euler-type operator
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. `g` is analytic, hence `ContDiffAt` of every order, on a neighbourhood of `0`;
iterated derivatives at `0` depend only on the germ (`Filter.EventuallyEq.iteratedDeriv_eq`).
Linearity of `iteratedDeriv` for functions smooth near `0`, and the Leibniz rule for
`z * deriv g z`: its `j`-th derivative at `0` is `j * iteratedDeriv (j - 1) (deriv g) 0 =
j * iteratedDeriv j g 0` (`iteratedDeriv_succ'`); for `j = 0` both sides are `0`.
Alternatively compare power series at `0` (`HasFPowerSeriesAt`). -/
/-- The `j`-th derivative at zero of `a g - c z g'` is `(a - j c)` times that of `g`. -/
theorem iteratedDeriv_mul_sub_mul_id_deriv {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (a c : ℂ)
    (j : ℕ) :
    iteratedDeriv j (fun z => a * g z - c * z * deriv g z) 0 =
      (a - (j : ℂ) * c) * iteratedDeriv j g 0 := by
  have hgSucc : ContDiffAt ℂ (j + 1) g 0 := hg.contDiffAt
  have hgj : ContDiffAt ℂ j g 0 := hgSucc.of_le (by exact_mod_cast Nat.le_succ j)
  have hderiv : ContDiffAt ℂ j (deriv g) 0 := hgSucc.derivWithin le_rfl
  have hid : ContDiffAt ℂ j (fun z : ℂ => z) 0 := contDiffAt_id
  have hmul :
      iteratedDeriv j (fun z : ℂ => z * deriv g z) 0 =
        (j : ℂ) * iteratedDeriv j g 0 := by
    change iteratedDeriv j ((fun z : ℂ => z) * deriv g) 0 = _
    rw [iteratedDeriv_mul hid hderiv]
    cases j with
    | zero => simp
    | succ n =>
      simp only [iteratedDeriv_fun_id_zero]
      rw [Finset.sum_eq_single 1]
      · simp [iteratedDeriv_succ']
      · intro i hi hne
        simp [hne]
      · intro h
        simp at h
  have hfirst : ContDiffAt ℂ j (fun z : ℂ => a * g z) 0 := by
    fun_prop
  have hsecond : ContDiffAt ℂ j (fun z : ℂ => c * (z * deriv g z)) 0 := by
    fun_prop
  have hfun :
      (fun z : ℂ => a * g z - c * z * deriv g z) =
        (fun z => a * g z) - (fun z => c * (z * deriv g z)) := by
    funext z
    dsimp
    ring
  rw [hfun, iteratedDeriv_sub hfirst hsecond,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, hmul]
  ring

end Hilbert16.MixedLayers
