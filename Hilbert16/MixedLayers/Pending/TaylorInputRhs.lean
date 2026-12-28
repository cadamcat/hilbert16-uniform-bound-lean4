import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
/-!
# Taylor coefficients of a constant minus derivative minus function
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. `f` and `p` are analytic, hence smooth, near `0`; iterated derivatives at `0`
depend only on the germ. Linearity of `iteratedDeriv` near `0`; the iterated derivative of a
constant is the constant for `j = 0` and `0` otherwise; `iteratedDeriv j (deriv f) =
iteratedDeriv (j + 1) f` (`iteratedDeriv_succ'`). -/
/-- The `j`-th derivative at zero of `b - f' - p`. -/
theorem iteratedDeriv_const_sub_deriv_sub {f p : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hp : AnalyticAt ℂ p 0) (b : ℂ) (j : ℕ) :
    iteratedDeriv j (fun z => b - deriv f z - p z) 0 =
      (if j = 0 then b else 0) - iteratedDeriv (j + 1) f 0 - iteratedDeriv j p 0 := by
  have hdf : AnalyticAt ℂ (deriv f) 0 := hf.deriv
  have hconst : ContDiffAt ℂ j (fun _ : ℂ => b) 0 := contDiff_const.contDiffAt
  have hderiv : ContDiffAt ℂ j (deriv f) 0 := hdf.contDiffAt
  have hp' : ContDiffAt ℂ j p 0 := hp.contDiffAt
  have hconstSub : ContDiffAt ℂ j (fun z => b - deriv f z) 0 := hconst.sub hderiv
  calc
    iteratedDeriv j (fun z => b - deriv f z - p z) 0 =
        iteratedDeriv j (fun z => b - deriv f z) 0 - iteratedDeriv j p 0 :=
      iteratedDeriv_sub hconstSub hp'
    _ = (if j = 0 then b else 0) - iteratedDeriv (j + 1) f 0 - iteratedDeriv j p 0 := by
      have hfun : (fun z : ℂ => b - deriv f z) = (fun _ => b) - deriv f := rfl
      rw [hfun, iteratedDeriv_sub hconst hderiv, iteratedDeriv_const, ← iteratedDeriv_succ']

end Hilbert16.MixedLayers
