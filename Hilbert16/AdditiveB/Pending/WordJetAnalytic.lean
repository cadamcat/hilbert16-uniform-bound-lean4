import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
/-! # Word jets of a holomorphic function are holomorphic -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint

/- Proof sketch. Induction on the word. For `j :: rest` the uncurried jet is `p ↦ fderiv ℂ g p v`
with `g` the uncurried jet of `rest` (analytic on `V` by induction) and `v` the fixed direction
of the definition. `AnalyticOnNhd.fderiv` makes `fderiv ℂ g` analytic on `V`, and evaluation at
`v` is a continuous linear map (`ContinuousLinearMap.apply ℂ _ v`), so the composition is
analytic (`ContinuousLinearMap.analyticOnNhd` composed with it). -/
/-- Every word jet of a function holomorphic on a set is holomorphic there.
Source: `06-additive.tex:1197–1208`. -/
theorem additiveWordJet_analytic {a : ℕ} {K : ScalarKernel a} (model : PrimitiveCertificate K)
    {F : ℂ → ℂ → ComplexSpace a → ℂ} {V : Set (ℂ × ℂ × ComplexSpace a)}
    (hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2) V)
    (word : List (Fin a)) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ComplexSpace a => additiveWordJet model F word p.1 p.2.1 p.2.2) V := by
  induction word with
  | nil => exact hF
  | cons j rest ih =>
    let v : ℂ × ℂ × ComplexSpace a :=
      (((model.clock 0 (Pi.single j (1 : ℝ)) : ℝ) : ℂ),
        ((model.clock 1 (Pi.single j (1 : ℝ)) : ℝ) : ℂ),
        complexify (model.withoutClocks (Pi.single j (1 : ℝ))))
    exact (ContinuousLinearMap.apply ℂ ℂ v).comp_analyticOnNhd (AnalyticOnNhd.fderiv ih)

end Hilbert16.AdditiveB
