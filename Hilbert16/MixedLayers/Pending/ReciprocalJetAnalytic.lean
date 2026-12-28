import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

 /-- Analytic dependence of finite rational jets on the retained ratio. Source: `08-mixed.tex:536–553,737–746`.

The definition is a finite sum of finite products of nonnegative powers of analytic reciprocals. Apply analytic inverse using hU, then finite product/sum closure. Constants: q and J fixed; no common ratio disk or bound is asserted. -/
theorem analyticOnNhd_reciprocalProductJet {I : Type*} [DecidableEq I]
    (J : Finset I) (a b : I → ℂ) (U : Set ℂ)
    (hU : ∀ h ∈ U, ∀ j ∈ J, a j + b j * h ≠ 0) (q : ℕ) :
    AnalyticOnNhd ℂ (fun h => reciprocalProductJet J (fun j => a j + b j * h) q) U := by
  classical
  intro z hz
  have hrecip : ∀ j ∈ J, AnalyticAt ℂ (fun w : ℂ => (a j + b j * w)⁻¹) z := by
    intro j hj
    have hlin : AnalyticAt ℂ (fun w : ℂ => a j + b j * w) z := by
      fun_prop
    exact hlin.inv (hU z hz j hj)
  unfold reciprocalProductJet
  exact ((analyticAt_const.mul (Finset.analyticAt_fun_prod J hrecip)).mul
    (Finset.analyticAt_fun_sum (Finset.piAntidiag J q) (fun u hu =>
      Finset.analyticAt_fun_prod J (fun j hj => (hrecip j hj).pow (u j)))))

end Hilbert16.MixedLayers
