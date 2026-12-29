import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
/-! # Full real-jet bounds of the selected ordinary interpolants -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Real restriction commutes with every finite derivative of the SAME
holomorphic interpolant on its complete original real domain. -/
theorem LowerJetInterpolant.real_jet_complex_jet {n : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} {D : OrdinaryInterpolationDatum Q}
    {c c₀ C : ℝ} (I : LowerJetInterpolant Q D c c₀ C)
    (j : Fin n) (a : ℕ) (u : ℝ) :
    realJet a (fun v => (I.test.real_reference v j : ℂ)) u =
      complexPathJet a (fun z => I.test.value z j) (u : ℂ) := by
  have hd : ∀ v : ℝ, (v : ℂ) ∈ I.test.domain := by
    intro v
    rw [I.domain]
    simpa [interpolationStrip] using Q.width_positive
  have hreference : (fun v => (I.test.real_reference v j : ℂ)) =
      fun v : ℝ => I.test.value (v : ℂ) j := by
    funext v
    exact (congrFun (I.test.real_agreement v (hd v)) j).symm
  have hanalytic : AnalyticOnNhd ℂ (fun z => I.test.value z j) I.test.domain := by
    intro z hz
    exact ((ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).analyticAt _).comp
      (I.test.holomorphic z hz)
  rw [hreference, Hilbert16.ImplicitRoots.realJet_restrict I.test.domain_open hanalytic a (hd u),
    iteratedDeriv_eq_iterate]
  rfl

end Hilbert16.Blueprint
