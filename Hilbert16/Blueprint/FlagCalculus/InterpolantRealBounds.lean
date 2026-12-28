import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # Full real-jet bounds of the selected ordinary interpolants -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Original complex derivative bounds control every requested real jet,
including the value, on the complete original real domain.
Source: 04-calculus.tex:751–786. -/
theorem LowerJetInterpolant.full_real_jet_bound {n : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} {S : OrdinaryInterpolationScheme Q}
    {D : OrdinaryInterpolationDatum Q} {c₀ : ℝ}
    (I : LowerJetInterpolant Q D S.scale c₀ S.constant)
    (hamplitude : interpolationAmplitude D c₀ ≤ S.radius)
    (j : Fin n) (a : ℕ) (ha : a ≤ Q.derivativeOrder) (u : ℝ) :
    ‖realJet a (fun v => (I.test.real_reference v j : ℂ)) u‖ ≤
      max S.constant (S.constant * S.radius) := by
  have hd : ∀ v : ℝ, (v : ℂ) ∈ I.test.domain := by
    intro v
    rw [I.domain]
    simpa [interpolationStrip] using Q.width_positive
  have hreference : (fun v => (I.test.real_reference v j : ℂ)) =
      fun v : ℝ => I.test.value (v : ℂ) j := by
    funext v
    exact (congrFun (I.test.real_agreement v (hd v)) j).symm
  rw [hreference]
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · change ‖I.test.value (u : ℂ) j‖ ≤ _
    exact ((norm_le_pi_norm _ j).trans (I.value_bound _ (by
      simpa only [← I.domain] using hd u))).trans (le_max_left _ _)
  · have hanalytic : AnalyticOnNhd ℂ (fun z => I.test.value z j) I.test.domain := by
      intro z hz
      exact ((ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).analyticAt _).comp
        (I.test.holomorphic z hz)
    rw [Hilbert16.ImplicitRoots.realJet_restrict I.test.domain_open hanalytic a (hd u)]
    have hj : iteratedDeriv a (fun z => I.test.value z j) (u : ℂ) =
        complexPathJet a (fun z => I.test.value z j) (u : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      rfl
    rw [hj]
    exact ((I.derivative_bound a hpos (by omega) j _ (by
      simpa only [← I.domain] using hd u)).trans
        (mul_le_mul_of_nonneg_left hamplitude S.constant_positive.le)).trans (le_max_right _ _)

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

#print axioms LowerJetInterpolant.full_real_jet_bound
#print axioms LowerJetInterpolant.real_jet_complex_jet

end Hilbert16.Blueprint
