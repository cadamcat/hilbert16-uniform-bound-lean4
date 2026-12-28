import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonPacketTest
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
import Hilbert16.FlagContours.Slice
/-! # The vertical ordinary derivatives of the actual comparison tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.FlagContours

/-- On a signed vertical line the ordinary holomorphic derivative has
the same norm as the complex derivative at the identical input. -/
theorem signedOrdinaryPathJet_norm {n M : ℕ} {b : Space n}
    (T : OrdinaryTest n b M) (sign : Bool) (t v : ℝ) (i : Fin n)
    (r : ℕ) (inside : atHeight sign t v ∈ T.domain) :
    ‖realJet r (fun w => T.value (atHeight sign t w) i) v‖ =
      ‖complexPathJet r (fun z => T.value z i) (atHeight sign t v)‖ := by
  let f := fun z => T.value z i
  let a := Complex.I * (lateralSign sign : ℂ)
  have analytic : AnalyticOnNhd ℂ f T.domain := by
    intro z hz
    exact ((ContinuousLinearMap.proj i : ComplexSpace n →L[ℂ] ℂ).analyticAt _).comp
      (T.holomorphic z hz)
  have line (w : ℝ) : atHeight sign t w = (t : ℂ) + (w : ℂ) * a := by
    rw [atHeight_eq, mul_comm (Complex.I * (lateralSign sign : ℂ))]
  have jet := holomorphicLine_realJet T.domain_open analytic v a (t : ℂ) r (line v ▸ inside)
  have normA : ‖a‖ = 1 := by
    simp [a, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_lateralSign]
  simp_rw [line]
  change ‖realJet r (fun w => f ((t : ℂ) + (w : ℂ) * a)) v‖ = _
  rw [jet, norm_mul, norm_pow, normA, one_pow, one_mul]
  simp only [complexPathJet, iteratedDeriv_eq_iterate] <;> rfl

/-- One common ordinary vertical derivative bound comes from the
chosen interpolants, with the pointwise vanishing amplitude retained
as well. The later-order test has exactly the same ordinary function.
Source: 04-calculus.tex:695–709,746–786,847–864. -/
theorem comparisonInterpolants_verticalJet_bound {n : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} {S : OrdinaryInterpolationScheme Q}
    {ι : Type} {I : OrdinaryInterpolationFamilyInput S ι} (U : ControlledOrdinaryInterpolants I)
    (i : ι) (M : ℕ) (sign : Bool) (t v : ℝ) (j : Fin n) {r : ℕ}
    (positive : 0 < r) (order : r ≤ Q.derivativeOrder + 1)
    (inside : atHeight sign t v ∈ (U.completeTest i M).domain) :
    ‖realJet r (fun w => (U.completeTest i M).value (atHeight sign t w) j) v‖ ≤
      S.constant * I.small.value (I.datum i).anchor ∧
    ‖realJet r (fun w => (U.completeTest i M).value (atHeight sign t w) j) v‖ ≤
      S.constant * S.radius := by
  rw [signedOrdinaryPathJet_norm _ sign t v j r inside]
  change ‖complexPathJet r (fun z => (U.selected i).test.value z j) (atHeight sign t v)‖ ≤ _ ∧
    ‖complexPathJet r (fun z => (U.selected i).test.value z j) (atHeight sign t v)‖ ≤ _
  have covered : atHeight sign t v ∈ interpolationStrip Q.width := by
    change atHeight sign t v ∈ (U.selected i).test.domain at inside
    rwa [← (U.selected i).domain]
  have pay := (U.selected i).derivative_bound r positive order j _ covered
  exact ⟨pay.trans (mul_le_mul_of_nonneg_left (I.amplitude_bound i) S.constant_positive.le),
    pay.trans (mul_le_mul_of_nonneg_left (I.amplitude_small i).le S.constant_positive.le)⟩

#print axioms signedOrdinaryPathJet_norm
#print axioms comparisonInterpolants_verticalJet_bound

end Hilbert16.CleanRoom
