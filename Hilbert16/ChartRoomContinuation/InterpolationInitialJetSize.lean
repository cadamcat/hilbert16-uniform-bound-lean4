import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationJetSize
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationCoefficients
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationScheme
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # The finite jet size of a matched interpolation datum -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped BigOperators

/-- The sum of the positive matched jet norms is bounded by the value-offset
term and the sum of the finite coefficient norms. The constants depend only
on the interpolation request. Source: `04-calculus.tex:714–729,751–784`. -/
theorem interpolationJetSize_le_of_initial_match
    {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}
    (D D' : OrdinaryInterpolationDatum Q) {c₀ : ℝ} (hc₀ : 0 < c₀) (scale : c₀ ≤ iScale Q)
    (coeff : ℕ → Space n)
    (jetMatch : ∀ a, a ≤ Q.matchOrder → ∀ j,
      realJet a (fun t => interpolationInitial D (iScale Q) c₀ coeff t j) D.anchor =
        (D'.jet a j : ℂ)) :
    interpolationJetSize D' ≤
      (∑ a ∈ Finset.range (Q.matchOrder + 1), bumpConst a) * c₀ * ‖D.jet 0 - b‖ +
      (∑ a ∈ Finset.range (Q.matchOrder + 1), basisConst Q.width a) * iSize Q coeff 0 0 := by
  let c := iScale Q
  let B (a : ℕ) := bumpConst a * c₀ * ‖D.jet 0 - b‖ + basisConst Q.width a * iSize Q coeff 0 0
  have Bnonnegative (a : ℕ) : 0 ≤ B a := by
    have hb := bumpConst_nonneg a
    have hk := basisConst_nonneg Q.width_positive a
    have hs := iSize_nonneg Q coeff (0 : Space n) 0
    dsimp [B]
    positivity
  have anchor : |(D.anchor : ℂ).im| < Q.width := by simpa using Q.width_positive
  have term (a : ℕ) (matched : a ≤ Q.matchOrder) :
      (if a = 0 then 0 else ‖D'.jet a‖) ≤ B a := by
    by_cases zero : a = 0
    · simpa only [zero, ite_true] using Bnonnegative a
    · simp only [zero, ite_false]
      refine (pi_norm_le_iff_of_nonneg (Bnonnegative a)).2 fun j => ?_
      have derivative := norm_iteratedDeriv_iFun_le D hc₀ scale (iScale_le_one Q) Q.width_positive
        (iScale_mul_width' Q) coeff 0 0 j zero anchor
      have jets := realJet_restrict (poleFree_open c)
        (iFun_analyticOnNhd D hc₀.le scale coeff 0 0 j) a (mem_poleFree_of_im (Q := Q) anchor)
      rw [← jets] at derivative
      simp_rw [iFun_zero] at derivative
      rw [jetMatch a matched j, Complex.norm_real] at derivative
      exact derivative
  calc
    interpolationJetSize D' ≤ ∑ a ∈ Finset.range (Q.matchOrder + 1), B a :=
      Finset.sum_le_sum fun a ha => term a (Nat.le_of_lt_succ (Finset.mem_range.mp ha))
    _ = _ := by
      simp only [B, Finset.sum_add_distrib, Finset.sum_mul]

#print axioms interpolationJetSize_le_of_initial_match

end Hilbert16.FramePolynomial.ChartRoomAssembly
