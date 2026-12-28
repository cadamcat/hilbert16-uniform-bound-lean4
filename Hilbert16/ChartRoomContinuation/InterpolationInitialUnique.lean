import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationAnchor
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationJets
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # Uniqueness of the initial finite interpolation coefficients -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped BigOperators

/-- The positive-order jets at the interpolation anchor determine all positive
coefficients through the matched order. Source: `04-calculus.tex:714–728`. -/
theorem interpolationInitial_coefficients_unique
    {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}
    (D : OrdinaryInterpolationDatum Q) {c : ℝ} (hc : 0 < c) (c₀ : ℝ)
    (f f' : ℕ → Space n)
    (matchJets : ∀ a, 0 < a → a ≤ Q.matchOrder → ∀ j,
      realJet a (fun t => interpolationInitial D c c₀ f t j) D.anchor =
        realJet a (fun t => interpolationInitial D c c₀ f' t j) D.anchor) :
    ∀ a, 0 < a → a ≤ Q.matchOrder → f a = f' a := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro positive matched
    have nonzero := Nat.ne_of_gt positive
    funext j
    have restriction (coeff : ℕ → Space n) :
        (fun t : ℝ => interpolationInitial D c c₀ coeff t j) =
          fun t : ℝ => (iCentered D c c₀ coeff 0 0 j (t - D.anchor) : ℂ) := by
      funext t
      rw [← iFun_zero D c c₀ coeff, iFun_ofReal]
      rfl
    have jets := matchJets a positive matched j
    rw [restriction f, restriction f', realJet_ofReal, realJet_ofReal] at jets
    have realJets := Complex.ofReal_injective jets
    simp only [iteratedDeriv_comp_sub_const, sub_self] at realJets
    rw [iteratedDeriv_iCentered D c c₀ f 0 0 j nonzero,
      iteratedDeriv_iCentered D c c₀ f' 0 0 j nonzero] at realJets
    simp only [Pi.zero_apply, zero_mul, add_zero] at realJets
    let term (coeff : ℕ → Space n) (i : ℕ) :=
      if i = 0 then 0 else coeff i j * iteratedDeriv a (basisR c c₀ i) 0
    have sums : ∑ i ∈ Finset.range (Q.matchOrder + 1), term f i =
        ∑ i ∈ Finset.range (Q.matchOrder + 1), term f' i := add_left_cancel realJets
    have sumZero : ∑ i ∈ Finset.range (Q.matchOrder + 1), (term f i - term f' i) = 0 := by
      rw [Finset.sum_sub_distrib, sums, sub_self]
    have difference : term f a - term f' a = 0 := by
      rw [Finset.sum_eq_single a] at sumZero
      · exact sumZero
      · intro i _ different
        rcases lt_or_gt_of_ne different with earlier | later
        · by_cases zero : i = 0
          · simp [term, zero]
          · simp [term, ih i earlier (Nat.pos_of_ne_zero zero) (earlier.le.trans matched)]
        · simp [term, (iteratedDeriv_basisR_zero c c₀ i).1 a later]
      · intro missing
        exact (missing (Finset.mem_range.mpr (Nat.lt_succ_of_le matched))).elim
    simp only [term, nonzero, ite_false] at difference
    rw [← sub_mul] at difference
    have diagonal : iteratedDeriv a (basisR c c₀ a) 0 ≠ 0 := by
      rw [(iteratedDeriv_basisR_zero c c₀ a).2]
      positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp difference).resolve_right diagonal)

#print axioms interpolationInitial_coefficients_unique

end Hilbert16.FramePolynomial.ChartRoomAssembly
