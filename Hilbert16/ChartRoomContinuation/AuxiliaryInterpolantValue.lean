import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBump
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AuxiliaryInitialFormula
import Hilbert16.ChartRoomContinuation.AuxiliaryInterpolation
import Hilbert16.ChartRoomContinuation.AuxiliaryPrimaryCorrections
import Hilbert16.ChartRoomContinuation.InterpolationInitialUnique
/-! # The value of an interpolant with a prescribed auxiliary correction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.ImplicitRoots

/-- The modified initial jets and the original primary target identify the
interpolant with the original formula plus the auxiliary correction.
Source: `04-calculus.tex:714–744`. -/
theorem lowerJetInterpolant_auxiliaryValue
    {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}
    (D D' : OrdinaryInterpolationDatum Q) {c c₀ C C' : ℝ} (hc : 0 < c)
    (pole : |c * D.height| < Real.pi / 2)
    (J : LowerJetInterpolant Q D c c₀ C) (J' : LowerJetInterpolant Q D' c c₀ C')
    (ev od : Space n) (room : Q.lowerOrder + 4 ≤ Q.matchOrder)
    (anchor : D'.anchor = D.anchor) (height : D'.height = D.height)
    (valueJet : D'.jet 0 = D.jet 0) (target : D'.target = D.target)
    (jetMatch : ∀ a, a ≤ Q.matchOrder → ∀ j,
      realJet a (fun t => interpolationInitial D' c c₀
        (auxiliaryInterpolationCoefficients c D.height Q.lowerOrder J.coefficient ev od) t j)
        D'.anchor = (D'.jet a j : ℂ))
    (primary : ∀ j, (ev j : ℂ) * auxiliaryInterpolationBasis c c₀ D.anchor D.height
        (interpolationEven Q.lowerOrder) (interpolationPoint D) +
      (od j : ℂ) * auxiliaryInterpolationBasis c c₀ D.anchor D.height
        (interpolationOdd Q.lowerOrder) (interpolationPoint D) = 0) :
    ∀ z j, J'.test.value z j = J.test.value z j +
      (ev j : ℂ) * auxiliaryInterpolationBasis c c₀ D.anchor D.height
        (interpolationEven Q.lowerOrder) z +
      (od j : ℂ) * auxiliaryInterpolationBasis c c₀ D.anchor D.height
        (interpolationOdd Q.lowerOrder) z := by
  let updated := auxiliaryInterpolationCoefficients c D.height Q.lowerOrder J.coefficient ev od
  have coefficients := interpolationInitial_coefficients_unique D' hc c₀ J'.coefficient updated
    (fun a _ ha j => (J'.initial_match a ha j).trans (jetMatch a ha j).symm)
  have initial (z : ℂ) (j : Fin n) :
      interpolationInitial D' c c₀ J'.coefficient z j = interpolationInitial D c c₀ updated z j := by
    simp only [interpolationInitial, anchor, valueJet]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    by_cases zero : a = 0
    · simp [zero]
    · rw [coefficients a (Nat.pos_of_ne_zero zero) (Nat.le_of_lt_succ (Finset.mem_range.mp ha))]
  have addition := (auxiliaryInterpolation_initial_formula D c c₀ J.coefficient ev od room).1
  have initialPrimary (j : Fin n) : interpolationInitial D' c c₀ J'.coefficient (interpolationPoint D) j =
      interpolationInitial D c c₀ J.coefficient (interpolationPoint D) j := by
    rw [initial, addition, add_assoc, primary, add_zero]
  have point : interpolationPoint D' = interpolationPoint D := by
    simp only [interpolationPoint, anchor, height]
  have sameValue : J'.test.value (interpolationPoint D) = J.test.value (interpolationPoint D) := by
    calc
      _ = J'.test.value (interpolationPoint D') := congrArg J'.test.value point.symm
      _ = D'.target := J'.target
      _ = D.target := target
      _ = _ := J.target.symm
  have corrections := interpolation_primary_corrections_unique D.anchor c₀ Q.lowerOrder hc
    D.height_ne pole J'.evenCorrection J'.oddCorrection J.evenCorrection J.oddCorrection (fun j => by
      have eq := congrFun sameValue j
      rw [J'.formula, J.formula, initialPrimary, anchor, add_assoc, add_assoc] at eq
      exact add_left_cancel eq)
  intro z j
  rw [J'.formula, J.formula, initial, addition, anchor, corrections.1, corrections.2]
  ring

#print axioms lowerJetInterpolant_auxiliaryValue

end Hilbert16.FramePolynomial.ChartRoomAssembly
