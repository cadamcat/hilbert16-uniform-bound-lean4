import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBump
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationCorrectionDegrees
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AuxiliaryInterpolation
import Hilbert16.ImplicitRoots.InterpolationAnchor
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationJets
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # Auxiliary interpolation within the finite initial formula -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped BigOperators

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

private theorem interpolationInitial_add_single
    (D : OrdinaryInterpolationDatum Q) (c c₀ : ℝ) (coeff : ℕ → Space n) (v : Space n)
    {d : ℕ} (positive : 0 < d) (matched : d ≤ Q.matchOrder) (z : ℂ) (j : Fin n) :
    interpolationInitial D c c₀ (coeff + Pi.single d v) z j =
      interpolationInitial D c c₀ coeff z j + (v j : ℂ) * interpolationBasis c c₀ D.anchor d z := by
  let basis := fun a => interpolationBasis c c₀ D.anchor a z
  let updated : ℕ → Space n := coeff + Pi.single d v
  have term (a : ℕ) :
      (if a = 0 then 0 else (updated a j : ℂ) * basis a) =
        (if a = 0 then 0 else (coeff a j : ℂ) * basis a) +
          (if a = d then (v j : ℂ) * basis d else 0) := by
    by_cases same : a = d
    · subst a
      simp [updated, positive.ne', add_mul]
    · by_cases zero : a = 0
      · simp [zero, positive.ne]
      · simp [updated, same, zero]
  have value : (∑ a ∈ Finset.range (Q.matchOrder + 1), if a = d then (v j : ℂ) * basis d else 0) =
      (v j : ℂ) * basis d := by
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_range.mpr (Nat.lt_succ_of_le matched)]
  unfold interpolationInitial
  change _ + (∑ a ∈ Finset.range (Q.matchOrder + 1),
    if a = 0 then 0 else (updated a j : ℂ) * basis a) = _
  simp_rw [term]
  rw [Finset.sum_add_distrib, value]
  simp only [add_assoc, basis]

private theorem interpolationInitial_lowerJets_of_coefficients
    (D : OrdinaryInterpolationDatum Q) (c c₀ : ℝ) (f f' : ℕ → Space n) (k : ℕ) (j : Fin n)
    (agrees : ∀ a, a ≤ k → f a = f' a) :
    realJet k (fun t => interpolationInitial D c c₀ f t j) D.anchor =
      realJet k (fun t => interpolationInitial D c c₀ f' t j) D.anchor := by
  have center (cf : ℕ → Space n) :
      realJet k (fun t => interpolationInitial D c c₀ cf t j) D.anchor =
        ((iteratedDeriv k (iCentered D c c₀ cf 0 0 j) 0 : ℝ) : ℂ) := by
    have restrict : (fun t : ℝ => interpolationInitial D c c₀ cf t j) =
        fun t : ℝ => (iCentered D c c₀ cf 0 0 j (t - D.anchor) : ℂ) := by
      funext t
      rw [← iFun_zero D c c₀ cf, iFun_ofReal]
      rfl
    rw [restrict, realJet_ofReal]
    simp only [iteratedDeriv_comp_sub_const, sub_self]
  rw [center, center]
  apply congrArg Complex.ofReal
  rcases Nat.eq_zero_or_pos k with zero | positive
  · subst k
    simp only [iteratedDeriv_zero, iCentered_zero]
  · rw [iteratedDeriv_iCentered D c c₀ f 0 0 j positive.ne',
      iteratedDeriv_iCentered D c c₀ f' 0 0 j positive.ne']
    have terms : (∑ a ∈ Finset.range (Q.matchOrder + 1),
        if a = 0 then 0 else f a j * iteratedDeriv k (basisR c c₀ a) 0) =
      ∑ a ∈ Finset.range (Q.matchOrder + 1),
        if a = 0 then 0 else f' a j * iteratedDeriv k (basisR c c₀ a) 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases low : a ≤ k
      · rw [agrees a low]
      · simp [(iteratedDeriv_basisR_zero c c₀ a).1 k (lt_of_not_ge low)]
    rw [terms]

/-- Insert the four terms of the auxiliary correction into the initial
coefficient table. The degrees are all above the retained order. -/
def auxiliaryInterpolationCoefficients (c h : ℝ) (r : ℕ)
    (coeff : ℕ → Space n) (ev od : Space n) : ℕ → Space n :=
  coeff + Pi.single (interpolationEven r) ((Real.tan (c * h) ^ 2) • ev) +
    Pi.single (interpolationEven r + 2) ev +
    Pi.single (interpolationOdd r) ((Real.tan (c * h) ^ 2) • od) +
    Pi.single (interpolationOdd r + 2) od

/-- The auxiliary correction is an initial finite interpolation formula with
the same lower jets. Source: `04-calculus.tex:714–744`. -/
theorem auxiliaryInterpolation_initial_formula
    (D : OrdinaryInterpolationDatum Q) (c c₀ : ℝ) (coeff : ℕ → Space n) (ev od : Space n)
    (room : Q.lowerOrder + 4 ≤ Q.matchOrder) :
    let updated := auxiliaryInterpolationCoefficients c D.height Q.lowerOrder coeff ev od
    (∀ z j, interpolationInitial D c c₀ updated z j = interpolationInitial D c c₀ coeff z j +
      (ev j : ℂ) * auxiliaryInterpolationBasis c c₀ D.anchor D.height
        (interpolationEven Q.lowerOrder) z +
      (od j : ℂ) * auxiliaryInterpolationBasis c c₀ D.anchor D.height
        (interpolationOdd Q.lowerOrder) z) ∧
    (∀ k, k ≤ Q.lowerOrder → ∀ j,
      realJet k (fun t => interpolationInitial D c c₀ updated t j) D.anchor =
        realJet k (fun t => interpolationInitial D c c₀ coeff t j) D.anchor) := by
  let r := Q.lowerOrder
  obtain ⟨evenLow, evenHigh, oddLow, oddHigh⟩ := interpolation_correction_degrees r
  have evenPos : 0 < interpolationEven r := by omega
  have oddPos : 0 < interpolationOdd r := by omega
  change r + 4 ≤ Q.matchOrder at room
  have evenMatched : interpolationEven r ≤ Q.matchOrder := by omega
  have oddMatched : interpolationOdd r ≤ Q.matchOrder := by omega
  have evenNextPos : 0 < interpolationEven r + 2 := by omega
  have oddNextPos : 0 < interpolationOdd r + 2 := by omega
  have evenNextMatched : interpolationEven r + 2 ≤ Q.matchOrder := by omega
  have oddNextMatched : interpolationOdd r + 2 ≤ Q.matchOrder := by omega
  refine ⟨?_, ?_⟩
  · intro z j
    simp only [auxiliaryInterpolationCoefficients]
    rw [interpolationInitial_add_single D c c₀ _ od oddNextPos oddNextMatched z j,
      interpolationInitial_add_single D c c₀ _ _ oddPos oddMatched z j,
      interpolationInitial_add_single D c c₀ _ ev evenNextPos evenNextMatched z j,
      interpolationInitial_add_single D c c₀ _ _ evenPos evenMatched z j]
    simp only [auxiliaryInterpolationBasis, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  · intro k low j
    apply interpolationInitial_lowerJets_of_coefficients
    intro a ha
    change k ≤ r at low
    have evenNe : a ≠ interpolationEven r := by omega
    have oddNe : a ≠ interpolationOdd r := by omega
    have nextEvenNe : a ≠ interpolationEven r + 2 := by omega
    have nextOddNe : a ≠ interpolationOdd r + 2 := by omega
    change auxiliaryInterpolationCoefficients c D.height r coeff ev od a = coeff a
    simp only [auxiliaryInterpolationCoefficients, Pi.add_apply, Pi.single_eq_of_ne evenNe,
      Pi.single_eq_of_ne oddNe, Pi.single_eq_of_ne nextEvenNe, Pi.single_eq_of_ne nextOddNe, add_zero]

#print axioms auxiliaryInterpolation_initial_formula

end Hilbert16.FramePolynomial.ChartRoomAssembly
