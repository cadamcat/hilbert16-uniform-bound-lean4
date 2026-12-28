import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBump
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InterpolationInitialTaylorAtHeight
import Hilbert16.ImplicitRoots.InterpolationAnchor
import Hilbert16.ImplicitRoots.InterpolationCoefficients
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationScheme
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # A datum for the modified finite interpolation formula -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped BigOperators

/-- Replacing the initial higher jets by the jets of a finite formula with
the same primary value costs at most the two Taylor remainders. The input
error and the bounds on both tables must fit the fixed target-error budget.
Source: `04-calculus.tex:695–709,714–745,775–784`. -/
theorem modifiedInterpolationDatum_exists
    {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}
    (D : OrdinaryInterpolationDatum Q) {c₀ C K : ℝ} (hc₀ : 0 < c₀) (scale : c₀ ≤ iScale Q)
    (height : |D.height| < Q.width) (short : |D.height| ≤ 1)
    (J : LowerJetInterpolant Q D (iScale Q) c₀ C) (updated : ℕ → Space n)
    (primary : ∀ j, interpolationInitial D (iScale Q) c₀ updated (interpolationPoint D) j =
      interpolationInitial D (iScale Q) c₀ J.coefficient (interpolationPoint D) j)
    (targetBound : ‖D.target - (fun j => ∑ a ∈ Finset.range (Q.matchOrder + 1),
      (Complex.I * (D.height : ℂ)) ^ a / (a.factorial : ℂ) * (D.jet a j : ℂ))‖ ≤
        K * |D.height| ^ Q.errorOrder)
    (budget : K + 2 * (bumpConst (Q.matchOrder + 1) * c₀ * ‖D.jet 0 - b‖) +
      basisConst Q.width (Q.matchOrder + 1) *
        (iSize Q J.coefficient 0 0 + iSize Q updated 0 0) ≤ Q.targetError) :
    ∃ D' : OrdinaryInterpolationDatum Q,
      D'.anchor = D.anchor ∧ D'.height = D.height ∧ D'.jet 0 = D.jet 0 ∧ D'.target = D.target ∧
      ∀ a j, realJet a (fun t => interpolationInitial D' (iScale Q) c₀ updated t j) D'.anchor =
        (D'.jet a j : ℂ) := by
  let c := iScale Q
  let p := |D.height| ^ Q.errorOrder
  let bound (cf : ℕ → Space n) := bumpConst (Q.matchOrder + 1) * c₀ * ‖D.jet 0 - b‖ +
    basisConst Q.width (Q.matchOrder + 1) * iSize Q cf 0 0
  have pNonnegative : 0 ≤ p := pow_nonneg (abs_nonneg _) _
  have boundNonnegative (cf : ℕ → Space n) : 0 ≤ bound cf := by
    have := bumpConst_nonneg (Q.matchOrder + 1)
    have := basisConst_nonneg Q.width_positive (Q.matchOrder + 1)
    have := iSize_nonneg Q cf (0 : Space n) 0
    dsimp [bound]
    positivity
  have fact : (1 : ℝ) ≤ Q.matchOrder.factorial := by
    exact_mod_cast Nat.factorial_pos Q.matchOrder
  have remainder (cf : ℕ → Space n) (j : Fin n) :
      ‖interpolationInitial D c c₀ cf (interpolationPoint D) j -
        realTaylor Q.matchOrder (fun t => interpolationInitial D c c₀ cf t j) D.anchor D.height‖ ≤
      bound cf * p := by
    calc
      _ ≤ bound cf * |D.height| ^ (Q.matchOrder + 1) / Q.matchOrder.factorial :=
        interpolationInitial_taylor_at_height D hc₀ scale height cf j
      _ ≤ bound cf * |D.height| ^ (Q.matchOrder + 1) :=
        div_le_self (mul_nonneg (boundNonnegative cf) (pow_nonneg (abs_nonneg _) _)) fact
      _ ≤ bound cf * p := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (abs_nonneg _) short Q.matched_remainder) (boundNonnegative cf)
  let newJets (a : ℕ) (j : Fin n) := iteratedDeriv a (iCentered D c c₀ updated 0 0 j) 0
  have zeroJet : newJets 0 = D.jet 0 := by
    funext j
    simp only [newJets, iteratedDeriv_zero, iCentered_zero]
  have actualJets (a : ℕ) (j : Fin n) :
      realJet a (fun t => interpolationInitial D c c₀ updated t j) D.anchor = (newJets a j : ℂ) := by
    have restriction : (fun t : ℝ => interpolationInitial D c c₀ updated t j) =
        fun t : ℝ => (iCentered D c c₀ updated 0 0 j (t - D.anchor) : ℂ) := by
      funext t
      rw [← iFun_zero D c c₀ updated, iFun_ofReal]
      rfl
    rw [restriction, realJet_ofReal]
    simp only [newJets, iteratedDeriv_comp_sub_const, sub_self]
  let series (jets : ℕ → Space n) (j : Fin n) := ∑ a ∈ Finset.range (Q.matchOrder + 1),
    (Complex.I * (D.height : ℂ)) ^ a / (a.factorial : ℂ) * (jets a j : ℂ)
  have oldSeries (j : Fin n) :
      realTaylor Q.matchOrder (fun t => interpolationInitial D c c₀ J.coefficient t j) D.anchor D.height =
        series D.jet j := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [J.initial_match a (Nat.le_of_lt_succ (Finset.mem_range.mp ha)) j]
  have newSeries (j : Fin n) :
      realTaylor Q.matchOrder (fun t => interpolationInitial D c c₀ updated t j) D.anchor D.height =
        series newJets j := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [actualJets]
  have total : K + bound J.coefficient + bound updated ≤ Q.targetError := by
    calc
      _ = K + 2 * (bumpConst (Q.matchOrder + 1) * c₀ * ‖D.jet 0 - b‖) +
          basisConst Q.width (Q.matchOrder + 1) * (iSize Q J.coefficient 0 0 + iSize Q updated 0 0) := by
        dsimp [bound]
        ring
      _ ≤ _ := budget
  have targetError : ‖D.target - series newJets‖ ≤ Q.targetError * p := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg Q.targetError_nonnegative pNonnegative)).2 fun j => ?_
    change ‖D.target j - series newJets j‖ ≤ Q.targetError * p
    have oldTarget : ‖D.target j - series D.jet j‖ ≤ K * p :=
      (norm_le_pi_norm (D.target - series D.jet) j).trans targetBound
    let d := D.target j - series D.jet j
    let e := interpolationInitial D c c₀ J.coefficient (interpolationPoint D) j - series D.jet j
    let f := interpolationInitial D c c₀ updated (interpolationPoint D) j - series newJets j
    have oldRemainder : ‖e‖ ≤ bound J.coefficient * p := by
      simpa only [e, oldSeries] using remainder J.coefficient j
    have newRemainder : ‖f‖ ≤ bound updated * p := by
      simpa only [f, newSeries] using remainder updated j
    have split : D.target j - series newJets j = d - e + f := by
      dsimp [d, e, f]
      rw [primary j]
      ring
    calc
      _ = ‖d - e + f‖ := congrArg norm split
      _ ≤ ‖d‖ + ‖e‖ + ‖f‖ := (norm_add_le _ _).trans (add_le_add (norm_sub_le d e) le_rfl)
      _ ≤ K * p + bound J.coefficient * p + bound updated * p :=
        add_le_add (add_le_add oldTarget oldRemainder) newRemainder
      _ = (K + bound J.coefficient + bound updated) * p := by ring
      _ ≤ Q.targetError * p := mul_le_mul_of_nonneg_right total pNonnegative
  let D' : OrdinaryInterpolationDatum Q :=
    { anchor := D.anchor
      height := D.height
      height_ne := D.height_ne
      jet := newJets
      value_room := by simpa only [zeroJet] using D.value_room
      target := D.target
      target_error := targetError }
  refine ⟨D', rfl, rfl, zeroJet, rfl, ?_⟩
  intro a j
  have formula (t : ℂ) : interpolationInitial D' c c₀ updated t j =
      interpolationInitial D c c₀ updated t j := by
    have sameAnchor : D'.anchor = D.anchor := rfl
    have sameValue : D'.jet 0 = D.jet 0 := zeroJet
    simp only [interpolationInitial, sameAnchor, sameValue]
  change realJet a (fun t => interpolationInitial D' c c₀ updated t j) D.anchor = (newJets a j : ℂ)
  simpa only [formula] using actualJets a j

#print axioms modifiedInterpolationDatum_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
