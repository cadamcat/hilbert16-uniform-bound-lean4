import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationAnchor
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationCoefficients
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationJets
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Formula
/-! # Uniqueness of the positive coefficients of every selected interpolant -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped BigOperators

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

/-- The actual initial formula has the triangular real jet equations for
arbitrary coefficient vectors. Source: 04-calculus.tex:715–727. -/
theorem interpolation_initial_real_jet (D : OrdinaryInterpolationDatum Q)
    (c c₀ : ℝ) (coeff : ℕ → Space n) (j : Fin n) {a : ℕ} (ha : 0 < a) :
    realJet a (fun u : ℝ => interpolationInitial D c c₀ coeff u j) D.anchor =
      ((iteratedDeriv a (bumpR c₀) 0 * (D.jet 0 j - b j) +
        ∑ i ∈ Finset.range (Q.matchOrder + 1),
          if i = 0 then 0 else coeff i j * iteratedDeriv a (basisR c c₀ i) 0 : ℝ) : ℂ) := by
  have hfun : (fun u : ℝ => interpolationInitial D c c₀ coeff u j) =
      fun u : ℝ => (iRef D c c₀ coeff 0 0 u j : ℂ) := by
    funext u
    rw [← congrFun (iFun_ofReal D c c₀ coeff 0 0 u) j, iFun_zero]
  rw [hfun, realJet_ofReal]
  change ((iteratedDeriv a (fun u : ℝ => iRef D c c₀ coeff 0 0 u j) D.anchor : ℝ) : ℂ) = _
  apply congrArg Complex.ofReal
  rw [iRef_eq_centered, iteratedDeriv_comp_sub_const]
  simp only [sub_self]
  rw [iteratedDeriv_iCentered D c c₀ coeff 0 0 j (Nat.ne_of_gt ha) 0]
  simp

/-- The triangular basis determines every positive coefficient, independently
of the unused coefficient at zero. Source: 04-calculus.tex:715–727. -/
theorem interpolation_basis_positive_unique (c c₀ : ℝ) (hc : 0 < c)
    (M : ℕ) (f g : ℕ → ℝ)
    (hmatch : ∀ a, 0 < a → a ≤ M →
      (∑ i ∈ Finset.range (M + 1),
        if i = 0 then 0 else f i * iteratedDeriv a (basisR c c₀ i) 0) =
      ∑ i ∈ Finset.range (M + 1),
        if i = 0 then 0 else g i * iteratedDeriv a (basisR c c₀ i) 0) :
    ∀ a, 0 < a → a ≤ M → f a = g a := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha ham
    have hsum : (∑ i ∈ Finset.range (M + 1),
        if i = 0 then 0 else (f i - g i) * iteratedDeriv a (basisR c c₀ i) 0) = 0 := by
      calc
        _ = (∑ i ∈ Finset.range (M + 1),
            if i = 0 then 0 else f i * iteratedDeriv a (basisR c c₀ i) 0) -
            ∑ i ∈ Finset.range (M + 1),
              if i = 0 then 0 else g i * iteratedDeriv a (basisR c c₀ i) 0 := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          split_ifs <;> ring
        _ = 0 := sub_eq_zero.mpr (hmatch a ha ham)
    have hsingle : (∑ i ∈ Finset.range (M + 1),
        if i = 0 then 0 else (f i - g i) * iteratedDeriv a (basisR c c₀ i) 0) =
        (f a - g a) * iteratedDeriv a (basisR c c₀ a) 0 := by
      rw [Finset.sum_eq_single a]
      · simp [Nat.ne_of_gt ha]
      · intro i hi hia
        by_cases hz : i = 0
        · simp [hz]
        · rw [if_neg hz]
          rcases lt_or_gt_of_ne hia with hlt | hgt
          · rw [ih i hlt (Nat.pos_of_ne_zero hz) (by omega), sub_self, zero_mul]
          · rw [(iteratedDeriv_basisR_zero c c₀ i).1 a hgt, mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    have hdiag : iteratedDeriv a (basisR c c₀ a) 0 ≠ 0 := by
      rw [(iteratedDeriv_basisR_zero c c₀ a).2]
      positivity
    rw [hsingle] at hsum
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hdiag)

/-- Every selected interpolant has the same positive matching coefficients
as the canonical triangular solve. Source: 04-calculus.tex:715–727. -/
theorem interpolation_selected_positive_coefficients (D : OrdinaryInterpolationDatum Q)
    {c c₀ C : ℝ} (hc : 0 < c) (I : LowerJetInterpolant Q D c c₀ C) :
    ∀ a, 0 < a → a ≤ Q.matchOrder →
      I.coefficient a = jetCoeff c c₀ D.jet (D.jet 0 - b) a := by
  intro a ha ham
  ext j
  apply interpolation_basis_positive_unique c c₀ hc Q.matchOrder
    (fun i => I.coefficient i j) (fun i => jetCoeff c c₀ D.jet (D.jet 0 - b) i j) ?_ a ha ham
  intro r hr hrm
  have hfun : (fun u : ℝ =>
      interpolationInitial D c c₀ (jetCoeff c c₀ D.jet (D.jet 0 - b)) u j) =
      fun u : ℝ => (iRef D c c₀ (jetCoeff c c₀ D.jet (D.jet 0 - b)) 0 0 u j : ℂ) := by
    funext u
    rw [← congrFun (iFun_ofReal D c c₀ _ 0 0 u) j, iFun_zero]
  have hcanonical : realJet r (fun u : ℝ =>
      interpolationInitial D c c₀ (jetCoeff c c₀ D.jet (D.jet 0 - b)) u j) D.anchor =
      (D.jet r j : ℂ) := by
    rw [hfun, realJet_ofReal]
    exact congrArg Complex.ofReal
      (iteratedDeriv_iRef_anchor D hc c₀ 0 0 j hrm (Or.inr rfl) (Or.inr rfl))
  have h := (I.initial_match r hrm j).trans hcanonical.symm
  rw [interpolation_initial_real_jet D c c₀ I.coefficient j hr,
    interpolation_initial_real_jet D c c₀ _ j hr] at h
  exact add_left_cancel (Complex.ofReal_injective h)

end Hilbert16.InversePackets.DatumEstimates
