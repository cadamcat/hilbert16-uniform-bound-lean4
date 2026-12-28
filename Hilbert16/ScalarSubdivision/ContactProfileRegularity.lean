import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DirectionalContactSubdivision
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PreparedContactInput
import Hilbert16.ScalarSubdivision.PreparedPoleRadii
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Definability of contact baseline and profile coefficients -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn parameterBase)

theorem contactProfiles_coefficient_definable {a n : ℕ} {B : Set (Space n)}
    (X : ScalarProfiles a) (baseline : Space a → ℝ) (hs : ∀ j, X.statePower j ≠ 0)
    (parameter : Space n → Space a)
    (hX : ∀ j, GloballySubanalyticOn B (fun x => X.coefficient j (parameter x)))
    (ht : GloballySubanalyticOn B (fun x => baseline (parameter x)))
    (hnonneg : ∀ x ∈ B, 0 ≤ baseline (parameter x))
    (k : Fin (appendScalarProfiles (contactClockProfiles baseline)
      (contactMixedProfiles X baseline hs)).count) :
    GloballySubanalyticOn B (fun x =>
      (appendScalarProfiles (contactClockProfiles baseline)
        (contactMixedProfiles X baseline hs)).coefficient k (parameter x)) := by
  dsimp only [appendScalarProfiles, contactClockProfiles, contactMixedProfiles] at k ⊢
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [Fin.append_left]
    exact globallySubanalyticOn_inv ht
  · simp only [Fin.append_right]
    exact globallySubanalyticOn_mul (hX k)
      (globallySubanalyticOn_rpow_rat ht hnonneg (X.clockPower k))

variable {a m : ℕ} {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    {F : RegularPolynomialFactorizations g} {j : OpenPoleBand F}
    {i : Fin (poleBandCenterCount F j) × Bool} {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand.mixedProfiles_coefficient_definable (E : PreparedPoleBand f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) (k : Fin (E.mixedProfiles c r large).count) :
    GloballySubanalyticOn (parameterBase (E.preparation.cell c))
      ((E.mixedProfiles c r large).coefficient k) := by
  let Q := E.preparation.prepared c
  dsimp only [PreparedPoleBand.mixedProfiles, appendScalarProfiles,
    PreparedPoleBand.numeratorProfiles, Hilbert16.ScalarSubdivision.numeratorProfiles,
    PreparedPoleBand.poleProfiles, Hilbert16.ScalarSubdivision.poleProfiles] at k ⊢
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [Fin.append_left]
    exact globallySubanalyticOn_div (Q.coefficientDefinable
      (poleBandCoefficientSlot f F j m (nonleadingIndex r k)))
        (Q.coefficientDefinable (poleBandCoefficientSlot f F j m r))
  · cases h : large k
    · simp only [Fin.append_right, h, Bool.false_eq_true, ↓reduceIte]
      exact globallySubanalyticOn_inv (Q.coefficientDefinable (poleBandRadiusSlot f F j m (Sum.inl k)))
    · simp only [Fin.append_right, h, ↓reduceIte]
      exact Q.coefficientDefinable (poleBandRadiusSlot f F j m (Sum.inl k))

theorem PreparedPoleBand.contactBaselineData_definable
    {n : ℕ} {B : Set (Space n)} (E : PreparedPoleBand f F j i earlier)
    (c : Fin E.preparation.count) (baseline : Space a → ℝ) (parameter : Space n → Space a)
    (hcoeff : ∀ k, GloballySubanalyticOn B (fun x => E.contactCoefficient c k (parameter x)))
    (ht : GloballySubanalyticOn B (fun x => baseline (parameter x)))
    (hnonneg : ∀ x ∈ B, 0 ≤ baseline (parameter x))
    (k : Fin ((E.preparation.prepared c).argumentCount + (F.degree j.val + F.degree j.val))) :
    GloballySubanalyticOn B (fun x => E.contactBaselineData c baseline (parameter x) k) :=
  globallySubanalyticOn_mul (hcoeff k) (globallySubanalyticOn_rpow_rat ht hnonneg (E.contactPower c k))

#print axioms contactProfiles_coefficient_definable
#print axioms PreparedPoleBand.mixedProfiles_coefficient_definable
#print axioms PreparedPoleBand.contactBaselineData_definable

end Hilbert16.ScalarSubdivision
