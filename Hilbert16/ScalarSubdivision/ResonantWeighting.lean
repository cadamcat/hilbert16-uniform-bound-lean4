import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.PureStateScaling
import Hilbert16.ScalarSubdivision.ResonanceMargins
/-! # Exact rational weighting at a linear scalar resonance -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def weightedScalarProfiles {a : ℕ} (X : ScalarProfiles a) (α : ℚ) : ScalarProfiles a where
  count := X.count
  coefficient := X.coefficient
  clockPower j := X.clockPower j + α * X.statePower j
  statePower := X.statePower
  nonconstant j := by
    by_cases hs : X.statePower j = 0
    · left
      simpa only [hs, mul_zero, add_zero] using (X.nonconstant j).resolve_right (not_not.mpr hs)
    · exact Or.inr hs

/-- Rational weighting changes only the clock exponent of each original
generator. Source: 09-subdivision.tex:566–589. -/
theorem weightedScalarProfiles_value {a : ℕ} (X : ScalarProfiles a) (α : ℚ)
    (p : Space a) {τ U : ℝ} (hτ : 0 < τ) (hU : 0 < U) :
    (weightedScalarProfiles X α).value p τ U =
      X.value p τ (Real.rpow τ (α : ℝ) * U) := by
  change (fun j : Fin X.count => X.coefficient j p *
    Real.rpow τ ((X.clockPower j + α * X.statePower j : ℚ) : ℝ) *
    Real.rpow U (X.statePower j : ℝ)) = _
  funext j
  simp only [ScalarProfiles.value, Rat.cast_add, Rat.cast_mul, Real.rpow_eq_pow]
  rw [Real.rpow_add hτ, Real.mul_rpow (Real.rpow_nonneg hτ.le _) hU.le,
    ← Real.rpow_mul hτ.le]
  ring

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def weightedScalarPiece (P : ScalarIdentityPiece A) (α : ℚ) : ScalarIdentityPiece A :=
  pureStateScalingPiece P (fun _ => 1) α
    (by simpa only [MvPolynomial.eval_C] using
      globallySubanalytic_polynomialGraphOn P.region_definable (MvPolynomial.C 1))
    (by intro x hx; exact one_ne_zero)

theorem weightedScalarPiece_coordinate (P : ScalarIdentityPiece A) (α : ℚ)
    (x : Space (a + 2)) :
    (weightedScalarPiece P α).coordinate x =
      ((P.coordinate x).1, (P.coordinate x).2 / Real.rpow (P.coordinate x).1 (α : ℝ)) := by
  simp only [weightedScalarPiece, pureStateScalingPiece_coordinate, one_mul]

theorem weightedScalarPiece_scalar (P : ScalarIdentityPiece A) (α : ℚ)
    (p : Space a) {τ : ℝ} (hτ : 0 < τ) (U : ℝ) :
    (weightedScalarPiece P α).scalar p (τ, U) =
      P.scalar p (τ, Real.rpow τ (α : ℝ) * U) / Real.rpow τ (α : ℝ) - (α : ℝ) * U := by
  simpa only [weightedScalarPiece, one_mul] using
    pureStateScalingPiece_scalar P (fun _ => 1) α _ _ p hτ one_ne_zero U

/-- The physical weighted chart carries the exact field, including the
subtracted resonance and the original factor evaluated at its old profiles.
Source: 09-subdivision.tex:579–589. -/
theorem weightedScalarPiece_annulus_identity (P : ScalarIdentityPiece A) (α : ℚ)
    {ε : ℝ} (N : AnnulusForm P ε) (hs : N.statePower = 1) (ht : N.clockPower = 0)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    (weightedScalarPiece P α).scalar p ((weightedScalarPiece P α).coordinate x) =
      ((weightedScalarPiece P α).coordinate x).2 *
        (N.amplitude p * N.factor.value p
          (N.profiles.value p (P.coordinate x).1 (P.coordinate x).2) 0 - (α : ℝ)) := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let τ := (P.coordinate x).1
  let u := (P.coordinate x).2
  let s := Real.rpow τ (α : ℝ)
  have hτ : 0 < τ := P.positive_clock x hx
  have hsne : s ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hτ _)
  have hfield := N.identity x hx
  simp only [ht, hs, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero, mul_one, zpow_one] at hfield
  change P.scalar p (τ, u) =
    N.amplitude p * u * N.factor.value p (N.profiles.value p τ u) 0 at hfield
  have hrec : s * (u / s) = u := by field_simp
  simp only [weightedScalarPiece_coordinate]
  change (weightedScalarPiece P α).scalar p (τ, u / s) =
    u / s * (N.amplitude p * N.factor.value p (N.profiles.value p τ u) 0 - (α : ℝ))
  rw [weightedScalarPiece_scalar P α p hτ]
  change P.scalar p (τ, s * (u / s)) / s - (α : ℝ) * (u / s) = _
  rw [hrec, hfield]
  ring

/-- Differentiating the exact weighted field keeps the full logarithmic
state derivative. Source: 09-subdivision.tex:583–595. -/
theorem weightedField_hasDerivAt {F : ℝ → ℝ} {U A α F' : ℝ}
    (hF : HasDerivAt F F' U) :
    HasDerivAt (fun v => v * (A * F v - α))
      (A * (F U + U * F') - α) U := by
  have h := (hasDerivAt_id U).mul ((hF.const_mul A).sub_const α)
  change HasDerivAt (fun v => v * (A * F v - α))
    (1 * (A * F U - α) + U * (A * F')) U at h
  convert h using 1 <;> ring

#print axioms weightedScalarProfiles_value
#print axioms weightedScalarPiece
#print axioms weightedScalarPiece_scalar
#print axioms weightedScalarPiece_annulus_identity
#print axioms weightedField_hasDerivAt

end Hilbert16.ScalarSubdivision
