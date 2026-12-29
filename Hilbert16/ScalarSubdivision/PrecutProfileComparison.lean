import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.PrecutOuterAnalyticChoices
import Hilbert16.ScalarSubdivision.CoefficientProfileBounds
/-! # Profile comparison from unit bounds fixed before displacement -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic argumentCube)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))}

/-- An explicit reciprocal bound on the prepared units controls every
mixed profile. The constant is not chosen from a later physical piece.
Source: 09-subdivision.tex:233–254,433–477. -/
theorem preparedCoefficientMixedProfiles_bound_of_units
    (R : ScaledRationalScalarData P M q)
    (hV : GloballySubanalytic V) (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V R.preparationData) {K : ℝ} (hK : 1 ≤ K)
    (hb : ∀ i y, y ∈ argumentCube Q.argumentCount → K⁻¹ ≤ Q.unit i y ∧ Q.unit i y ≤ K) :
    ∀ (r : Fin (M + 1)) (x : Space (a + 2)), x ∈ preparedClockRegion P V →
      ∀ k : Fin (preparedCoefficientMixedProfiles R Q r).count,
        |(preparedCoefficientMixedProfiles R Q r).value (fun j => x (Fin.castAdd 2 j))
          ((preparedClockPiece P hV hopen Q).coordinate x).1 (P.coordinate x).2 k| ≤
            K ^ 2 * |actualCoefficientMixedRatios R r x k| := by
  intro r x hx k
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let τ := ((preparedClockPiece P hV hopen Q).coordinate x).1
  let Y := preparationArguments Q p τ
  have hY : Y ∈ argumentCube Q.argumentCount :=
    preparedClockPiece_bounded_arguments P hV hopen Q x hx
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hbound (L U : Fin ((((M + 1) + (q + 1)) + 1) + 1)) (X R : ℝ)
      (hrep : R = X * (Q.unit L Y / Q.unit U Y)) : |X| ≤ K ^ 2 * |R| :=
    pure_profile_bound hKpos (hb L Y hY).1 ((inv_pos.mpr hKpos).trans_le (hb U Y hY).1)
      (hb U Y hY).2 hrep
  dsimp only [preparedCoefficientMixedProfiles, appendScalarProfiles,
    preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles,
    numeratorProfiles] at k ⊢
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · have h := hbound (scaledNumeratorSlot M q (nonleadingIndex r k))
      (scaledNumeratorSlot M q r) _ _
      (preparedNumeratorCoefficient_profile_identity R hV hopen Q r hx k)
    simpa only [preparedNumeratorCoefficientProfiles, numeratorProfiles,
      actualCoefficientMixedRatios, ScalarProfiles.value, Fin.append_left] using h
  · have h := hbound (scaledDenominatorSlot M q (nonleadingIndex 0 k))
      (scaledDenominatorSlot M q 0) _ _
      (preparedDenominatorCoefficient_profile_identity R hV hopen Q hx k)
    simpa only [preparedDenominatorCoefficientProfiles, numeratorProfiles,
      actualCoefficientMixedRatios, ScalarProfiles.value, Fin.append_right] using h

variable {m n : ℕ} {Q : ScalarIdentityPiece A} {B : UniformBoxForm P} {θ : ℝ}
    {C : RegularCriticalBranch P B n θ} {R : RationalScalarData P M q}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The same full-cell unit bound restricts to every later actual
projection. Source: 09-subdivision.tex:69–76,563–571. -/
theorem FullCriticalPreparation.actualSignedNormalizedProjection_unit_bound
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (η₀ : ℝ) (b : Bool) {ρ₀ : ℝ}
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀
      (stateSign_sign b)) ρ₀)
    (hN : ∀ x ∈ (signedNearCenterPiece Q C.center η₀ (stateSign_sign b)).region,
      ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀ (stateSign_sign b)).numerator
        (clockBasePoint (signedNearCenterPiece Q C.center η₀ (stateSign_sign b)) x) ≠ 0)
    (c : Fin F.partition.count) {K : ℝ} (hK : 1 ≤ K)
    (hb : ∀ i y, y ∈ argumentCube (F.prepared c).argumentCount →
      K⁻¹ ≤ (F.prepared c).unit i y ∧ (F.prepared c).unit i y ≤ K)
    (k : Fin (signedNormalizationCount M q))
    (y : Space (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c).argumentCount)
    (hy : y ∈ argumentCube
      (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c).argumentCount) :
    K⁻¹ ≤ (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c).unit k y ∧
      (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c).unit k y ≤ K := by
  rw [F.actualSignedNormalizedProjection_unit_prepared hsub hcoord hscalar η₀ b D hN c k]
  exact hb (normalizedSignedSlot n m M q b k) y hy

/-- One ratio tolerance, taken from the full cell, makes every later
actual mixed profile small. The disk and the displacement stay after
that tolerance. Source: 09-subdivision.tex:243–261,563–571. -/
theorem FullCriticalPreparation.exists_precut_mixed_profile_tolerance
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (c : OpenClockCell F.partition) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : ℝ, 0 < μ ∧
      ∀ (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
        (hscalar : Q.scalar = P.scalar) (η₀ : ℝ) (b : Bool) {ρ₀ : ℝ}
        (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀
          (stateSign_sign b)) ρ₀)
        (hN : ∀ x ∈ (signedNearCenterPiece Q C.center η₀ (stateSign_sign b)).region,
          ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀
            (stateSign_sign b)).numerator
            (clockBasePoint (signedNearCenterPiece Q C.center η₀ (stateSign_sign b)) x) ≠ 0)
        (r : Fin (max M q + 1)) (x : Space (a + 2)),
        x ∈ preparedClockRegion (signedNearCenterPiece Q C.center η₀ (stateSign_sign b))
          (F.partition.cell c.val) →
        (∀ k, |actualCoefficientMixedRatios (D.normalizedData hN) r x k| < μ) →
        ∀ k, |(preparedCoefficientMixedProfiles (D.normalizedData hN)
          (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c.val) r).value
            (fun j => x (Fin.castAdd 2 j))
            ((preparedClockPiece (signedNearCenterPiece Q C.center η₀ (stateSign_sign b))
              (F.partition.definableCell c.val) c.property
              (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c.val)).coordinate
                x).1
            ((signedNearCenterPiece Q C.center η₀ (stateSign_sign b)).coordinate x).2 k| < ε := by
  obtain ⟨K, hK, hb⟩ := PreparedFamily.unit_bounds (F.prepared c.val)
  have hKsq : 0 < K ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le hK)
  refine ⟨ε / K ^ 2, div_pos hε hKsq, ?_⟩
  intro hsub hcoord hscalar η₀ b ρ₀ D hN r x hx hsmall k
  let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
  let Rn := D.normalizedData hN
  let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN c.val
  have hunit : ∀ i y, y ∈ argumentCube N.argumentCount →
      K⁻¹ ≤ N.unit i y ∧ N.unit i y ≤ K :=
    fun i y hy => F.actualSignedNormalizedProjection_unit_bound hsub hcoord hscalar η₀ b D hN
      c.val hK hb i y hy
  have hbound := preparedCoefficientMixedProfiles_bound_of_units Rn
    (F.partition.definableCell c.val) c.property N hK hunit r x hx k
  have heq : K ^ 2 * (ε / K ^ 2) = ε := by field_simp
  exact hbound.trans_lt ((mul_lt_mul_of_pos_left (hsmall k) hKsq).trans_eq heq)

end Hilbert16.ScalarSubdivision
