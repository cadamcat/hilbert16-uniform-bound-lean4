import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.CoefficientAnnulusCoverage
import Hilbert16.RegularSubdivision.Box.PrecutCoefficientAnnuli
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientMonomialIdentity
import Hilbert16.ScalarSubdivision.CoefficientProfileBounds
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.JointSignedCriticalPreparation
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedSignedPreparationData
import Hilbert16.ScalarSubdivision.PrecutOuterAnalyticChoices
import Hilbert16.ScalarSubdivision.PrecutProfileComparison
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactInput
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
import Hilbert16.ScalarSubdivision.SmallTimeArguments
/-! # Pre-cut annuli from pure-time and mixed profile bounds -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular RegAnn)

open Hilbert16.Blueprint

variable {d a M q m n : ℕ} {A : PolynomialFieldFamily d a} {P Q : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {C : RegularCriticalBranch P B n θ}
    {R : RationalScalarData P M q} {earlier : Fin m → Space (a + 1) → ℝ}

variable (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (η₀ : ℝ) (b : Bool) {ρ₀ : ℝ}
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀
      (stateSign_sign b)) ρ₀)
    (hN : ∀ x ∈ (signedNearCenterPiece Q C.center η₀ (stateSign_sign b)).region,
      ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀ (stateSign_sign b)).numerator
        (clockBasePoint (signedNearCenterPiece Q C.center η₀ (stateSign_sign b)) x) ≠ 0)

/-- Nonzero pure-time monomials and mixed coefficient profiles below the
pre-cut tolerance make the correction profile small enough for one annulus
subdivision. Source: 09-subdivision.tex:115–146,384–401,467–477,563–571. -/
theorem precut_room_annulus_of_profile_bounds_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
    (hlin : (r.val : ℤ) = 1 → preparedCoefficientClockPower (D.normalizedData hN)
      (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val) r ≠ 0)
    {ε δ : ℝ} (hδ : 0 < δ)
    (weights : Fin ((F.signedNormalizedProjection cell.val b).argumentCount +
      ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card)) → ℝ)
    (room : CoefficientScalarRoom
      (F.signedNormalizedProjection_units cell.val b E)
      (scaledCoefficientCorrectionData (max M q) q r)
      (F.signedNormalizedProjection cell.val b).argumentExponent
      (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
        (F.signedNormalizedProjection cell.val b).argumentExponent)
      weights ε δ)
    (hweights : ∀ j, weights j =
      ((preparedCoefficientCorrectionProfiles (D.normalizedData hN)
        (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val) r).statePower
        j : ℝ)) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
    let Rn := D.normalizedData hN
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    ∀ S : ScalarIdentityPiece A,
      S.region ⊆ (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).region →
      S.coordinate = (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).coordinate →
      S.scalar = (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).scalar →
      (∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0) →
      (∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0) →
      (∀ x ∈ S.region, ∀ k, N.argumentExponent k ≠ 0 →
        |N.argumentCoefficient k (fun j => x (Fin.castAdd 2 j)) *
          Real.rpow (S.coordinate x).1 (N.argumentExponent k : ℝ)| < δ) →
      (∀ x ∈ S.region, ∀ k,
        |(preparedCoefficientMixedProfiles Rn N r).value
          (fun j => x (Fin.castAdd 2 j)) (S.coordinate x).1 (S.coordinate x).2 k| < δ) →
      ∃ G : ScalarPieceSubdivision S, ∀ k, RegAnn (G.piece k) ε := by
  intro L Rn N S hreg hpiece hscale hlead hden hpure hmixed
  exact precut_room_annulus_subdivision_reg F hsub hcoord hscalar η₀ b D hN cell E r hlin weights room
    hweights S hreg hpiece hscale hlead hden fun x hx =>
      preparedCoefficientCorrectionProfiles_small_reg Rn N r (fun j => x (Fin.castAdd 2 j))
        (S.coordinate x).1 (S.coordinate x).2 hδ (fun k hk => hpure x hx k hk)
        (fun k => hmixed x hx k)

#print axioms precut_room_annulus_of_profile_bounds_reg

/-- A ratio tolerance fixed on the full cell makes later mixed profiles
small enough for the same annulus subdivision. The pure-time bound stays
on the subpiece. Source: 09-subdivision.tex:115–146,243–261,384–401,563–571. -/
theorem precut_room_annulus_of_ratio_bounds_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
    (hlin : (r.val : ℤ) = 1 → preparedCoefficientClockPower (D.normalizedData hN)
      (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val) r ≠ 0)
    {ε δ : ℝ} (hδ : 0 < δ)
    (weights : Fin ((F.signedNormalizedProjection cell.val b).argumentCount +
      ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card)) → ℝ)
    (room : CoefficientScalarRoom
      (F.signedNormalizedProjection_units cell.val b E)
      (scaledCoefficientCorrectionData (max M q) q r)
      (F.signedNormalizedProjection cell.val b).argumentExponent
      (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
        (F.signedNormalizedProjection cell.val b).argumentExponent)
      weights ε δ)
    (hweights : ∀ j, weights j =
      ((preparedCoefficientCorrectionProfiles (D.normalizedData hN)
        (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val) r).statePower
        j : ℝ)) :
    ∃ μ : ℝ, 0 < μ ∧
      let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
      let Rn := D.normalizedData hN
      let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
      ∀ S : ScalarIdentityPiece A,
        S.region ⊆ (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).region →
        S.coordinate = (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).coordinate →
        S.scalar = (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).scalar →
        (∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0) →
        (∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0) →
        (∀ x ∈ S.region, ∀ k, N.argumentExponent k ≠ 0 →
          |N.argumentCoefficient k (fun j => x (Fin.castAdd 2 j)) *
            Real.rpow (S.coordinate x).1 (N.argumentExponent k : ℝ)| < δ) →
        (∀ x ∈ S.region, ∀ k, |actualCoefficientMixedRatios Rn r x k| < μ) →
        ∃ G : ScalarPieceSubdivision S, ∀ k, RegAnn (G.piece k) ε := by
  obtain ⟨μ, hμ, htol⟩ := F.exists_precut_mixed_profile_tolerance cell hδ
  refine ⟨μ, hμ, ?_⟩
  intro L Rn N S hreg hpiece hscale hlead hden hpure hratio
  apply precut_room_annulus_of_profile_bounds_reg F hsub hcoord hscalar η₀ b D hN cell E r hlin hδ
    weights room hweights S hreg hpiece hscale hlead hden hpure
  intro x hx k
  have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
    simpa only [preparedClockPiece_region_eq_reg] using hreg hx
  have hprof := htol hsub hcoord hscalar η₀ b D hN r x hmem (fun j => hratio x hx j) k
  rw [hpiece]
  exact hprof

#print axioms precut_room_annulus_of_ratio_bounds_reg

/-- Nonzero pure-time weights below the pre-cut tolerance are the product
bounds of the ratio annulus. Source: 09-subdivision.tex:115–146,563–571. -/
theorem precut_room_annulus_of_time_weights_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
    (hlin : (r.val : ℤ) = 1 → preparedCoefficientClockPower (D.normalizedData hN)
      (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val) r ≠ 0)
    {ε δ : ℝ} (hδ : 0 < δ)
    (weights : Fin ((F.signedNormalizedProjection cell.val b).argumentCount +
      ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card)) → ℝ)
    (room : CoefficientScalarRoom
      (F.signedNormalizedProjection_units cell.val b E)
      (scaledCoefficientCorrectionData (max M q) q r)
      (F.signedNormalizedProjection cell.val b).argumentExponent
      (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
        (F.signedNormalizedProjection cell.val b).argumentExponent)
      weights ε δ)
    (hweights : ∀ j, weights j =
      ((preparedCoefficientCorrectionProfiles (D.normalizedData hN)
        (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val) r).statePower
        j : ℝ)) :
    ∃ μ : ℝ, 0 < μ ∧
      let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
      let Rn := D.normalizedData hN
      let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
      ∀ S : ScalarIdentityPiece A,
        S.region ⊆ (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).region →
        S.coordinate = (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).coordinate →
        S.scalar = (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).scalar →
        (∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0) →
        (∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0) →
        (∀ x ∈ S.region, ∀ k, N.argumentExponent k ≠ 0 →
          timeArgumentWeight S (N.argumentCoefficient k) (N.argumentExponent k) x < δ) →
        (∀ x ∈ S.region, ∀ k, |actualCoefficientMixedRatios Rn r x k| < μ) →
        ∃ G : ScalarPieceSubdivision S, ∀ k, RegAnn (G.piece k) ε := by
  obtain ⟨μ, hμ, hrest⟩ := precut_room_annulus_of_ratio_bounds_reg F hsub hcoord hscalar η₀ b D hN
    cell E r hlin hδ weights room hweights
  refine ⟨μ, hμ, ?_⟩
  intro L Rn N S hreg hpiece hscale hlead hden htime hratio
  apply hrest S hreg hpiece hscale hlead hden
  · intro x hx k hk
    have hpos : 0 < Real.rpow (S.coordinate x).1 (N.argumentExponent k : ℝ) := by
      rw [Real.rpow_eq_pow]
      exact Real.rpow_pos_of_pos (S.positive_clock x hx) _
    rw [abs_mul, abs_of_pos hpos]
    simpa only [timeArgumentWeight] using htime x hx k hk
  · exact hratio

#print axioms precut_room_annulus_of_time_weights_reg

end Hilbert16.ScalarSubdivision
