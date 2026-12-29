import Hilbert16.RegularSubdivision.Box.PrecutCoefficientAnnuli
import Hilbert16.ScalarSubdivision.ContactProfileRegularity
import Hilbert16.ScalarSubdivision.PrecutProfileComparison
import Hilbert16.ScalarSubdivision.ContactProfileSmallness
import Hilbert16.ScalarSubdivision.PrecutKernelTransport
/-! # Contact annuli from a kernel fixed before displacement -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular RegAnn)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn parameterBase)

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

/-- The actual contact scalar keeps its value when the monomial power,
argument exponents and mixed clock are replaced by equal data.
Source: 09-subdivision.tex:130–146,384–401,467–477. -/
theorem precut_contact_scalar_of_index_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
    (baseline : Space a → ℝ) {B : Set (Space a)}
    (hbaseline : GloballySubanalyticOn B baseline) (η : ℝ)
    {x : Space (a + 2)} {θ : ℝ} (hθ : 0 < θ) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
    let Rn := D.normalizedData hN
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let u := (L.coordinate x).2
    let τ := baseline p + θ
    x ∈ preparedClockRegion L (F.partition.cell cell.val) →
    0 < baseline p →
    (T.coordinate x).1 = τ →
    (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0 →
    (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0 →
    ∀ (power : ℝ)
      (exponents : Fin (F.prepared cell.val).argumentCount → ℝ)
      (clock : Fin ((Finset.univ.erase r).card +
        (Finset.univ.erase (0 : Fin (q + 1))).card) → ℝ),
      power = (preparedCoefficientClockPower Rn N r : ℝ) →
      (∀ j, (N.argumentExponent j : ℝ) = exponents j) →
      (∀ j, ((preparedCoefficientMixedProfiles Rn N r).clockPower j : ℝ) = clock j) →
      (contactClockPiece T hbaseline η).scalar p (θ, u) =
        (preparedCoefficientAmplitude Rn N r p *
            Real.rpow (baseline p) (power - 1)) *
          θ * u ^ (r.val : ℤ) *
          (coefficientContactFunction
            (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN cell.val E)
            (scaledCoefficientCorrectionData (max M q) q r)
            power exponents clock
            (complexify (preparedCoefficientContactInput Rn N r baseline p θ u))).re := by
  intro L Rn N T p u τ hx hbase hclock hlead hden power exponents clock hp he hc
  have hcontact := precut_room_contact_scalar_reg F hsub hcoord hscalar η₀ b D hN cell E r baseline
    hbaseline η hθ hx hbase hclock hlead hden
  let z := complexify (preparedCoefficientContactInput Rn N r baseline p θ u)
  have hcong := coefficientContactFunction_index_congr
    (V := F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN cell.val E)
    (V' := F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN cell.val E)
    (C := scaledCoefficientCorrectionData (max M q) q r)
    (power := (preparedCoefficientClockPower Rn N r : ℝ))
    (power' := power)
    (exponents := fun k => (N.argumentExponent k : ℝ))
    (exponents' := exponents)
    (clock := fun k => ((preparedCoefficientMixedProfiles Rn N r).clockPower k : ℝ))
    (clock' := clock)
    (fun (_k : Fin (signedNormalizationCount M q))
      (_z : ComplexSpace (F.prepared cell.val).argumentCount) => rfl)
    hp.symm he hc z
  have hpow : (preparedCoefficientClockPower Rn N r : ℝ) - 1 = power - 1 :=
    congrArg (fun t => t - 1) hp.symm
  rw [hpow, congrArg Complex.re hcong] at hcontact
  exact hcontact

/-- A kernel stored on the signed exponents represents the later contact
scalar. The actual exponents are matched one index at a time.
Source: 09-subdivision.tex:130–146,433–477. -/
theorem precut_signed_kernel_contact_scalar_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
    (baseline : Space a → ℝ) {B : Set (Space a)}
    (hbaseline : GloballySubanalyticOn B baseline) (η : ℝ)
    {x : Space (a + 2)} {θ : ℝ} (hθ : 0 < θ) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
    let Rn := D.normalizedData hN
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let u := (L.coordinate x).2
    let τ := baseline p + θ
    x ∈ preparedClockRegion L (F.partition.cell cell.val) →
    0 < baseline p →
    (T.coordinate x).1 = τ →
    (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0 →
    (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0 →
    ∀ {S0 : Set (Space (F.prepared cell.val).argumentCount)} {ε0 δ0 : ℝ}
      (room : CoefficientKernelRoom
        (F.signedNormalizedProjection_units cell.val b E)
        (scaledCoefficientCorrectionData (max M q) q r)
        (preparedExponentClockPower (F.signedNormalizedProjection cell.val b) r : ℝ)
        (fun k => ((F.signedNormalizedProjection cell.val b).argumentExponent k : ℝ))
        (preparedMixedClockPower (F.signedNormalizedProjection cell.val b) r)
        (coefficientContactStateWeight (max M q) q r) S0 ε0 δ0)
      (k : Fin room.count)
      (y : Space (F.prepared cell.val).argumentCount)
      (X : Space (1 + ((Finset.univ.erase r).card +
        (Finset.univ.erase (0 : Fin (q + 1))).card))),
      y = preparedCoefficientContactBaseline Rn N baseline p →
      X = (preparedCoefficientContactProfiles Rn N r baseline).value p θ u →
      y ∈ S0 →
      (contactClockPiece T hbaseline η).scalar p (θ, u) =
        (preparedCoefficientAmplitude Rn N r p *
            Real.rpow (baseline p) ((preparedCoefficientClockPower Rn N r : ℝ) - 1)) *
          θ * u ^ (r.val : ℤ) *
          room.normalization y * (room.kernels k).value y X 0 := by
  intro L Rn N T p u τ hx hbase hclock hlead hden S0 ε0 δ0 room k y X hy0 hX hy
  let power : ℝ := (preparedExponentClockPower (F.signedNormalizedProjection cell.val b) r : ℝ)
  let exponents : Fin (F.prepared cell.val).argumentCount → ℝ :=
    fun j => ((F.signedNormalizedProjection cell.val b).argumentExponent j : ℝ)
  let clock := preparedMixedClockPower (F.signedNormalizedProjection cell.val b) r
  have hp : power = (preparedCoefficientClockPower Rn N r : ℝ) :=
    congrArg Rat.cast
      (F.actual_signed_coefficientClockPower_eq hsub hcoord hscalar η₀ b D hN cell.val r).symm
  have he : ∀ j, (N.argumentExponent j : ℝ) = exponents j :=
    fun j => congrArg Rat.cast
      (F.actualSignedNormalizedProjection_argumentExponent_eq hsub hcoord hscalar η₀ b D hN cell.val j)
  have hc : ∀ j, ((preparedCoefficientMixedProfiles Rn N r).clockPower j : ℝ) = clock j :=
    fun j => (preparedCoefficientMixedProfiles_clockPower_cast Rn N r j).trans
      (F.actual_signed_mixedClockPower_eq hsub hcoord hscalar η₀ b D hN cell.val r j)
  have hfield := precut_contact_scalar_of_index_reg F hsub hcoord hscalar η₀ b D hN cell E r baseline
    hbaseline η hθ hx hbase hclock hlead hden power exponents clock hp he hc
  have hre := precut_kernel_abstract_contact_re F hsub hcoord hscalar η₀ b D hN cell.val E r room
    power exponents clock rfl (fun _j => rfl) (fun _j => rfl) k y hy X
  have hzin : preparedCoefficientContactInput Rn N r baseline p θ u = Fin.append y X := by
    change Fin.append (preparedCoefficientContactBaseline Rn N baseline p)
        ((preparedCoefficientContactProfiles Rn N r baseline).value p θ u) =
      Fin.append y X
    exact congr (congrArg Fin.append hy0.symm) hX.symm
  have hcontactEq := congrArg
    (fun z => (coefficientContactFunction
      (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN cell.val E)
      (scaledCoefficientCorrectionData (max M q) q r) power exponents clock (complexify z)).re)
    hzin
  have hjoined := hfield.trans (congrArg
    (fun w => (preparedCoefficientAmplitude Rn N r p *
        Real.rpow (baseline p) (power - 1)) * θ * u ^ (r.val : ℤ) * w)
    (hcontactEq.trans hre))
  have hpow : Real.rpow (baseline p) (power - 1) =
      Real.rpow (baseline p) ((preparedCoefficientClockPower Rn N r : ℝ) - 1) :=
    congrArg (fun t => Real.rpow (baseline p) (t - 1)) hp
  have hscaled := congrArg
    (fun t => (preparedCoefficientAmplitude Rn N r p * t) * θ * u ^ (r.val : ℤ) *
      (room.normalization y * (room.kernels k).value y X 0)) hpow
  exact (hjoined.trans hscaled).trans (by ring)

end Hilbert16.ScalarSubdivision
