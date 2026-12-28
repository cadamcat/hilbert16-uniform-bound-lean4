import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.AnnulusRoomSubdivision
import Hilbert16.RegularSubdivision.Box.PrecutCoefficientAnnuli
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientAmplitude
import Hilbert16.ScalarSubdivision.CoefficientContactFields
import Hilbert16.ScalarSubdivision.CoefficientIndexWeights
import Hilbert16.ScalarSubdivision.CoefficientMonomialIdentity
import Hilbert16.ScalarSubdivision.CoefficientProfileBounds
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.ContactProfileRegularity
import Hilbert16.ScalarSubdivision.ContactProfileSmallness
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.JointSignedCriticalPreparation
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedSignedPreparationData
import Hilbert16.ScalarSubdivision.PrecutKernelTransport
import Hilbert16.ScalarSubdivision.PrecutOuterAnalyticChoices
import Hilbert16.ScalarSubdivision.PrecutProfileComparison
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactInput
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScalarFactorPullback
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
import Hilbert16.ScalarSubdivision.StateIndependentFactor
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

/-- A contact kernel fixed on the actual exponents gives annulus pieces on
every later small contact chart. The kernel is pulled back along the contact
baseline. Source: 09-subdivision.tex:130–146,243–261,467–477. -/
theorem precut_kernel_annulus_subdivision_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
    (baseline : Space a → ℝ)
    (hbaseline : GloballySubanalyticOn (parameterBase (F.partition.cell cell.val)) baseline)
    {η : ℝ} (hη : 0 < η) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
    let Rn := D.normalizedData hN
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    ∀ {S0 : Set (Space N.argumentCount)} {ε δ : ℝ}
      (room : CoefficientKernelRoom
        (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN cell.val E)
        (scaledCoefficientCorrectionData (max M q) q r)
        (preparedCoefficientClockPower Rn N r : ℝ)
        (fun k => (N.argumentExponent k : ℝ))
        (fun k => ((preparedCoefficientMixedProfiles Rn N r).clockPower k : ℝ))
        (coefficientContactStateWeight (max M q) q r) S0 ε δ)
      (S : ScalarIdentityPiece A),
      let Ck := contactClockPiece T hbaseline η
      S.region ⊆ Ck.region →
      S.coordinate = Ck.coordinate →
      S.scalar = Ck.scalar →
      (∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0) →
      (∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0) →
      (∀ x ∈ S.region, preparedCoefficientContactBaseline Rn N baseline
        (fun j => x (Fin.castAdd 2 j)) ∈ S0) →
      (∀ x ∈ S.region, ‖(preparedCoefficientContactProfiles Rn N r baseline).value
        (fun j => x (Fin.castAdd 2 j)) (S.coordinate x).1 (S.coordinate x).2‖ < δ) →
      ∃ G : ScalarPieceSubdivision S, ∀ k, RegAnn (G.piece k) ε := by
  intro L Rn N T S0 ε δ room S Ck hreg hpiece hscale hlead hden hbase hprof
  let ordinary := preparedCoefficientContactBaseline Rn N baseline
  let X := preparedCoefficientContactProfiles Rn N r baseline
  have hcount :
      1 + ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card) =
        X.count := rfl
  let factors : Fin room.count → ScalarFactor a X.count :=
    fun k => hcount ▸ parameterPullbackFactor (room.kernels k) ordinary
  have hcoordinates (x : Space (a + 2)) : S.coordinate x =
      ((T.coordinate x).1 - baseline (fun j => x (Fin.castAdd 2 j)), (T.coordinate x).2) := by
    rw [hpiece]
    change (1 * ((T.coordinate x).1 - baseline (fun j => x (Fin.castAdd 2 j))),
      (T.coordinate x).2) = _
    simp only [one_mul]
  have hgeometry (x : Space (a + 2)) (hx : x ∈ S.region) :
      x ∈ T.region ∧
      0 < baseline (fun j => x (Fin.castAdd 2 j)) ∧
      baseline (fun j => x (Fin.castAdd 2 j)) < (T.coordinate x).1 ∧
      ((T.coordinate x).1 - baseline (fun j => x (Fin.castAdd 2 j))) /
        baseline (fun j => x (Fin.castAdd 2 j)) < η := by
    have hm := hreg hx
    change x ∈ T.region ∧ _ ∧ _ ∧ _ at hm
    have ht : 0 < baseline (fun j => x (Fin.castAdd 2 j)) := by
      by_contra h
      have hle := le_of_not_gt h
      have hprod := mul_nonpos_of_nonneg_of_nonpos hη.le hle
      nlinarith [hm.2.2.1, hm.2.2.2]
    refine ⟨hm.1, ht, hm.2.2.1, (div_lt_iff₀ ht).mpr ?_⟩
    nlinarith [hm.2.2.2]
  have hparameter : ∀ x ∈ S.region,
      (fun j => x (Fin.castAdd 2 j)) ∈ parameterBase (F.partition.cell cell.val) := by
    intro x hx
    exact (hreg hx).2.1
  have hbaseline' := scalarParameterFunction_definable S hbaseline hparameter
  have hnonneg := fun x hx => (hgeometry x hx).2.1.le
  have hordinary (k) : GloballySubanalyticOn S.region
      (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k) :=
    globallySubanalyticOn_mul
      (scalarParameterFunction_definable S (N.argumentDefinable k) hparameter)
      (globallySubanalyticOn_rpow_rat hbaseline' hnonneg (N.argumentExponent k))
  have hmixed (k : Fin (preparedCoefficientMixedProfiles Rn N r).count) :
      GloballySubanalyticOn (parameterBase (F.partition.cell cell.val))
        ((preparedCoefficientMixedProfiles Rn N r).coefficient k) := by
    dsimp only [preparedCoefficientMixedProfiles, appendScalarProfiles,
      preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles,
      numeratorProfiles] at k ⊢
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp only [Fin.append_left, Fin.append_right]
    · exact globallySubanalyticOn_div (N.coefficientDefinable _) (N.coefficientDefinable _)
    · exact globallySubanalyticOn_div (N.coefficientDefinable _) (N.coefficientDefinable _)
  have hcoeff (k) : GloballySubanalyticOn S.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))) :=
    contactProfiles_coefficient_definable (preparedCoefficientMixedProfiles Rn N r) baseline
      (preparedCoefficientMixedProfiles_state_ne Rn N r) _
      (fun k => scalarParameterFunction_definable S (hmixed k) hparameter) hbaseline' hnonneg k
  have hstate : ∀ x ∈ S.region, 0 < (S.coordinate x).2 := by
    intro x hx
    rw [hcoordinates, preparedClockPiece_state_eq_reg]
    exact (signedNearCenterPiece_state_bounds Q C.center η₀ (stateSign_sign b)
      ((hgeometry x hx).1).1).1
  let amplitude := fun p => preparedCoefficientAmplitude Rn N r p *
    Real.rpow (baseline p) ((preparedCoefficientClockPower Rn N r : ℝ) - 1) *
    room.normalization (ordinary p)
  apply exists_annulusRoom_subdivision_reg S ε ordinary X hstate hordinary hcoeff factors
    (fun k => ?_) amplitude (1 : ℚ) (r.val : ℤ) (fun _ => one_ne_zero)
    (fun x hx => ?_) (fun k p => ?_) (fun k p Y z => ?_) (fun k x hx => ?_) (fun x hx => ?_)
  · obtain ⟨B, center, radius, hradius, hroom, hk⟩ := room.kernel_form k
    refine ⟨B, center, radius, hradius, hroom, ?_⟩
    change parameterPullbackFactor (room.kernels k) ordinary =
      stateIndependentFactor B ordinary center radius hradius hroom
    rw [hk, parameterPullbackFactor_stateIndependent]
    rfl
  · let p : Space a := fun j => x (Fin.castAdd 2 j)
    have hpos : 0 < Real.rpow (baseline p)
        ((preparedCoefficientClockPower Rn N r : ℝ) - 1) := by
      rw [Real.rpow_eq_pow]
      exact Real.rpow_pos_of_pos (hgeometry x hx).2.1 _
    have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
      simpa only [T, preparedClockPiece_region_eq_reg] using (hgeometry x hx).1
    exact mul_ne_zero (mul_ne_zero
      (preparedCoefficientAmplitude_nonzero Rn N r hmem (hlead x hx) (hden x hx))
      (ne_of_gt hpos)) (room.normalization_ne _ (hbase x hx))
  · change (parameterPullbackFactor (room.kernels k) ordinary).value p 0 0 = 1
    exact room.value_one k (ordinary p)
  · change (parameterPullbackFactor (room.kernels k) ordinary).value p Y z =
      (parameterPullbackFactor (room.kernels k) ordinary).value p Y 0
    exact room.value_state k (ordinary p) Y z
  · let p : Space a := fun j => x (Fin.castAdd 2 j)
    let θc : ℝ := (T.coordinate x).1 - baseline p
    let u : ℝ := (L.coordinate x).2
    have hθc : 0 < θc := sub_pos.mpr (hgeometry x hx).2.2.1
    have hclock : (T.coordinate x).1 = baseline p + θc := by dsimp only [θc]; ring
    have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
      simpa only [T, preparedClockPiece_region_eq_reg] using (hgeometry x hx).1
    have hcontact := precut_kernel_contact_scalar_reg F hsub hcoord hscalar η₀ b D hN cell E r
      baseline hbaseline η hθc hmem (hgeometry x hx).2.1 hclock (hlead x hx) (hden x hx)
      room k (hbase x hx)
    have hpair : S.coordinate x = (θc, u) := by
      refine Prod.ext ?_ ?_
      · simpa only [θc] using congrArg Prod.fst (hcoordinates x)
      · rw [hcoordinates, preparedClockPiece_state_eq_reg]
    have hvalue :
        (room.kernels k).value (ordinary p) (X.value p θc u) 0 =
          (factors k).value p (X.value p θc u) 0 := rfl
    rw [hpair, hscale]
    simp only [Rat.cast_one, Real.rpow_eq_pow, Real.rpow_one]
    change Ck.scalar p (θc, u) = _
    rw [hcontact, hvalue]
    dsimp only [amplitude]
    ring
  · let p := fun j => x (Fin.castAdd 2 j)
    let Y := X.value p (S.coordinate x).1 (S.coordinate x).2
    have hs := room.small (ordinary p) (hbase x hx) Y (hprof x hx)
    refine And.intro hs.1 (And.intro hs.2.1 (fun k => ?_))
    have hk := hs.2.2 k
    have hweights := precut_contact_stateWeight_reg F hsub hcoord hscalar η₀ b D hN cell r baseline
    have hsum :
        ∑ j, coefficientContactStateWeight (max M q) q r j * Y j *
            fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1) =
          ∑ j, (X.statePower j : ℝ) * Y j *
            fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1) :=
      Finset.sum_congr rfl fun j _ =>
        congrArg (fun w => w * Y j *
          fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1)) (hweights j)
    exact hsum ▸ hk

/-- Mixed ratios below a tolerance fixed by the contact profile exponents
make the contact tuple small enough for the kernel annulus.
Source: 09-subdivision.tex:127–146,467–477. -/
theorem precut_kernel_annulus_of_mixed_bounds_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
    (baseline : Space a → ℝ)
    (hbaseline : GloballySubanalyticOn (parameterBase (F.partition.cell cell.val)) baseline)
    {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ) (hηδ : η ≤ δ) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
    let Rn := D.normalizedData hN
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    ∃ μ : ℝ, 0 < μ ∧
      ∀ {S0 : Set (Space N.argumentCount)} {ε : ℝ}
        (room : CoefficientKernelRoom
          (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN cell.val E)
          (scaledCoefficientCorrectionData (max M q) q r)
          (preparedCoefficientClockPower Rn N r : ℝ)
          (fun k => (N.argumentExponent k : ℝ))
          (fun k => ((preparedCoefficientMixedProfiles Rn N r).clockPower k : ℝ))
          (coefficientContactStateWeight (max M q) q r) S0 ε δ)
        (S : ScalarIdentityPiece A),
        let Ck := contactClockPiece T hbaseline η
        S.region ⊆ Ck.region →
        S.coordinate = Ck.coordinate →
        S.scalar = Ck.scalar →
        (∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0) →
        (∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0) →
        (∀ x ∈ S.region, preparedCoefficientContactBaseline Rn N baseline
          (fun j => x (Fin.castAdd 2 j)) ∈ S0) →
        (∀ x ∈ S.region, ∀ j,
          |(preparedCoefficientMixedProfiles Rn N r).value
            (fun i => x (Fin.castAdd 2 i)) (T.coordinate x).1 (T.coordinate x).2 j| < μ) →
        ∃ G : ScalarPieceSubdivision S, ∀ k, RegAnn (G.piece k) ε := by
  intro L Rn N T
  obtain ⟨μ, hμ, hcut⟩ :=
    contactProfiles_uniform_small (preparedCoefficientMixedProfiles Rn N r) hδ
  refine ⟨μ, hμ, ?_⟩
  intro S0 ε room S Ck hreg hpiece hscale hlead hden hbase hmixed
  apply precut_kernel_annulus_subdivision_reg F hsub hcoord hscalar η₀ b D hN cell E r baseline
    hbaseline hη room S hreg hpiece hscale hlead hden hbase
  intro x hx
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let θc : ℝ := (T.coordinate x).1 - baseline p
  let u : ℝ := (T.coordinate x).2
  have hcoordinates : S.coordinate x = (θc, u) := by
    rw [hpiece]
    change (1 * ((T.coordinate x).1 - baseline p), (T.coordinate x).2) = _
    simp only [one_mul, θc, u]
  have hm := hreg hx
  change x ∈ T.region ∧ _ ∧ _ ∧ _ at hm
  have hbasepos : 0 < baseline p := by
    by_contra h
    have hle := le_of_not_gt h
    have hprod := mul_nonpos_of_nonneg_of_nonpos hη.le hle
    nlinarith [hm.2.2.1, hm.2.2.2]
  have hθc : 0 < θc := sub_pos.mpr hm.2.2.1
  have hdiv : θc / baseline p < η := (div_lt_iff₀ hbasepos).mpr (by nlinarith [hm.2.2.2])
  have hnorm := hcut baseline (preparedCoefficientMixedProfiles_state_ne Rn N r) p θc
    hbasepos hθc (le_of_lt (lt_of_lt_of_le hdiv hη1)) (lt_of_lt_of_le hdiv hηδ) u
    (fun j => by
      have hclock : baseline p + θc = (T.coordinate x).1 := by dsimp only [θc]; ring
      simpa only [hclock, u] using hmixed x hx j)
  rw [hcoordinates]
  simp only [preparedCoefficientContactProfiles]
  exact hnorm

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

/-- A contact kernel fixed on the signed exponents gives annulus pieces on
every later small contact chart. The baseline is read in the prepared
argument space. Source: 09-subdivision.tex:130–146,243–261,467–477. -/
theorem precut_signed_kernel_annulus_subdivision_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
    (baseline : Space a → ℝ)
    (hbaseline : GloballySubanalyticOn (parameterBase (F.partition.cell cell.val)) baseline)
    {η : ℝ} (hη : 0 < η) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
    let Rn := D.normalizedData hN
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    ∀ {S0 : Set (Space (F.prepared cell.val).argumentCount)} {ε δ : ℝ}
      (room : CoefficientKernelRoom
        (F.signedNormalizedProjection_units cell.val b E)
        (scaledCoefficientCorrectionData (max M q) q r)
        (preparedExponentClockPower (F.signedNormalizedProjection cell.val b) r : ℝ)
        (fun k => ((F.signedNormalizedProjection cell.val b).argumentExponent k : ℝ))
        (preparedMixedClockPower (F.signedNormalizedProjection cell.val b) r)
        (coefficientContactStateWeight (max M q) q r) S0 ε δ)
      (S : ScalarIdentityPiece A),
      let Ck := contactClockPiece T hbaseline η
      S.region ⊆ Ck.region →
      S.coordinate = Ck.coordinate →
      S.scalar = Ck.scalar →
      (∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0) →
      (∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0) →
      (∀ x ∈ S.region, preparedCoefficientContactBaseline Rn N baseline
        (fun j => x (Fin.castAdd 2 j)) ∈ S0) →
      (∀ x ∈ S.region, ‖(preparedCoefficientContactProfiles Rn N r baseline).value
        (fun j => x (Fin.castAdd 2 j)) (S.coordinate x).1 (S.coordinate x).2‖ < δ) →
      ∃ G : ScalarPieceSubdivision S, ∀ k, RegAnn (G.piece k) ε := by
  intro L Rn N T S0 ε δ room S Ck hreg hpiece hscale hlead hden hbase hprof
  let ordinary : Space a → Space (F.prepared cell.val).argumentCount :=
    preparedCoefficientContactBaseline Rn N baseline
  let X := preparedCoefficientContactProfiles Rn N r baseline
  have hcount :
      1 + ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card) =
        X.count := rfl
  let factors : Fin room.count → ScalarFactor a X.count :=
    fun k => hcount ▸ parameterPullbackFactor (room.kernels k) ordinary
  have hcoordinates (x : Space (a + 2)) : S.coordinate x =
      ((T.coordinate x).1 - baseline (fun j => x (Fin.castAdd 2 j)), (T.coordinate x).2) := by
    rw [hpiece]
    change (1 * ((T.coordinate x).1 - baseline (fun j => x (Fin.castAdd 2 j))),
      (T.coordinate x).2) = _
    simp only [one_mul]
  have hgeometry (x : Space (a + 2)) (hx : x ∈ S.region) :
      x ∈ T.region ∧
      0 < baseline (fun j => x (Fin.castAdd 2 j)) ∧
      baseline (fun j => x (Fin.castAdd 2 j)) < (T.coordinate x).1 ∧
      ((T.coordinate x).1 - baseline (fun j => x (Fin.castAdd 2 j))) /
        baseline (fun j => x (Fin.castAdd 2 j)) < η := by
    have hm := hreg hx
    change x ∈ T.region ∧ _ ∧ _ ∧ _ at hm
    have ht : 0 < baseline (fun j => x (Fin.castAdd 2 j)) := by
      by_contra h
      have hle := le_of_not_gt h
      have hprod := mul_nonpos_of_nonneg_of_nonpos hη.le hle
      nlinarith [hm.2.2.1, hm.2.2.2]
    refine ⟨hm.1, ht, hm.2.2.1, (div_lt_iff₀ ht).mpr ?_⟩
    nlinarith [hm.2.2.2]
  have hparameter : ∀ x ∈ S.region,
      (fun j => x (Fin.castAdd 2 j)) ∈ parameterBase (F.partition.cell cell.val) := by
    intro x hx
    exact (hreg hx).2.1
  have hbaseline' := scalarParameterFunction_definable S hbaseline hparameter
  have hnonneg := fun x hx => (hgeometry x hx).2.1.le
  have hordinary (k) : GloballySubanalyticOn S.region
      (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k) :=
    globallySubanalyticOn_mul
      (scalarParameterFunction_definable S (N.argumentDefinable k) hparameter)
      (globallySubanalyticOn_rpow_rat hbaseline' hnonneg (N.argumentExponent k))
  have hmixed (k : Fin (preparedCoefficientMixedProfiles Rn N r).count) :
      GloballySubanalyticOn (parameterBase (F.partition.cell cell.val))
        ((preparedCoefficientMixedProfiles Rn N r).coefficient k) := by
    dsimp only [preparedCoefficientMixedProfiles, appendScalarProfiles,
      preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles,
      numeratorProfiles] at k ⊢
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp only [Fin.append_left, Fin.append_right]
    · exact globallySubanalyticOn_div (N.coefficientDefinable _) (N.coefficientDefinable _)
    · exact globallySubanalyticOn_div (N.coefficientDefinable _) (N.coefficientDefinable _)
  have hcoeff (k) : GloballySubanalyticOn S.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))) :=
    contactProfiles_coefficient_definable (preparedCoefficientMixedProfiles Rn N r) baseline
      (preparedCoefficientMixedProfiles_state_ne Rn N r) _
      (fun k => scalarParameterFunction_definable S (hmixed k) hparameter) hbaseline' hnonneg k
  have hstate : ∀ x ∈ S.region, 0 < (S.coordinate x).2 := by
    intro x hx
    rw [hcoordinates, preparedClockPiece_state_eq_reg]
    exact (signedNearCenterPiece_state_bounds Q C.center η₀ (stateSign_sign b)
      ((hgeometry x hx).1).1).1
  let amplitude := fun p => preparedCoefficientAmplitude Rn N r p *
    Real.rpow (baseline p) ((preparedCoefficientClockPower Rn N r : ℝ) - 1) *
    room.normalization (ordinary p)
  apply exists_annulusRoom_subdivision_reg S ε ordinary X hstate hordinary hcoeff factors
    (fun k => ?_) amplitude (1 : ℚ) (r.val : ℤ) (fun _ => one_ne_zero)
    (fun x hx => ?_) (fun k p => ?_) (fun k p Y z => ?_) (fun k x hx => ?_) (fun x hx => ?_)
  · obtain ⟨B, center, radius, hradius, hroom, hk⟩ := room.kernel_form k
    refine ⟨B, center, radius, hradius, hroom, ?_⟩
    change parameterPullbackFactor (room.kernels k) ordinary =
      stateIndependentFactor B ordinary center radius hradius hroom
    exact (congrArg (fun f => parameterPullbackFactor f ordinary) hk).trans
      (parameterPullbackFactor_id B center radius hradius hroom ordinary)
  · let p : Space a := fun j => x (Fin.castAdd 2 j)
    have hpos : 0 < Real.rpow (baseline p)
        ((preparedCoefficientClockPower Rn N r : ℝ) - 1) := by
      rw [Real.rpow_eq_pow]
      exact Real.rpow_pos_of_pos (hgeometry x hx).2.1 _
    have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
      simpa only [T, preparedClockPiece_region_eq_reg] using (hgeometry x hx).1
    exact mul_ne_zero (mul_ne_zero
      (preparedCoefficientAmplitude_nonzero Rn N r hmem (hlead x hx) (hden x hx))
      (ne_of_gt hpos)) (room.normalization_ne _ (hbase x hx))
  · change (parameterPullbackFactor (room.kernels k) ordinary).value p 0 0 = 1
    exact room.value_one k (ordinary p)
  · change (parameterPullbackFactor (room.kernels k) ordinary).value p Y z =
      (parameterPullbackFactor (room.kernels k) ordinary).value p Y 0
    exact room.value_state k (ordinary p) Y z
  · let p : Space a := fun j => x (Fin.castAdd 2 j)
    let θc : ℝ := (T.coordinate x).1 - baseline p
    let u : ℝ := (L.coordinate x).2
    have hθc : 0 < θc := sub_pos.mpr (hgeometry x hx).2.2.1
    have hclock : (T.coordinate x).1 = baseline p + θc := by dsimp only [θc]; ring
    have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
      simpa only [T, preparedClockPiece_region_eq_reg] using (hgeometry x hx).1
    have hcontact := precut_signed_kernel_contact_scalar_reg F hsub hcoord hscalar η₀ b D hN cell E r
      baseline hbaseline η hθc hmem (hgeometry x hx).2.1 hclock (hlead x hx) (hden x hx)
      room k (ordinary p) (X.value p θc u) rfl rfl (hbase x hx)
    have hpair : S.coordinate x = (θc, u) := by
      refine Prod.ext ?_ ?_
      · simpa only [θc] using congrArg Prod.fst (hcoordinates x)
      · rw [hcoordinates, preparedClockPiece_state_eq_reg]
    have hvalue :
        (room.kernels k).value (ordinary p) (X.value p θc u) 0 =
          (factors k).value p (X.value p θc u) 0 := rfl
    rw [hpair, hscale]
    simp only [Rat.cast_one, Real.rpow_eq_pow, Real.rpow_one]
    change Ck.scalar p (θc, u) = _
    dsimp only [amplitude]
    exact (hcontact.trans (congrArg
      (fun v =>
        (preparedCoefficientAmplitude Rn N r p *
            Real.rpow (baseline p) ((preparedCoefficientClockPower Rn N r : ℝ) - 1)) *
          θc * u ^ (r.val : ℤ) * room.normalization (ordinary p) * v) hvalue)).trans
      (by ring)
  · let p := fun j => x (Fin.castAdd 2 j)
    let Y := X.value p (S.coordinate x).1 (S.coordinate x).2
    have hs := room.small (ordinary p) (hbase x hx) Y (hprof x hx)
    refine And.intro hs.1 (And.intro hs.2.1 (fun k => ?_))
    have hk := hs.2.2 k
    have hweights := precut_contact_stateWeight_reg F hsub hcoord hscalar η₀ b D hN cell r baseline
    have hsum :
        ∑ j, coefficientContactStateWeight (max M q) q r j * Y j *
            fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1) =
          ∑ j, (X.statePower j : ℝ) * Y j *
            fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1) :=
      Finset.sum_congr rfl fun j _ =>
        congrArg (fun w => w * Y j *
          fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1)) (hweights j)
    exact hsum ▸ hk

/-- Mixed ratios below a tolerance fixed before displacement make the later
contact tuple small enough for the signed kernel annulus.
Source: 09-subdivision.tex:127–146,467–477. -/
theorem precut_signed_kernel_annulus_of_mixed_bounds_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
    (baseline : Space a → ℝ)
    (hbaseline : GloballySubanalyticOn (parameterBase (F.partition.cell cell.val)) baseline)
    {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ) (hηδ : η ≤ δ) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
    let Rn := D.normalizedData hN
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    ∃ μ : ℝ, 0 < μ ∧
      ∀ {S0 : Set (Space (F.prepared cell.val).argumentCount)} {ε : ℝ}
        (room : CoefficientKernelRoom
          (F.signedNormalizedProjection_units cell.val b E)
          (scaledCoefficientCorrectionData (max M q) q r)
          (preparedExponentClockPower (F.signedNormalizedProjection cell.val b) r : ℝ)
          (fun k => ((F.signedNormalizedProjection cell.val b).argumentExponent k : ℝ))
          (preparedMixedClockPower (F.signedNormalizedProjection cell.val b) r)
          (coefficientContactStateWeight (max M q) q r) S0 ε δ)
        (S : ScalarIdentityPiece A),
        let Ck := contactClockPiece T hbaseline η
        S.region ⊆ Ck.region →
        S.coordinate = Ck.coordinate →
        S.scalar = Ck.scalar →
        (∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0) →
        (∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0) →
        (∀ x ∈ S.region, preparedCoefficientContactBaseline Rn N baseline
          (fun j => x (Fin.castAdd 2 j)) ∈ S0) →
        (∀ x ∈ S.region, ∀ j,
          |(preparedCoefficientMixedProfiles Rn N r).value
            (fun i => x (Fin.castAdd 2 i)) (T.coordinate x).1 (T.coordinate x).2 j| < μ) →
        ∃ G : ScalarPieceSubdivision S, ∀ k, RegAnn (G.piece k) ε := by
  intro L Rn N T
  obtain ⟨μ, hμ, hcut⟩ :=
    contactProfiles_uniform_small (preparedCoefficientMixedProfiles Rn N r) hδ
  refine ⟨μ, hμ, ?_⟩
  intro S0 ε room S Ck hreg hpiece hscale hlead hden hbase hmixed
  apply precut_signed_kernel_annulus_subdivision_reg F hsub hcoord hscalar η₀ b D hN cell E r baseline
    hbaseline hη room S hreg hpiece hscale hlead hden hbase
  intro x hx
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let θc : ℝ := (T.coordinate x).1 - baseline p
  let u : ℝ := (T.coordinate x).2
  have hcoordinates : S.coordinate x = (θc, u) := by
    rw [hpiece]
    change (1 * ((T.coordinate x).1 - baseline p), (T.coordinate x).2) = _
    simp only [one_mul, θc, u]
  have hm := hreg hx
  change x ∈ T.region ∧ _ ∧ _ ∧ _ at hm
  have hbasepos : 0 < baseline p := by
    by_contra h
    have hle := le_of_not_gt h
    have hprod := mul_nonpos_of_nonneg_of_nonpos hη.le hle
    nlinarith [hm.2.2.1, hm.2.2.2]
  have hθc : 0 < θc := sub_pos.mpr hm.2.2.1
  have hdiv : θc / baseline p < η := (div_lt_iff₀ hbasepos).mpr (by nlinarith [hm.2.2.2])
  have hnorm := hcut baseline (preparedCoefficientMixedProfiles_state_ne Rn N r) p θc
    hbasepos hθc (le_of_lt (lt_of_lt_of_le hdiv hη1)) (lt_of_lt_of_le hdiv hηδ) u
    (fun j => by
      have hclock : baseline p + θc = (T.coordinate x).1 := by dsimp only [θc]; ring
      simpa only [hclock, u] using hmixed x hx j)
  rw [hcoordinates]
  simp only [preparedCoefficientContactProfiles]
  exact hnorm

/-- Mixed coefficient ratios below the cell tolerance make later contact
profiles small enough for the signed kernel annulus.
Source: 09-subdivision.tex:243–261,433–477. -/
theorem precut_signed_kernel_annulus_of_mixed_ratios_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
    (baseline : Space a → ℝ)
    (hbaseline : GloballySubanalyticOn (parameterBase (F.partition.cell cell.val)) baseline)
    {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ) (hηδ : η ≤ δ) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
    let Rn := D.normalizedData hN
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    ∃ μ : ℝ, 0 < μ ∧
      ∀ {S0 : Set (Space (F.prepared cell.val).argumentCount)} {ε : ℝ}
        (room : CoefficientKernelRoom
          (F.signedNormalizedProjection_units cell.val b E)
          (scaledCoefficientCorrectionData (max M q) q r)
          (preparedExponentClockPower (F.signedNormalizedProjection cell.val b) r : ℝ)
          (fun k => ((F.signedNormalizedProjection cell.val b).argumentExponent k : ℝ))
          (preparedMixedClockPower (F.signedNormalizedProjection cell.val b) r)
          (coefficientContactStateWeight (max M q) q r) S0 ε δ)
        (S : ScalarIdentityPiece A),
        let Ck := contactClockPiece T hbaseline η
        S.region ⊆ Ck.region →
        S.coordinate = Ck.coordinate →
        S.scalar = Ck.scalar →
        (∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0) →
        (∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0) →
        (∀ x ∈ S.region, preparedCoefficientContactBaseline Rn N baseline
          (fun j => x (Fin.castAdd 2 j)) ∈ S0) →
        (∀ x ∈ S.region, ∀ k,
          |actualCoefficientMixedRatios Rn r x k| < μ) →
        ∃ G : ScalarPieceSubdivision S, ∀ k, RegAnn (G.piece k) ε := by
  intro L Rn N T
  obtain ⟨μAnn, hμAnn, hann⟩ :=
    precut_signed_kernel_annulus_of_mixed_bounds_reg F hsub hcoord hscalar η₀ b D hN
      cell E r baseline hbaseline hη hη1 hδ hηδ
  obtain ⟨μ, hμ, hprofile⟩ := F.exists_precut_mixed_profile_tolerance cell hμAnn
  refine ⟨μ, hμ, ?_⟩
  intro S0 ε0 room S Ck hreg hpiece hscale hlead hden hbase hratios
  apply hann room S hreg hpiece hscale hlead hden hbase
  intro x hx j
  have hm := hreg hx
  change x ∈ T.region ∧ _ ∧ _ ∧ _ at hm
  have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
    simpa only [T, preparedClockPiece_region_eq_reg] using hm.1
  simpa only [preparedClockPiece_state_eq_reg] using
    hprofile hsub hcoord hscalar η₀ b D hN r x hmem (hratios x hx) j

#print axioms precut_kernel_annulus_subdivision_reg
#print axioms precut_kernel_annulus_of_mixed_bounds_reg
#print axioms precut_contact_scalar_of_index_reg
#print axioms precut_signed_kernel_contact_scalar_reg
#print axioms precut_signed_kernel_annulus_subdivision_reg
#print axioms precut_signed_kernel_annulus_of_mixed_bounds_reg
#print axioms precut_signed_kernel_annulus_of_mixed_ratios_reg

end Hilbert16.ScalarSubdivision
