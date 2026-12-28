import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.PrecutKernelAnnuli
import Hilbert16.RegularSubdivision.Box.PrecutOuterGeometry
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientIndexWeights
import Hilbert16.ScalarSubdivision.CoefficientProfileBounds
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.JointSignedCriticalPreparation
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedSignedPreparationData
import Hilbert16.ScalarSubdivision.PrecutDenominatorBounds
import Hilbert16.ScalarSubdivision.PrecutOuterAnalyticChoices
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactInput
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
/-! # Signed contact annuli from outer monomial ratios -/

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

/-- Outer coefficient bounds on the original signed-near disk make every
later contact chart an annulus for the signed kernel. The ratio tolerance
is fixed by that kernel before the disk is read.
Source: 09-subdivision.tex:433–477,540–571. -/
theorem precut_signed_kernel_annulus_of_outer_ratios_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1)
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
        {ρ' : ℝ}
        (D' : RationalDiskData (R.signedNear C.center η₀ (stateSign_sign b)) ρ')
        (hN' : ∀ x ∈ (signedNearCenterPiece P C.center η₀ (stateSign_sign b)).region,
          (R.signedNear C.center η₀ (stateSign_sign b)).numerator
            (clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign b)) x) ≠ 0)
        (S : ScalarIdentityPiece A),
        let Ck := contactClockPiece T hbaseline η
        S.region ⊆ Ck.region →
        S.coordinate = Ck.coordinate →
        S.scalar = Ck.scalar →
        (∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0) →
        (∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0) →
        (∀ x ∈ S.region, preparedCoefficientContactBaseline Rn N baseline
          (fun j => x (Fin.castAdd 2 j)) ∈ S0) →
        (∀ x ∈ S.region, ∀ k, k ≠ n + 1 →
          |((D'.normalizedData hN').numerator
              (clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign b)) x)).coeff k /
            ((D'.normalizedData hN').numerator
              (clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign b)) x)).coeff
                (n + 1)| *
            ((signedNearCenterPiece P C.center η₀ (stateSign_sign b)).coordinate x).2 ^ k /
              ((signedNearCenterPiece P C.center η₀ (stateSign_sign b)).coordinate x).2 ^
                (n + 1) < μ) →
        (∀ x ∈ S.region, ∀ k, 0 < k → k ≤ q →
          |((D'.normalizedData hN').denominator
              (clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign b)) x)).coeff k| *
            ((signedNearCenterPiece P C.center η₀ (stateSign_sign b)).coordinate x).2 ^ k < μ) →
        ∃ G : ScalarPieceSubdivision S, ∀ k, RegAnn (G.piece k) ε := by
  intro L Rn N T
  obtain ⟨μ, hμ, hann⟩ :=
    precut_signed_kernel_annulus_of_mixed_ratios_reg F hsub hcoord hscalar η₀ b D hN
      cell E r baseline hbaseline hη hη1 hδ hηδ
  refine ⟨μ, hμ, ?_⟩
  intro S0 ε0 room ρ' D' hN' S Ck hreg hpiece hscale hlead hden hbase hnum hcoeff
  apply hann room S hreg hpiece hscale hlead hden hbase
  intro x hx k
  have hm := hreg hx
  change x ∈ T.region ∧ _ ∧ _ ∧ _ at hm
  have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
    simpa only [T, preparedClockPiece_region_eq_reg] using hm.1
  exact actualCoefficientMixedRatios_of_signedNear_disk_reg R hsub hcoord hscalar
    C.center η₀ (stateSign_sign b) D' hN' D hN r hr hmem.1 (hnum x hx) (hcoeff x hx) k

#print axioms precut_signed_kernel_annulus_of_outer_ratios_reg

/-- A later chart inside the pre-cut outer margins is an annulus for the
signed kernel. The kernel fixes the ratio tolerance before those margins.
Source: 09-subdivision.tex:433–477,540–571. -/
theorem precut_signed_kernel_annulus_of_outer_geometry_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1)
    (baseline : Space a → ℝ)
    (hbaseline : GloballySubanalyticOn (parameterBase (F.partition.cell cell.val)) baseline)
    {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ) (hηδ : η ≤ δ)
    {ρ : ℝ} (D0 : RationalDiskData R ρ)
    (hN0 : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
    let Rn := D.normalizedData hN
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    ∃ K μ α δCut : ℝ, 1 ≤ K ∧ 0 < μ ∧ 0 < α ∧ α ≤ 1 ∧ 0 < δCut ∧
      δCut < min ρ B.radius / 4 ∧ δCut ≤ 1 ∧
      ∀ {S0 : Set (Space (F.prepared cell.val).argumentCount)} {ε : ℝ}
        (room : CoefficientKernelRoom
          (F.signedNormalizedProjection_units cell.val b E)
          (scaledCoefficientCorrectionData (max M q) q r)
          (preparedExponentClockPower (F.signedNormalizedProjection cell.val b) r : ℝ)
          (fun k => ((F.signedNormalizedProjection cell.val b).argumentExponent k : ℝ))
          (preparedMixedClockPower (F.signedNormalizedProjection cell.val b) r)
          (coefficientContactStateWeight (max M q) q r) S0 ε δ)
        {ρ' : ℝ}
        (D' : RationalDiskData (R.signedNear C.center η₀ (stateSign_sign b)) ρ')
        (hN' : ∀ x ∈ (signedNearCenterPiece P C.center η₀ (stateSign_sign b)).region,
          (R.signedNear C.center η₀ (stateSign_sign b)).numerator
            (clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign b)) x) ≠ 0)
        (S : ScalarIdentityPiece A),
        let Ck := contactClockPiece T hbaseline η
        S.region ⊆ Ck.region →
        S.coordinate = Ck.coordinate →
        S.scalar = Ck.scalar →
        (∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0) →
        (∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0) →
        (∀ x ∈ S.region, preparedCoefficientContactBaseline Rn N baseline
          (fun j => x (Fin.castAdd 2 j)) ∈ S0) →
        (∀ x ∈ S.region, clockBasePoint (signedNearCenterPiece P C.center η₀
          (stateSign_sign b)) x ∈ C.center.base) →
        (∀ x ∈ S.region, clockBasePoint (signedNearCenterPiece P C.center η₀
          (stateSign_sign b)) x ∈ D'.base) →
        (∀ x ∈ S.region, ∀ k ≤ q,
          |((D'.normalizedData hN').denominator (clockBasePoint
            (signedNearCenterPiece P C.center η₀ (stateSign_sign b)) x)).coeff k| ≤ K) →
        (∀ x ∈ S.region, 0 < ((signedNearCenterPiece P C.center η₀
          (stateSign_sign b)).coordinate x).2) →
        (∀ x ∈ S.region, ((signedNearCenterPiece P C.center η₀
          (stateSign_sign b)).coordinate x).2 < δCut) →
        (∀ x ∈ S.region, ((signedNearCenterPiece P C.center η₀
          (stateSign_sign b)).coordinate x).2 < 2 * ρ') →
        (∀ x ∈ S.region, C.radius (clockBasePoint (signedNearCenterPiece P C.center η₀
            (stateSign_sign b)) x) ≤
          α * ((signedNearCenterPiece P C.center η₀ (stateSign_sign b)).coordinate x).2 / 2) →
        ∃ G : ScalarPieceSubdivision S, ∀ k, RegAnn (G.piece k) ε := by
  intro L Rn N T
  obtain ⟨μ, hμ, hann⟩ :=
    precut_signed_kernel_annulus_of_outer_ratios_reg F hsub hcoord hscalar η₀ b D hN
      cell E r hr baseline hbaseline hη hη1 hδ hηδ
  obtain ⟨K, α, δCut, hK, hα, hαone, hδCut, hδroom, hδone, _, hratios⟩ :=
    exists_precut_signed_outer_ratios C D0 hN0 hroom hμ
  refine ⟨K, μ, α, δCut, hK, hμ, hα, hαone, hδCut, hδroom, hδone, ?_⟩
  intro S0 ε0 room ρ' D' hN' S Ck hreg hpiece hscale hlead hden0 hbase
    hbaseV hmemD hcoeff hpos hlt htwo hscaleC
  apply hann room D' hN' S hreg hpiece hscale hlead hden0 hbase
  · intro x hx k hk
    have hrat := hratios η₀ (stateSign b) (stateSign_sign b) ρ' D' hN'
      (clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign b)) x)
      (hbaseV x hx) (hmemD x hx) (hcoeff x hx)
      (((signedNearCenterPiece P C.center η₀ (stateSign_sign b)).coordinate x).2)
      (hpos x hx) (hlt x hx) (htwo x hx) (hscaleC x hx)
    exact hrat.2.1 k hk
  · intro x hx k hk hkq
    have hrat := hratios η₀ (stateSign b) (stateSign_sign b) ρ' D' hN'
      (clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign b)) x)
      (hbaseV x hx) (hmemD x hx) (hcoeff x hx)
      (((signedNearCenterPiece P C.center η₀ (stateSign_sign b)).coordinate x).2)
      (hpos x hx) (hlt x hx) (htwo x hx) (hscaleC x hx)
    exact hrat.2.2 k hk hkq

#print axioms precut_signed_kernel_annulus_of_outer_geometry_reg

/-- A contact chart cut below the pre-cut state margin, and outside the
center-radius tube, is an annulus on the canonical signed-near disk of
radius `ρ / 4`. Base membership, the denominator bound, and the
pole-free state bound are read from that disk.
Source: 09-subdivision.tex:433–477,540–571. -/
theorem precut_signed_kernel_annulus_of_canonical_cutoff_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1)
    (baseline : Space a → ℝ)
    (hbaseline : GloballySubanalyticOn (parameterBase (F.partition.cell cell.val)) baseline)
    {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ) (hηδ : η ≤ δ)
    {ρ : ℝ} (D0 : RationalDiskData R ρ)
    (hN0 : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    (hbase0 : C.center.base ⊆ D0.base)
    (hηρ : η₀ ≤ ρ / 4)
    (hN' : ∀ x ∈ (signedNearCenterPiece P C.center η₀ (stateSign_sign b)).region,
      (R.signedNear C.center η₀ (stateSign_sign b)).numerator
        (clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign b)) x) ≠ 0) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
    let Rn := D.normalizedData hN
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    ∃ K μ α δCut : ℝ, 1 ≤ K ∧ 0 < μ ∧ 0 < α ∧ α ≤ 1 ∧ 0 < δCut ∧
      δCut < min ρ B.radius / 4 ∧ δCut ≤ 1 ∧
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
        (∀ x ∈ S.region, ((signedNearCenterPiece P C.center η₀
          (stateSign_sign b)).coordinate x).2 < δCut) →
        (∀ x ∈ S.region, C.radius (clockBasePoint (signedNearCenterPiece P C.center η₀
            (stateSign_sign b)) x) ≤
          α * ((signedNearCenterPiece P C.center η₀ (stateSign_sign b)).coordinate x).2 / 2) →
        ∃ G : ScalarPieceSubdivision S, ∀ k, RegAnn (G.piece k) ε := by
  intro L Rn N T
  obtain ⟨μ, hμ, hann⟩ :=
    precut_signed_kernel_annulus_of_outer_ratios_reg F hsub hcoord hscalar η₀ b D hN
      cell E r hr baseline hbaseline hη hη1 hδ hηδ
  obtain ⟨K, α, δCut, hK, hα, hαone, hδCut, hδroom, hδone, hdenK, hratios⟩ :=
    exists_precut_signed_outer_ratios C D0 hN0 hroom hμ
  refine ⟨K, μ, α, δCut, hK, hμ, hα, hαone, hδCut, hδroom, hδone, ?_⟩
  intro S0 ε0 room S Ck hreg hpiece hscale hlead hden0 hbase hlt hscaleC
  let Dnear := D0.signedNear C.center η₀ (stateSign_sign b) hbase0 hroom hηρ
  apply hann room Dnear hN' S hreg hpiece hscale hlead hden0 hbase
  · intro x hx k hk
    have hm := hreg hx
    change x ∈ T.region ∧ _ ∧ _ ∧ _ at hm
    have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
      simpa only [T, preparedClockPiece_region_eq_reg] using hm.1
    have hLQ : x ∈ L.region := hmem.1
    have hstQ := signedNearCenterPiece_canonical_state_bounds_reg Q C.center η₀
      (stateSign_sign b) hηρ D0.radius_positive hLQ
    have hu : ((signedNearCenterPiece Q C.center η₀ (stateSign_sign b)).coordinate x).2 =
        ((signedNearCenterPiece P C.center η₀ (stateSign_sign b)).coordinate x).2 :=
      congrArg Prod.snd (signedNearCenterPiece_coordinate_of_coordinate_eq_reg hcoord
        C.center η₀ (stateSign_sign b) x)
    have hpos : 0 < ((signedNearCenterPiece P C.center η₀
        (stateSign_sign b)).coordinate x).2 := by
      rw [← hu]
      exact hstQ.1
    have htwo : ((signedNearCenterPiece P C.center η₀
        (stateSign_sign b)).coordinate x).2 < 2 * (ρ / 4) := by
      rw [← hu]
      exact hstQ.2
    have hbaseQ := signedNearCenterPiece_clockBase_mem_reg Q C.center η₀
      (stateSign_sign b) hLQ
    have hv : clockBasePoint (signedNearCenterPiece Q C.center η₀ (stateSign_sign b)) x =
        clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign b)) x :=
      congrFun (signedNearCenterPiece_clockBasePoint_of_coordinate_eq_reg hcoord
        C.center η₀ (stateSign_sign b)) x
    have hbaseV : clockBasePoint (signedNearCenterPiece P C.center η₀
        (stateSign_sign b)) x ∈ C.center.base := by
      rw [← hv]
      exact hbaseQ
    have hmemD : clockBasePoint (signedNearCenterPiece P C.center η₀
        (stateSign_sign b)) x ∈ Dnear.base := by
      simpa only [Dnear, RationalDiskData.signedNear_base] using hbaseV
    have hcoeff := hdenK η₀ (stateSign_sign b) hbase0 hηρ hN'
      (clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign b)) x) hmemD
    have hrat := hratios η₀ (stateSign b) (stateSign_sign b) (ρ / 4) Dnear hN'
      (clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign b)) x)
      hbaseV hmemD hcoeff
      (((signedNearCenterPiece P C.center η₀ (stateSign_sign b)).coordinate x).2)
      hpos (hlt x hx) htwo (hscaleC x hx)
    exact hrat.2.1 k hk
  · intro x hx k hk hkq
    have hm := hreg hx
    change x ∈ T.region ∧ _ ∧ _ ∧ _ at hm
    have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
      simpa only [T, preparedClockPiece_region_eq_reg] using hm.1
    have hLQ : x ∈ L.region := hmem.1
    have hstQ := signedNearCenterPiece_canonical_state_bounds_reg Q C.center η₀
      (stateSign_sign b) hηρ D0.radius_positive hLQ
    have hu : ((signedNearCenterPiece Q C.center η₀ (stateSign_sign b)).coordinate x).2 =
        ((signedNearCenterPiece P C.center η₀ (stateSign_sign b)).coordinate x).2 :=
      congrArg Prod.snd (signedNearCenterPiece_coordinate_of_coordinate_eq_reg hcoord
        C.center η₀ (stateSign_sign b) x)
    have hpos : 0 < ((signedNearCenterPiece P C.center η₀
        (stateSign_sign b)).coordinate x).2 := by
      rw [← hu]
      exact hstQ.1
    have htwo : ((signedNearCenterPiece P C.center η₀
        (stateSign_sign b)).coordinate x).2 < 2 * (ρ / 4) := by
      rw [← hu]
      exact hstQ.2
    have hbaseQ := signedNearCenterPiece_clockBase_mem_reg Q C.center η₀
      (stateSign_sign b) hLQ
    have hv : clockBasePoint (signedNearCenterPiece Q C.center η₀ (stateSign_sign b)) x =
        clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign b)) x :=
      congrFun (signedNearCenterPiece_clockBasePoint_of_coordinate_eq_reg hcoord
        C.center η₀ (stateSign_sign b)) x
    have hbaseV : clockBasePoint (signedNearCenterPiece P C.center η₀
        (stateSign_sign b)) x ∈ C.center.base := by
      rw [← hv]
      exact hbaseQ
    have hmemD : clockBasePoint (signedNearCenterPiece P C.center η₀
        (stateSign_sign b)) x ∈ Dnear.base := by
      simpa only [Dnear, RationalDiskData.signedNear_base] using hbaseV
    have hcoeff := hdenK η₀ (stateSign_sign b) hbase0 hηρ hN'
      (clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign b)) x) hmemD
    have hrat := hratios η₀ (stateSign b) (stateSign_sign b) (ρ / 4) Dnear hN'
      (clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign b)) x)
      hbaseV hmemD hcoeff
      (((signedNearCenterPiece P C.center η₀ (stateSign_sign b)).coordinate x).2)
      hpos (hlt x hx) htwo (hscaleC x hx)
    exact hrat.2.2 k hk hkq

#print axioms precut_signed_kernel_annulus_of_canonical_cutoff_reg

end Hilbert16.ScalarSubdivision
