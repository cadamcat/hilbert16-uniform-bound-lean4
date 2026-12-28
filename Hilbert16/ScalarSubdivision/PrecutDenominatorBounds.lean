import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.NormalizedDenominatorBounds
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
import Hilbert16.ScalarSubdivision.SignedOuterCoefficientRatios
/-! # Denominator bounds fixed before a signed near-center disk -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- The pole-free radius `ρ / 4` bounds every later signed-near denominator
before any child disk is chosen.
Source: 09-subdivision.tex:326–340,433–450,566–573. -/
theorem exists_signedNear_denominator_coefficient_bound (q : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {d a M : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
        {R : RationalScalarData P M q} (D : RationalDiskData R ρ)
        (C : ClockBandCenter a) (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
        (hbase : C.base ⊆ D.base)
        (hcenter : ∀ v ∈ C.base, |C.center v| < ρ) (hη : η ≤ ρ / 4)
        (hN : ∀ x ∈ (signedNearCenterPiece P C η hσ).region,
          (R.signedNear C η hσ).numerator
            (clockBasePoint (signedNearCenterPiece P C η hσ) x) ≠ 0)
        {v : Space (a + 1)},
        v ∈ (D.signedNear C η hσ hbase hcenter hη).base →
        ∀ k ≤ q,
          |(((D.signedNear C η hσ hbase hcenter hη).normalizedData hN).denominator v).coeff
              k| ≤ K := by
  obtain ⟨K, hK, hbound⟩ := exists_normalizedDenominator_coefficient_bound q
    (div_pos hρ (by norm_num : (0 : ℝ) < 4))
  refine ⟨K, hK, ?_⟩
  intro d a M A P R D C η σ hσ hbase hcenter hη hN v hv k hk
  exact hbound ((R.signedNear C η hσ).denominator v)
    ((R.signedNear C η hσ).denominator_degree v)
    (fun z hz => (D.signedNear C η hσ hbase hcenter hη).denominator_regular v hv z hz) k hk

/-- A ratio tolerance fixed in advance determines the outer margins, and
the same original radius bounds every canonical signed-near denominator.
Source: 09-subdivision.tex:433–477,540–571. -/
theorem exists_precut_signed_outer_ratios
    {d a M q n : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ} {B : UniformBoxForm P} {θ : ℝ}
    (C : RegularCriticalBranch P B n θ) (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K α δ : ℝ, 1 ≤ K ∧ 0 < α ∧ α ≤ 1 ∧ 0 < δ ∧ δ < min ρ B.radius / 4 ∧ δ ≤ 1 ∧
      (∀ (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
        (hbase : C.center.base ⊆ D.base) (hη : η ≤ ρ / 4)
        (hN' : ∀ x ∈ (signedNearCenterPiece P C.center η hσ).region,
          (R.signedNear C.center η hσ).numerator
            (clockBasePoint (signedNearCenterPiece P C.center η hσ) x) ≠ 0)
        (v : Space (a + 1)),
        v ∈ (D.signedNear C.center η hσ hbase hroom hη).base →
        ∀ k ≤ q,
          |(((D.signedNear C.center η hσ hbase hroom hη).normalizedData hN').denominator
              v).coeff k| ≤ K) ∧
      ∀ (ν : ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (ρ' : ℝ)
        (D' : RationalDiskData (R.signedNear C.center ν hσ) ρ')
        (hN' : ∀ x ∈ (signedNearCenterPiece P C.center ν hσ).region,
          (R.signedNear C.center ν hσ).numerator
            (clockBasePoint (signedNearCenterPiece P C.center ν hσ) x) ≠ 0)
        (v : Space (a + 1)), v ∈ C.center.base → v ∈ D'.base →
        (∀ k ≤ q, |((D'.normalizedData hN').denominator v).coeff k| ≤ K) →
        ∀ r : ℝ, 0 < r → r < δ → r < 2 * ρ' → C.radius v ≤ α * r / 2 →
          let N := (D'.normalizedData hN').numerator v
          let Q := (D'.normalizedData hN').denominator v
          N.coeff (n + 1) ≠ 0 ∧
            (∀ k, k ≠ n + 1 → |N.coeff k / N.coeff (n + 1)| * r ^ k / r ^ (n + 1) < ε) ∧
            ∀ k, 0 < k → k ≤ q → |Q.coeff k| * r ^ k < ε := by
  obtain ⟨K, hK, hden⟩ := exists_signedNear_denominator_coefficient_bound q D.radius_positive
  obtain ⟨α, δ, hα, hαone, hδ, hδroom, hδone, hratios⟩ :=
    C.exists_signed_outer_coefficient_ratios D hN hroom (zero_le_one.trans hK) hε
  refine ⟨K, α, δ, hK, hα, hαone, hδ, hδroom, hδone, ?_, hratios⟩
  intro η σ hσ hbase hη hN' v hv k hk
  exact hden D C.center η hσ hbase hroom hη hN' hv k hk

/-- A definable subchart of the signed near-center piece keeps the
original numerator nonvanishing. Source: 09-subdivision.tex:345–347. -/
theorem signedNear_restrict_numerator_nonzero
    {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} (C : ClockBandCenter a) (η : ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hN : ∀ x ∈ (signedNearCenterPiece P C η hσ).region,
      (R.signedNear C η hσ).numerator
        (clockBasePoint (signedNearCenterPiece P C η hσ) x) ≠ 0)
    (U : Set (Space (a + 2)))
    (hsub : U ⊆ (signedNearCenterPiece P C η hσ).region)
    (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
    (hdef : Preparation.GloballySubanalytic U) :
    ∀ x ∈ (restrictScalarPiece (signedNearCenterPiece P C η hσ) U hsub hopen hdef).region,
      ((R.signedNear C η hσ).restrict U hsub hopen hdef).numerator
        (clockBasePoint (restrictScalarPiece (signedNearCenterPiece P C η hσ)
          U hsub hopen hdef) x) ≠ 0 := by
  intro x hx
  have hcoord : (restrictScalarPiece (signedNearCenterPiece P C η hσ) U hsub hopen hdef).coordinate =
      (signedNearCenterPiece P C η hσ).coordinate := rfl
  rw [clockBasePoint_eq_of_coordinate_eq hcoord]
  exact hN x (hsub hx)

/-- Restriction keeps the canonical signed-near denominator bound.
The radius stays `ρ / 4`; a smaller disk does not inherit this `K`.
Source: 09-subdivision.tex:345–347,566–573. -/
theorem exists_signedNear_restrict_denominator_bound (q : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {d a M : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
        {R : RationalScalarData P M q} (D : RationalDiskData R ρ)
        (C : ClockBandCenter a) (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
        (hbase : C.base ⊆ D.base)
        (hcenter : ∀ v ∈ C.base, |C.center v| < ρ) (hη : η ≤ ρ / 4)
        (hN : ∀ x ∈ (signedNearCenterPiece P C η hσ).region,
          (R.signedNear C η hσ).numerator
            (clockBasePoint (signedNearCenterPiece P C η hσ) x) ≠ 0)
        (U : Set (Space (a + 2)))
        (hsub : U ⊆ (signedNearCenterPiece P C η hσ).region)
        (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
        (hdef : Preparation.GloballySubanalytic U)
        {v : Space (a + 1)},
        v ∈ (D.signedNear C η hσ hbase hcenter hη).base →
        ∀ k ≤ q,
          |((((D.signedNear C η hσ hbase hcenter hη).restrict U hsub hopen hdef).normalizedData
              (signedNear_restrict_numerator_nonzero C η hσ hN U hsub hopen hdef)).denominator
                v).coeff k| ≤ K := by
  obtain ⟨K, hK, hbound⟩ := exists_signedNear_denominator_coefficient_bound q hρ
  refine ⟨K, hK, ?_⟩
  intro d a M A P R D C η σ hσ hbase hcenter hη hN U hsub hopen hdef v hv k hk
  have hpoly :
      ((((D.signedNear C η hσ hbase hcenter hη).restrict U hsub hopen hdef).normalizedData
          (signedNear_restrict_numerator_nonzero C η hσ hN U hsub hopen hdef)).denominator v) =
        (((D.signedNear C η hσ hbase hcenter hη).normalizedData hN).denominator v) := rfl
  rw [hpoly]
  exact hbound D C η hσ hbase hcenter hη hN hv k hk

#print axioms exists_signedNear_denominator_coefficient_bound
#print axioms exists_precut_signed_outer_ratios
#print axioms signedNear_restrict_numerator_nonzero
#print axioms exists_signedNear_restrict_denominator_bound

end Hilbert16.ScalarSubdivision
