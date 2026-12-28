import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockRationalBoxJets
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.NormalizedCriticalCandidates
import Hilbert16.ScalarSubdivision.RationalCriticalRootGraphs
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealRationalJetRegularity
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.UniformBoxRealJets
/-! # Full regular critical branches from retained rational coefficient data -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

/-- Rational coefficient formulas define every actual extension jet
along a full center branch, including centers outside the physical image.
Source: 09-subdivision.tex:411–465. -/
theorem RationalDiskData.centerJets_definable (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) (C : ClockBandCenter a) (hR : R.DefinableOn C.base)
    (hclock : C.base ⊆ scalarClockDomain P)
    (hroom : ∀ v ∈ C.base, |C.center v| < min ρ B.radius) (k : ℕ) :
    GloballySubanalyticOn C.base
      (fun v => boxRealJet B k (Fin.init v) (v (Fin.last a)) (C.center v)) := by
  have hdef := D.normalizedData_definable hN C.base_definable hR
  have hjet := real_rational_jet_definable C.base_definable hdef.1 hdef.2.1
    (D.normalizedData hN).numerator_degree (D.normalizedData hN).denominator_degree
    C.center_definable (fun v hv => D.normalizedData_real_denominator_ne hN
      (D.clockDomain_subset_base (hclock hv))
      ((hroom v hv).trans (by linarith [min_le_left ρ B.radius, D.radius_positive]))) k
  apply globallySubanalyticOn_eqOn (globallySubanalyticOn_mul hdef.2.2 hjet)
  intro v hv
  exact (D.normalized_boxRealJet_eq_on_clockDomain hN B (hclock hv)
    ((hroom v hv).trans (by
      have hr : 0 < min ρ B.radius := lt_min D.radius_positive B.radius_positive
      linarith)) k).symm

/-- Full rational center data construct the same critical-branch
interface used by the Taylor, preparation and rank arguments. Only the
clock point needs a physical witness; the center has an explicit state
room and its own rational root identity. Source: 09-subdivision.tex:403–465. -/
def regularCriticalBranch_of_normalized_rational (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) (C : ClockBandCenter a) (hR : R.DefinableOn C.base)
    (hclock : C.base ⊆ scalarClockDomain P)
    (hroom : ∀ v ∈ C.base, |C.center v| < min ρ B.radius)
    (n : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (hroot : ∀ v ∈ C.base, iteratedDeriv n
      (fun t : ℝ => ((D.normalizedData hN).numerator v).eval t /
        ((D.normalizedData hN).denominator v).eval t) (C.center v) = 0)
    (hmargin : ∀ v ∈ C.base,
      θ * scalarBoxScale P B (Fin.init v) (v (Fin.last a)) ≤
        |(D.normalizedData hN).scale v * iteratedDeriv (n + 1)
          (fun t : ℝ => ((D.normalizedData hN).numerator v).eval t /
            ((D.normalizedData hN).denominator v).eval t) (C.center v)|) :
    RegularCriticalBranch P B n θ where
  center := C
  margin_positive := hθ
  clock_domain := fun _ hv => hclock hv
  center_room v hv := (hroom v hv).trans_le (min_le_right _ _)
  jets_definable := D.centerJets_definable hN B C hR hclock hroom
  root_identity v hv := by
    rw [D.normalized_boxRealJet_eq_on_clockDomain hN B (hclock hv)
      ((hroom v hv).trans (by
        have hr : 0 < min ρ B.radius := lt_min D.radius_positive B.radius_positive
        linarith)) n, hroot v hv, mul_zero]
  derivative_margin v hv := by
    rw [D.normalized_boxRealJet_eq_on_clockDomain hN B (hclock hv)
      ((hroom v hv).trans (by
        have hr : 0 < min ρ B.radius := lt_min D.radius_positive B.radius_positive
        linarith)) (n + 1)]
    exact hmargin v hv

/-- Membership in the full rational candidate relation supplies the
critical equation without requiring the center to represent a physical
point. Source: 09-subdivision.tex:433–465. -/
def regularCriticalBranch_of_rational_candidate (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) (C : ClockBandCenter a) (hR : R.DefinableOn C.base)
    (hclock : C.base ⊆ scalarClockDomain P)
    (hroom : ∀ v ∈ C.base, |C.center v| < min ρ B.radius)
    (n : ℕ) {θ : ℝ} (hθ : 0 < θ) {U : Set (Space (a + 1))}
    (hcandidate : ∀ v ∈ C.base, Fin.snoc v (C.center v) ∈ rationalCriticalRootSet U
      (D.normalizedData hN).numerator (D.normalizedData hN).denominator n)
    (hmargin : ∀ v ∈ C.base,
      θ * scalarBoxScale P B (Fin.init v) (v (Fin.last a)) ≤
        |(D.normalizedData hN).scale v * iteratedDeriv (n + 1)
          (fun t : ℝ => ((D.normalizedData hN).numerator v).eval t /
            ((D.normalizedData hN).denominator v).eval t) (C.center v)|) :
    RegularCriticalBranch P B n θ :=
  regularCriticalBranch_of_normalized_rational D hN B C hR hclock hroom n hθ
    (fun v hv => ((rationalCriticalRootSet_mem_iff _ _ _ _ _ _).mp (hcandidate v hv)).2.2.1)
    hmargin

#print axioms RationalDiskData.centerJets_definable
#print axioms regularCriticalBranch_of_normalized_rational
#print axioms regularCriticalBranch_of_rational_candidate

end Hilbert16.ScalarSubdivision
