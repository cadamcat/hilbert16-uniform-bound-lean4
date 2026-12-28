import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.TerminalModels.ChartClockBoxes
import Hilbert16.TerminalModels.ContactBoxRoom
import Hilbert16.TerminalModels.ContactBoxScalar
import Hilbert16.TerminalModels.ContactChartPieces
import Hilbert16.TerminalModels.ContactEulerFields
import Hilbert16.TerminalModels.ContactRootFactor
/-! # Definability of the contact baseline arguments -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The ordinary arguments of the contact chart factor (the original ordinary
arguments and the profiles at the baseline clock) are globally subanalytic on
the contact chart piece: the baseline is definable and positive on its base,
the ordinary inputs and coefficients are definable there
(`contactChartFactor_ordinary`, `globallySubanalyticOn_rpow_rat`,
`globallySubanalyticOn_mul`, `scalarParameterFunction_definable`; compare
`contactBinImage_coordinate_definable`). -/
theorem contactChartFactor_ordinary_definable {P : ScalarIdentityPiece A} {ε ρ : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p)
    (hordinary : ∀ k, GloballySubanalyticOn B (fun p => N.factor.ordinary p k))
    (hcoeff : ∀ j, GloballySubanalyticOn B (fun p => N.profiles.coefficient j p))
    (chartCenter : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    {room : ℝ} (hroom : 0 < room)
    (hball : ball (Fin.snoc chartCenter (0 : ℂ)) (4 * room) ⊆
      (contactEulerField ((N.clockPower : ℝ) - 1)
        (boxContactWeight (o := N.factor.ordinaryCount) N.profiles)
        N.factor.field).domain)
    (k : Fin (N.factor.ordinaryCount + N.profiles.count)) :
    GloballySubanalyticOn
      (contactChartPiece N hc hcpos ρ hordinary hcoeff chartCenter hroom).region
      (fun x => (contactChartFactor N c chartCenter hroom hball).ordinary
        (fun i => x (Fin.castAdd 2 i)) k) := by
  have hbase : ∀ x ∈ (contactChartPiece N hc hcpos ρ hordinary hcoeff chartCenter hroom).region,
      (fun i => x (Fin.castAdd 2 i)) ∈ B := by
    intro x hx
    rw [contactChartPiece_region] at hx
    exact hx.1.2.1
  apply scalarParameterFunction_definable
    (contactChartPiece N hc hcpos ρ hordinary hcoeff chartCenter hroom)
    (b := fun p => (contactChartFactor N c chartCenter hroom hball).ordinary p k) _ hbase
  refine Fin.addCases ?_ ?_ k
  · intro i
    have heq : (fun p => (contactChartFactor N c chartCenter hroom hball).ordinary p
          (Fin.castAdd N.profiles.count i)) =
        (fun p => N.factor.ordinary p i) := by
      ext p
      rw [contactChartFactor_ordinary, Fin.append_left]
    rw [heq]
    exact hordinary i
  · intro j
    have heq : (fun p => (contactChartFactor N c chartCenter hroom hball).ordinary p
          (Fin.natAdd N.factor.ordinaryCount j)) =
        (fun p => N.profiles.coefficient j p * (c p) ^ (N.profiles.clockPower j : ℝ)) := by
      ext p
      rw [contactChartFactor_ordinary, Fin.append_right, pureTime_profile_eq N.profiles N.pure_time]
    rw [heq]
    have hcnonneg : ∀ p ∈ B, 0 ≤ c p := fun p hp => (hcpos p hp).le
    have hpow := globallySubanalyticOn_rpow_rat hc hcnonneg (N.profiles.clockPower j)
    have hpow' : GloballySubanalyticOn B (fun p => (c p) ^ (N.profiles.clockPower j : ℝ)) := by
      simpa [Real.rpow_eq_pow] using hpow
    exact globallySubanalyticOn_mul (hcoeff j) hpow'

end Hilbert16.TerminalModels
