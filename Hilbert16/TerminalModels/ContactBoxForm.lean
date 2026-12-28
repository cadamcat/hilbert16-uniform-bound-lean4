import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.TerminalModels.ContactBoxFactor
/-! # Terminal box on a contact chart

The relative clock is the only profile, and its exponent is one. A supplied
factor ball and a supplied nozero bound make the contact piece a terminal box
at every tolerance at least as large as the bin width.
Source: 09-subdivision.tex:130–146,384–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)
open Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def relativeClockProfile {a : ℕ} (c : Space a → ℝ) : ScalarProfiles a where
  count := 1
  coefficient := fun _ p => 1 / c p
  clockPower := fun _ => 1
  statePower := fun _ => 0
  nonconstant := fun _ => Or.inl one_ne_zero

theorem relativeClockProfile_value {a : ℕ} (c : Space a → ℝ) (p : Space a) (θ : ℝ) :
    (relativeClockProfile c).value p θ 1 = fun _ : Fin 1 => θ / c p := by
  ext j
  unfold ScalarProfiles.value
  simp only [relativeClockProfile, Rat.cast_one, Real.rpow_one, Rat.cast_zero, Real.rpow_eq_pow,
    Real.rpow_zero, mul_one]
  rw [mul_comm]
  conv_lhs => rw [div_eq_mul_inv, one_mul]
  rw [div_eq_mul_inv]

theorem contactClockPiece_region_eq {P : ScalarIdentityPiece A} {B : Set (Space a)}
    {c : Space a → ℝ} (hc : GloballySubanalyticOn B c) (ρ : ℝ) :
    (contactClockPiece P hc ρ).region = contactBinRegion P B c ρ := by
  unfold contactClockPiece clockChangePiece contactClockDomain
  rfl

/-- The contact piece carries a terminal box at tolerance `η` once the bin
width is at most `η`, the factor arguments stay in the factor ball, and the
factor stays away from zero. -/
def contactClock_terminal_box {P : ScalarIdentityPiece A} {ε η ρ : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p) (hρη : ρ ≤ η)
    (factor : ScalarFactor a 1)
    (hscalar : ∀ x ∈ contactBinRegion P B c ρ,
      let Q := contactClockPiece P hc ρ
      let p := fun i : Fin a => x (Fin.castAdd 2 i)
      let baseline := c p
      let θ := (Q.coordinate x).1
      let z := (Q.coordinate x).2
      Q.scalar p (θ, z) =
        (N.amplitude p * baseline ^ ((N.clockPower : ℝ) - 1)) * θ *
          factor.value p (fun _ : Fin 1 => θ / baseline) z)
    (hroom : ∀ x ∈ contactBinRegion P B c ρ,
      complexify (factor.arguments (fun j => x (Fin.castAdd 2 j))
        ((relativeClockProfile c).value (fun j => x (Fin.castAdd 2 j))
          ((contactClockPiece P hc ρ).coordinate x).1 1)
        ((contactClockPiece P hc ρ).coordinate x).2) ∈
        ball factor.center factor.radius)
    (hnozero : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ contactBinRegion P B c ρ,
      c₀ ≤ |factor.value (fun j => x (Fin.castAdd 2 j))
        ((relativeClockProfile c).value (fun j => x (Fin.castAdd 2 j))
          ((contactClockPiece P hc ρ).coordinate x).1 1)
        ((contactClockPiece P hc ρ).coordinate x).2|) :
    TerminalBoxForm (contactClockPiece P hc ρ) η where
  profiles := relativeClockProfile c
  pure_time := fun _ => rfl
  factor := factor
  amplitude := fun p => N.amplitude p * (c p) ^ ((N.clockPower : ℝ) - 1)
  amplitude_positive := fun x hx => by
    rw [contactClockPiece_region_eq hc ρ] at hx
    exact mul_pos (N.amplitude_positive x hx.1)
      (Real.rpow_pos_of_pos (hcpos _ hx.2.1) _)
  clockPower := 1
  profile_small := fun x hx j => by
    rw [contactClockPiece_region_eq hc ρ] at hx
    have hsmall := contactClockPiece_small_argument P hc hcpos ρ x hx
    rw [relativeClockProfile_value]
    have hpos : 0 < ((contactClockPiece P hc ρ).coordinate x).1 /
        c (fun i => x (Fin.castAdd 2 i)) := hsmall.1
    rw [abs_of_pos hpos]
    exact lt_of_lt_of_le hsmall.2 hρη
  room := fun x hx => by
    rw [contactClockPiece_region_eq hc ρ] at hx
    exact hroom x hx
  identity := fun x hx => by
    rw [contactClockPiece_region_eq hc ρ] at hx
    have hs := hscalar x hx
    dsimp only at hs
    dsimp only
    rw [hs, relativeClockProfile_value, Rat.cast_one, Real.rpow_eq_pow, Real.rpow_one]
    congr 1 <;> rfl
  alternative := by
    obtain ⟨c₀, hc₀, hbound⟩ := hnozero
    refine Or.inl ⟨c₀, hc₀, fun x hx => ?_⟩
    rw [contactClockPiece_region_eq hc ρ] at hx
    exact hbound x hx

#print axioms relativeClockProfile
#print axioms relativeClockProfile_value
#print axioms contactClockPiece_region_eq
#print axioms contactClock_terminal_box

end Hilbert16.TerminalModels
