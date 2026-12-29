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

end Hilbert16.TerminalModels
