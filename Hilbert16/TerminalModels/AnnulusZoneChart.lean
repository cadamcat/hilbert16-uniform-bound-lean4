import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PureStateScaling
import Hilbert16.TerminalModels.AnnulusCharts
import Hilbert16.TerminalModels.AnnulusDefs
import Hilbert16.TerminalModels.AnnulusRootZone
import Hilbert16.TerminalModels.AnnulusStrips
import Hilbert16.TerminalModels.AnnulusWeightBin
import Hilbert16.TerminalModels.AnnulusZoneCells
import Hilbert16.TerminalModels.AnnulusZoneTools
/-! # The resonant weighted chart of a monomial annulus

For state power `m ≠ 1` and clock power `λ ≠ 0`, put `q = λ/(m-1)` and
`u_res = (|R_res| / |A|)^(1/(m-1))`. In the chart of the rescaled weighted
state `v = z τ^q / u_res` the Euler field is `q v (1 - v^(m-1) F)` wherever the
amplitude has the sign of the resonant rate.
Source: 09-subdivision.tex:556–650.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The resonant weighted state scale `(|R_res| / |A|)^(1/(m-1))`. -/
def zoneU {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (p : Space a) : ℝ :=
  (|annulusResonantRate N| / |N.amplitude p|) ^ (((1 / ((N.statePower : ℚ) - 1)) : ℚ) : ℝ)

theorem zoneU_definable {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (hN : N.Regular) : GloballySubanalyticOn univ (zoneU N) := by
  have h := globallySubanalyticOn_rpow_rat (globallySubanalyticOn_div
    (GloballySubanalyticOn.const (globallySubanalytic_univ a) |annulusResonantRate N|)
    (globallySubanalyticOn_abs hN.2.2)) (fun p _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
    (1 / ((N.statePower : ℚ) - 1))
  exact h

theorem zoneU_pos {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (hR : annulusResonantRate N ≠ 0) {x : Space (a + 2)} (hx : x ∈ P.region) :
    0 < zoneU N (fun i => x (Fin.castAdd 2 i)) :=
  Real.rpow_pos_of_pos (div_pos (abs_pos.mpr hR) (abs_pos.mpr (N.amplitude_nonzero x hx))) _

theorem zoneU_pow {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (hm : N.statePower ≠ 1) (hR : annulusResonantRate N ≠ 0) {x : Space (a + 2)}
    (hx : x ∈ P.region) :
    zoneU N (fun i => x (Fin.castAdd 2 i)) ^ ((N.statePower : ℝ) - 1) =
      |annulusResonantRate N| / |N.amplitude (fun i => x (Fin.castAdd 2 i))| := by
  have hm1 : (N.statePower : ℝ) - 1 ≠ 0 := by
    intro h; apply hm; exact_mod_cast (sub_eq_zero.mp h)
  have hb : 0 ≤ |annulusResonantRate N| / |N.amplitude (fun i => x (Fin.castAdd 2 i))| := by
    positivity
  rw [zoneU, ← Real.rpow_mul hb]
  have : (((1 / ((N.statePower : ℚ) - 1)) : ℚ) : ℝ) * ((N.statePower : ℝ) - 1) = 1 := by
    push_cast; field_simp
  rw [this, Real.rpow_one]

/-- The resonant weighted chart. -/
def zonePiece {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (hN : N.Regular)
    (hR : annulusResonantRate N ≠ 0) : ScalarIdentityPiece A :=
  pureStateScalingPiece P (zoneU N) (-annulusResonantWeight N)
    (parameter_definable_on P.region_definable (zoneU_definable N hN))
    (fun x hx => (zoneU_pos N hR hx).ne')

/-- The rescaled weighted state. -/
def zoneV {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (x : Space (a + 2)) : ℝ :=
  annulusWeightedState P (annulusResonantWeight N) x / zoneU N (fun i => x (Fin.castAdd 2 i))

theorem zonePiece_region {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (hN : N.Regular) (hR : annulusResonantRate N ≠ 0) : (zonePiece N hN hR).region = P.region :=
  rfl

theorem zonePiece_coordinate {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (hN : N.Regular) (hR : annulusResonantRate N ≠ 0) {x : Space (a + 2)} (hx : x ∈ P.region) :
    (zonePiece N hN hR).coordinate x = ((P.coordinate x).1, zoneV N x) := by
  rw [zonePiece, pureStateScalingPiece_coordinate]
  have hτ := P.positive_clock x hx
  congr 1
  rw [zoneV, annulusWeightedState, Rat.cast_neg]
  have h : Real.rpow (P.coordinate x).1 (-((annulusResonantWeight N : ℚ) : ℝ)) =
      (Real.rpow (P.coordinate x).1 ((annulusResonantWeight N : ℚ) : ℝ))⁻¹ := Real.rpow_neg hτ.le _
  rw [h]
  have hu := zoneU_pos N hR hx
  have hp := Real.rpow_pos_of_pos hτ ((annulusResonantWeight N : ℚ) : ℝ)
  field_simp

theorem resonantRate_eq_neg_weight {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) :
    annulusResonantRate N = -((annulusResonantWeight N : ℚ) : ℝ) := by
  simp only [annulusResonantRate, annulusResonantWeight]
  push_cast; ring

theorem zone_rate {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (hm : N.statePower ≠ 1) (hR : annulusResonantRate N ≠ 0) {x : Space (a + 2)}
    (hx : x ∈ P.region)
    (hsign : 0 < N.amplitude (fun i => x (Fin.castAdd 2 i)) * annulusResonantRate N) :
    annulusStateRate N x = annulusResonantRate N * zoneV N x ^ ((N.statePower : ℝ) - 1) *
      N.factor.value (fun i => x (Fin.castAdd 2 i)) (annulusGen N x ·) 0 := by
  have hu := zoneU_pos N hR hx
  rw [weighted_rate_eq N (annulusResonantWeight N) hx hu, zoneU_pow N hm hR hx]
  have hm1q : (N.statePower : ℚ) - 1 ≠ 0 := by
    intro h; apply hm; exact_mod_cast (sub_eq_zero.mp h)
  have hl : wLam N (annulusResonantWeight N) = 0 := by
    simp only [wLam, annulusResonantWeight]; field_simp; ring
  rw [hl, Rat.cast_zero, show Real.rpow (P.coordinate x).1 0 = 1 from Real.rpow_zero _, mul_one]
  have hA := N.amplitude_nonzero x hx
  have hq : |annulusResonantRate N| / |N.amplitude (fun i => x (Fin.castAdd 2 i))| =
      annulusResonantRate N / N.amplitude (fun i => x (Fin.castAdd 2 i)) := by
    have hpos : 0 < annulusResonantRate N / N.amplitude (fun i => x (Fin.castAdd 2 i)) := by
      rw [show annulusResonantRate N / N.amplitude (fun i => x (Fin.castAdd 2 i)) =
        (N.amplitude (fun i => x (Fin.castAdd 2 i)) * annulusResonantRate N) /
          (N.amplitude (fun i => x (Fin.castAdd 2 i)) ^ 2) by field_simp]
      exact div_pos hsign (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hA)))
    rw [← abs_div, abs_of_pos hpos]
  rw [hq, zoneV]
  field_simp

theorem zone_scalar {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (hN : N.Regular)
    (hm : N.statePower ≠ 1) (hR : annulusResonantRate N ≠ 0) {x : Space (a + 2)}
    (hx : x ∈ P.region)
    (hsign : 0 < N.amplitude (fun i => x (Fin.castAdd 2 i)) * annulusResonantRate N) :
    (zonePiece N hN hR).scalar (fun i => x (Fin.castAdd 2 i)) ((zonePiece N hN hR).coordinate x) =
      ((annulusResonantWeight N : ℚ) : ℝ) * zoneV N x *
        (1 - zoneV N x ^ ((N.statePower : ℝ) - 1) *
          N.factor.value (fun i => x (Fin.castAdd 2 i)) (annulusGen N x ·) 0) := by
  have hu := zoneU_pos N hR hx
  have hτ := P.positive_clock x hx
  have hz := N.positive_state x hx
  rw [zonePiece_coordinate N hN hR hx]
  unfold zonePiece
  rw [pureStateScalingPiece_scalar P _ _ _ _ _ hτ hu.ne']
  have hτq : Real.rpow (P.coordinate x).1 ((-annulusResonantWeight N : ℚ) : ℝ) =
      (Real.rpow (P.coordinate x).1 ((annulusResonantWeight N : ℚ) : ℝ))⁻¹ := by
    rw [Rat.cast_neg]; exact Real.rpow_neg hτ.le _
  have hp := Real.rpow_pos_of_pos hτ ((annulusResonantWeight N : ℚ) : ℝ)
  have hv : zoneV N x = (P.coordinate x).2 * Real.rpow (P.coordinate x).1
      ((annulusResonantWeight N : ℚ) : ℝ) / zoneU N (fun i => x (Fin.castAdd 2 i)) := rfl
  have hzv : zoneU N (fun i => x (Fin.castAdd 2 i)) *
      Real.rpow (P.coordinate x).1 ((-annulusResonantWeight N : ℚ) : ℝ) * zoneV N x =
      (P.coordinate x).2 := by
    rw [hτq, hv]; field_simp; exact div_self hp.ne'
  rw [hzv]
  have hS : P.scalar (fun i => x (Fin.castAdd 2 i)) ((P.coordinate x).1, (P.coordinate x).2) =
      (P.coordinate x).2 * annulusStateRate N x := scalar_eq_state_mul_rate N hx
  rw [hS, zone_rate N hm hR hx hsign, resonantRate_eq_neg_weight, hτq, hv, Rat.cast_neg]
  field_simp
  ring

end Hilbert16.TerminalModels
