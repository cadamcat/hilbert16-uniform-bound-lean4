import Mathlib.Data.Finset.Max
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalModels.ChartClockBounds
import Hilbert16.TerminalModels.TerminalTolerance
/-! # Nozero boxes under a chart-clock ceiling

A nozero terminal box keeps its factor, amplitude, and clock exponent on a
coordinate-preserving subpiece. When every pure-time profile power is
positive, the lower-ratio band under a subanalytic ceiling makes those
profiles smaller than a later tolerance. On parameters whose chart clock is
unbounded the same profiles vanish, so the box already meets every later
tolerance. The simple-root gap is not changed by either cut.
Source: 09-subdivision.tex:113–146,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Finset
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A nozero box passes to a coordinate-preserving subpiece at a tolerance
that already controls every profile. The lower bound does not use the
tolerance. Source: 09-subdivision.tex:365–401. -/
def terminalBoxForm_shrink_nozero {P Q : ScalarIdentityPiece A} {ε η : ℝ}
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (N : TerminalBoxForm P ε)
    (hsmall : ∀ x ∈ Q.region, ∀ j,
      |N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j| < η)
    (hnozero : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ P.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|) :
    TerminalBoxForm Q η where
  profiles := N.profiles
  pure_time := N.pure_time
  factor := N.factor
  amplitude := N.amplitude
  amplitude_positive := fun x hx => N.amplitude_positive x (hsub hx)
  clockPower := N.clockPower
  profile_small := fun x hx j => by
    rw [hcoord]
    exact hsmall x hx j
  room := fun x hx => by
    rw [hcoord]
    exact N.room x (hsub hx)
  identity := fun x hx => by
    rw [hcoord, hscalar]
    exact N.identity x (hsub hx)
  alternative := by
    obtain ⟨c, hc, hbound⟩ := hnozero
    refine Or.inl ⟨c, hc, fun x hx => ?_⟩
    rw [hcoord]
    exact hbound x (hsub hx)

theorem pureTime_profile_eq {a : ℕ} (X : ScalarProfiles a)
    (hpure : ∀ j, X.statePower j = 0) (p : Space a) (τ : ℝ) (j) :
    X.value p τ 1 j = X.coefficient j p * τ ^ (X.clockPower j : ℝ) := by
  unfold ScalarProfiles.value
  rw [hpure j]
  simp only [Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero, mul_one]

theorem terminalBox_profile_monomial {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (y : Space (a + 2)) (j) :
    N.profiles.value (fun i => y (Fin.castAdd 2 i)) (P.coordinate y).1 1 j =
      N.profiles.coefficient j (chartParameters y) *
        chartClock P y ^ (N.profiles.clockPower j : ℝ) := by
  unfold chartParameters chartClock
  exact pureTime_profile_eq N.profiles N.pure_time
    (fun i => y (Fin.castAdd 2 i)) (P.coordinate y).1 j

end Hilbert16.TerminalModels
