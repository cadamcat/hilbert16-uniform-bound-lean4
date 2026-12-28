import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Logarithmic clock and state of an annulus with time power one

For annulus data `Du = A T u^m F(X)` with time power one,
`d log u / dt = A T u^(m-1) F · d log T / dt` along every trajectory in the
piece, with `d log T / dt ≠ 0`.
Source: 10-terminal.tex:362-428.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/- Proof sketch. `chartAlong_hasDerivAt` gives `T' = c := P.clockVelocity x` and `U'`.
`P.field_identity` with `A.recovery V hV` and `N.identity x hs` (clockPower = 1:
`P.scalar p (T, U) = A * T * U ^ m * F` after `Real.rpow_one`) gives
`T * U' = c * (A * T * U ^ m * F)`. Then `HasDerivAt.log` for both (clock and state
positive: `P.positive_clock`, `N.positive_state`), `c ≠ 0` from `P.clock_nonzero`, and
`U ^ m / U = U ^ (m - 1)` (`zpow_sub_one₀`); `field_simp; ring`. Compare
`TerminalAnnuli.annulus_log_dynamicsD` (the clock-power-zero analogue). -/
theorem unit_clock_dynamics {ε : ℝ} (N : AnnulusData P ε) (hc : N.clockPower = 1)
    (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (curve : ℝ → Plane) (s : ℝ) (hsol : HasDerivAt curve (V.toFun (curve s)) s)
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) :
    HasDerivAt (fun t => Real.log (clockAt P V (curve t)))
      (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
        clockAt P V (curve s)) s ∧
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
        clockAt P V (curve s) ≠ 0 ∧
    HasDerivAt (fun t => Real.log (stateAt P V (curve t)))
      (coefAt N V (curve s) *
        N.factor.value (A.parameter V)
          (N.profiles.value (A.parameter V) (clockAt P V (curve s)) (stateAt P V (curve s))) 0 *
        (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
          clockAt P V (curve s))) s := by
  obtain ⟨hτd, hud⟩ := chartAlong_hasDerivAt P V hV curve s hsol hs
  set x := Fin.append (A.parameter V) (planeCoordinates (curve s)) with hx
  set τ := (chartAlong P V curve s).1
  set u := (chartAlong P V curve s).2
  set c := P.clockVelocity x
  set a₀ := N.amplitude (A.parameter V)
  set F := N.factor.value (A.parameter V) (N.profiles.value (A.parameter V) τ u) 0
  set u' := fderiv ℝ (fun w : Plane =>
      (P.coordinate (Fin.append (A.parameter V) (planeCoordinates w))).2) (curve s)
      (V.toFun (curve s))
  have hτpos : 0 < τ := by simpa [τ, chartAlong] using P.positive_clock x hs
  have hupos : 0 < u := by simpa [u, chartAlong] using N.positive_state x hs
  have hτ0 : τ ≠ 0 := hτpos.ne'
  have hu0 : u ≠ 0 := hupos.ne'
  have hcv : c ≠ 0 := by simpa [c] using P.clock_nonzero x hs
  have hlogτ := hτd.log hτ0
  have hlogu := hud.log hu0
  refine ⟨?_, ?_, ?_⟩
  · simpa [clockAt, chartAlong, τ] using hlogτ
  · have hτx : τ = (P.coordinate x).1 := by rfl
    have hτx0 : (P.coordinate x).1 ≠ 0 := by rw [← hτx]; exact hτ0
    simpa [clockAt, hx] using div_ne_zero hcv hτx0
  ·
    have hp : (fun j => x (Fin.castAdd 2 j)) = A.parameter V := by
      rw [hx]
      funext j
      simp
    have hid := N.identity x hs
    simp only at hid
    rw [hp, Prod.mk.eta, hc] at hid
    simp only [Rat.cast_one] at hid
    have hfi := P.field_identity (A.parameter V) (curve s) hs
    simp only at hfi
    rw [← hx, A.recovery V hV, hid] at hfi
    have hfield : τ * u' = c * (a₀ * τ * u ^ N.statePower * F) := by
      simpa [τ, u, c, a₀, F, u', chartAlong, mul_assoc] using hfi
    have huvel : u' = c * a₀ * u ^ N.statePower * F := by
      apply mul_left_cancel₀ hτ0
      calc
        τ * u' = c * (a₀ * τ * u ^ N.statePower * F) := hfield
        _ = τ * (c * a₀ * u ^ N.statePower * F) := by ring
    have hpow : u ^ (N.statePower - 1) * u = u ^ N.statePower := by
      calc
        u ^ (N.statePower - 1) * u = u ^ (N.statePower - 1) * u ^ (1 : ℤ) := by
          rw [zpow_one]
        _ = u ^ ((N.statePower - 1) + 1) := (zpow_add₀ hu0 _ _).symm
        _ = u ^ N.statePower := by congr 1; omega
    have halg : u' / u =
        (a₀ * τ * u ^ (N.statePower - 1)) * F * (c / τ) := by
      rw [huvel]
      field_simp [hτ0, hu0]
      rw [← hpow]
      ring
    have hlogu' := hlogu.congr_deriv halg
    simpa [stateAt, chartAlong, clockAt, coefAt, τ, u, c, a₀, F] using hlogu'

end Hilbert16.PowerAnnuli
