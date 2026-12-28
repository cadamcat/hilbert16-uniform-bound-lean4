import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Clock and logarithmic state of a logarithmic-power annulus

For annulus data `Du = A T u F(X)` (time power one, state power one),
`d log u / dT = A F` along every trajectory in the piece.
Source: 10-terminal.tex:418-428.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/- Proof sketch. `chartAlong_hasDerivAt` gives the clock derivative
`P.clockVelocity x` and the state derivative `U'`; `P.field_identity` with
`A.recovery V hV` and `N.identity x hs` (clockPower = 1, statePower = 1:
`P.scalar p (T, U) = A * T * U * F`) gives `T * U' = c * (A * T * U * F)`, so
`U' = c * A * U * F`; then `HasDerivAt.log` with `U > 0` (`N.positive_state`).
Compare `TerminalAnnuli.annulus_log_dynamicsD` (the clock-power-zero analogue). -/
theorem log_power_dynamics {ε : ℝ} (N : AnnulusData P ε) (hc : N.clockPower = 1)
    (hm : N.statePower = 1) (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (curve : ℝ → Plane) (s : ℝ) (hsol : HasDerivAt curve (V.toFun (curve s)) s)
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) :
    HasDerivAt (fun t => clockAt P V (curve t))
      (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s)))) s ∧
    HasDerivAt (fun t => Real.log (stateAt P V (curve t)))
      (N.amplitude (A.parameter V) *
        N.factor.value (A.parameter V)
          (N.profiles.value (A.parameter V) (clockAt P V (curve s)) (stateAt P V (curve s))) 0 *
        P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s)))) s := by
  obtain ⟨hτd, hud⟩ := chartAlong_hasDerivAt P V hV curve s hsol hs
  set x := Fin.append (A.parameter V) (planeCoordinates (curve s)) with hx
  set τ := (chartAlong P V curve s).1
  set u := (chartAlong P V curve s).2
  set τ' := P.clockVelocity x
  set u' := fderiv ℝ (fun w : Plane =>
    (P.coordinate (Fin.append (A.parameter V) (planeCoordinates w))).2) (curve s)
    (V.toFun (curve s))
  set A₀ := N.amplitude (A.parameter V)
  set F := N.factor.value (A.parameter V)
    (N.profiles.value (A.parameter V) τ u) 0
  have hτpos : 0 < τ := by
    exact P.positive_clock x hs
  have hupos : 0 < u := by
    exact N.positive_state x hs
  have hclock : HasDerivAt (fun t => clockAt P V (curve t)) τ' s := by
    simpa [clockAt, chartAlong, τ', x] using hτd
  have hlog := hud.log hupos.ne'
  have hp : (fun j : Fin a => x (Fin.castAdd 2 j)) = A.parameter V := by
    rw [hx]
    funext j
    simp
  have hid := N.identity x hs
  simp only at hid
  rw [hp, Prod.mk.eta, hm, hc] at hid
  simp only [Rat.cast_one, Real.rpow_eq_pow, Real.rpow_one, zpow_one] at hid
  have hfi := P.field_identity (A.parameter V) (curve s) hs
  simp only at hfi
  rw [← hx, A.recovery V hV, hid] at hfi
  have hfield : τ * u' = τ' * A₀ * τ * u * F := by
    simpa [hx, chartAlong, τ, u, τ', A₀, F, u', mul_assoc] using hfi
  have hτ0 : τ ≠ 0 := hτpos.ne'
  have hu' : u' = τ' * A₀ * u * F := by
    apply mul_left_cancel₀ hτ0
    calc
      τ * u' = τ' * A₀ * τ * u * F := hfield
      _ = τ * (τ' * A₀ * u * F) := by ring
  have hderiv : u' / u = A₀ * F * τ' := by
    rw [hu']
    field_simp [hupos.ne']
  have hsecond := hlog.congr_deriv hderiv
  refine ⟨hclock, ?_⟩
  simpa [stateAt, clockAt, chartAlong, τ, u, τ', A₀, F] using hsecond

end Hilbert16.PowerAnnuli
