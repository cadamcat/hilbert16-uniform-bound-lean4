import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# The factor argument along an actual path, any time exponent
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

/-
Proof sketch:
As `boxArg_hasDerivAt` (SimpleZero/FormProof/Pending/BoxArgPath.lean), with
`box_chart_dynamics N V hV curve s hsol hs` in place of `box_log_dynamics`:
`boxArg N p y = Fin.append (Fin.append (N.factor.ordinary p) (N.profiles.value p y.1 1))
(fun _ => y.2)`; `hasDerivAt_pi` coordinatewise (`Fin.addCases`). Ordinary block constant;
profile `j`: `b_j τ^{r_j}` has derivative `b_j r_j τ^{r_j - 1} τ'` (`HasDerivAt.rpow_const`,
`0 < τ` by `P.positive_clock`), rewritten as `r_j X_j (τ'/τ)` (`Real.rpow_sub_one`); state:
`(box_chart_dynamics …).2.2`, reordered by `ring`.
-/
/-- Along an actual path the factor argument moves in the clock direction:
ordinary block fixed, profiles `X_j' = r_j X_j ℓ'`, state `z' = B τ^λ f ℓ'`,
with `ℓ' = τ'/τ`. -/
theorem boxArg_hasDerivAt_pow {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (s : ℝ)
    (hsol : HasDerivAt curve (V.toFun (curve s)) s)
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) :
    HasDerivAt (fun t => boxArg N (A.parameter V) (chartAlong P V curve t))
      (mkArg (0 : Space N.factor.ordinaryCount)
        (fun j => (N.profiles.clockPower j : ℝ) *
          N.profiles.value (A.parameter V) (chartAlong P V curve s).1 1 j *
          (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
            (chartAlong P V curve s).1))
        (N.amplitude (A.parameter V) *
            Real.rpow (chartAlong P V curve s).1 (N.clockPower : ℝ) *
            N.factor.value (A.parameter V)
            (N.profiles.value (A.parameter V) (chartAlong P V curve s).1 1)
            (chartAlong P V curve s).2 *
          (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
            (chartAlong P V curve s).1))) s := by
  let p := A.parameter V
  let x := Fin.append p (planeCoordinates (curve s))
  let τ := (chartAlong P V curve s).1
  let ℓ := P.clockVelocity x / τ
  have hdyn := box_chart_dynamics N V hV curve s hsol hs
  have hτ : 0 < τ := by
    dsimp [τ, x, p]
    exact P.positive_clock _ hs
  have harg : ∀ t,
      boxArg N p (chartAlong P V curve t) =
        mkArg (N.factor.ordinary p)
          (fun j => N.profiles.coefficient j p *
            Real.rpow (chartAlong P V curve t).1 (N.profiles.clockPower j : ℝ))
          (chartAlong P V curve t).2 := by
    intro t
    change Fin.append (Fin.append (N.factor.ordinary p)
        (N.profiles.value p (chartAlong P V curve t).1 1))
        (fun _ : Fin 1 => (chartAlong P V curve t).2) = _
    have hv : N.profiles.value p (chartAlong P V curve t).1 1 =
        (fun j => N.profiles.coefficient j p *
          Real.rpow (chartAlong P V curve t).1 (N.profiles.clockPower j : ℝ)) := by
      funext j
      simp [ScalarProfiles.value, Real.one_rpow]
    rw [hv]
    rfl
  have hprof : ∀ j : Fin N.profiles.count,
      HasDerivAt
        (fun t => N.profiles.coefficient j p *
          Real.rpow (chartAlong P V curve t).1 (N.profiles.clockPower j : ℝ))
        ((N.profiles.clockPower j : ℝ) *
          (N.profiles.coefficient j p * Real.rpow τ (N.profiles.clockPower j : ℝ)) * ℓ) s := by
    intro j
    let q : ℝ := (N.profiles.clockPower j : ℝ)
    have hrp : HasDerivAt (fun t => Real.rpow (chartAlong P V curve t).1 q)
        (q * Real.rpow τ (q - 1) * P.clockVelocity x) s := by
      exact (Real.hasDerivAt_rpow_const (x := τ) (p := q) (Or.inl hτ.ne')).comp s hdyn.1
    have hscaled := hrp.const_mul (N.profiles.coefficient j p)
    have hpow : Real.rpow τ (q - 1) = Real.rpow τ q / τ := by
      rw [Real.rpow_eq_pow, Real.rpow_eq_pow, Real.rpow_sub hτ, Real.rpow_one]
    have hderiv : N.profiles.coefficient j p *
        (q * Real.rpow τ (q - 1) * P.clockVelocity x) =
        q * (N.profiles.coefficient j p * Real.rpow τ q) * ℓ := by
      rw [hpow]
      dsimp [ℓ]
      field_simp
    simpa only [q] using hscaled.congr_deriv hderiv
  have hfun :
      (fun t => boxArg N p (chartAlong P V curve t)) =
        (fun t => mkArg (N.factor.ordinary p)
          (fun j => N.profiles.coefficient j p *
            Real.rpow (chartAlong P V curve t).1 (N.profiles.clockPower j : ℝ))
          (chartAlong P V curve t).2) := funext harg
  rw [hfun]
  apply hasDerivAt_pi.mpr
  intro i
  refine Fin.addCases (m := N.factor.ordinaryCount + N.profiles.count) (n := 1)
    (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (m := N.factor.ordinaryCount) (n := N.profiles.count)
      (fun i => ?_) (fun j => ?_) i
    · simpa [mkArg] using (hasDerivAt_const s (N.factor.ordinary p i))
    · simpa [mkArg, p, τ, ℓ, ScalarProfiles.value, Real.one_rpow] using hprof j
  · fin_cases i
    have hstate := hdyn.2.2
    have hcomm :
        P.clockVelocity x / τ *
          (N.amplitude p * Real.rpow τ (N.clockPower : ℝ) *
            N.factor.value p (N.profiles.value p τ 1) (chartAlong P V curve s).2) =
        N.amplitude p * Real.rpow τ (N.clockPower : ℝ) *
          N.factor.value p (N.profiles.value p τ 1) (chartAlong P V curve s).2 *
            (P.clockVelocity x / τ) := by
      ring
    have hstate' := hstate.congr_deriv hcomm
    simpa [mkArg, p, τ, x] using hstate'

end Hilbert16.BoxKernels
