import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.ZeroNozero.LogPath
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# The factor argument along an actual path
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

/-
Proof sketch:
`boxArg N p y = Fin.append (Fin.append (N.factor.ordinary p) (N.profiles.value p y.1 1))
(fun _ => y.2)`; use `hasDerivAt_pi` coordinatewise (cases via `Fin.addCases`). Ordinary block:
constant. Profiles: `N.profiles.value p τ 1 j = b_j * τ ^ r_j * 1 ^ s_j` (`Real.one_rpow`),
derivative `b_j * (r_j * τ ^ (r_j - 1)) * τ'` (`HasDerivAt.rpow_const` with `0 < τ` from
`P.positive_clock`, and `(box_log_dynamics N hlam …).1`'s clock derivative, or
`chartAlong_hasDerivAt`), rewritten as `r_j * (b_j τ^{r_j}) * (τ'/τ)` (`Real.rpow_sub_one`).
Last slot: `(box_log_dynamics N hlam V hV curve s hsol hs).2.2`.
-/
/-- Along an actual path the factor argument moves in the clock direction:
ordinary block fixed, profiles `X_j' = r_j X_j ℓ'`, state `z' = B f ℓ'`, with
`ℓ' = τ'/τ`. -/
theorem boxArg_hasDerivAt {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {ε : ℝ} (N : TerminalBoxForm P ε) (hlam : N.clockPower = 0)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (s : ℝ)
    (hsol : HasDerivAt curve (V.toFun (curve s)) s)
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) :
    HasDerivAt (fun t => boxArg N (A.parameter V) (chartAlong P V curve t))
      (mkArg (0 : Space N.factor.ordinaryCount)
        (fun j => (N.profiles.clockPower j : ℝ) *
          N.profiles.value (A.parameter V) (chartAlong P V curve s).1 1 j *
          (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
            (chartAlong P V curve s).1))
        (N.amplitude (A.parameter V) * N.factor.value (A.parameter V)
            (N.profiles.value (A.parameter V) (chartAlong P V curve s).1 1)
            (chartAlong P V curve s).2 *
          (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
            (chartAlong P V curve s).1))) s := by
  let p := A.parameter V
  let τ : ℝ → ℝ := fun t => (chartAlong P V curve t).1
  let z : ℝ → ℝ := fun t => (chartAlong P V curve t).2
  let x := Fin.append p (planeCoordinates (curve s))
  have hτd := (chartAlong_hasDerivAt P V hV curve s hsol hs).1
  have hlog := box_log_dynamics N hlam V hV curve s hsol hs
  have hzd := hlog.2.2
  have hτpos : 0 < τ s := by
    exact P.positive_clock x hs
  have hbox : (fun t => boxArg N p (chartAlong P V curve t)) =
      (fun t => Fin.append (Fin.append (N.factor.ordinary p)
        (N.profiles.value p (τ t) 1)) (fun _ : Fin 1 => z t)) := by
    funext t
    rfl
  have hprof (j : Fin N.profiles.count) :
      HasDerivAt (fun t => N.profiles.value p (τ t) 1 j)
        ((N.profiles.clockPower j : ℝ) * N.profiles.value p (τ s) 1 j *
          (P.clockVelocity x / τ s)) s := by
    let q : ℝ := (N.profiles.clockPower j : ℝ)
    have hrpow : HasDerivAt (fun t => Real.rpow (τ t) q)
        (q * Real.rpow (τ s) (q - 1) * P.clockVelocity x) s := by
      exact (Real.hasDerivAt_rpow_const (x := τ s) (p := q)
        (Or.inl hτpos.ne')).comp s hτd
    have hmul : HasDerivAt (fun t => N.profiles.coefficient j p * Real.rpow (τ t) q)
        (N.profiles.coefficient j p *
          (q * Real.rpow (τ s) (q - 1) * P.clockVelocity x)) s := by
      exact hrpow.const_mul _
    have hval : N.profiles.value p (τ s) 1 j =
        N.profiles.coefficient j p * Real.rpow (τ s) q := by
      simp [ScalarProfiles.value, q, Real.one_rpow]
    have hpow : Real.rpow (τ s) (q - 1) = Real.rpow (τ s) q / τ s := by
      exact Real.rpow_sub_one hτpos.ne' q
    have hderiv : N.profiles.coefficient j p *
          (q * Real.rpow (τ s) (q - 1) * P.clockVelocity x) =
        q * N.profiles.value p (τ s) 1 j * (P.clockVelocity x / τ s) := by
      rw [hpow, hval]
      field_simp [hτpos.ne']
    rw [show (fun t => N.profiles.value p (τ t) 1 j) =
        (fun t => N.profiles.coefficient j p * Real.rpow (τ t) q) by
          funext t
          simp [ScalarProfiles.value, q, Real.one_rpow]]
    exact hmul.congr_deriv hderiv
  rw [hbox]
  simp only [mkArg]
  apply hasDerivAt_pi.mpr
  intro i
  refine Fin.addCases (fun i : Fin (N.factor.ordinaryCount + N.profiles.count) => ?_)
      (fun j : Fin 1 => ?_) i
  · refine Fin.addCases (fun i : Fin N.factor.ordinaryCount => ?_)
      (fun j : Fin N.profiles.count => ?_) i
    · simpa only [Fin.append_left, Fin.append_right, Pi.zero_apply] using
        (hasDerivAt_const s (N.factor.ordinary p i) :
          HasDerivAt (fun _ => N.factor.ordinary p i) 0 s)
    · simpa only [Fin.append_left, Fin.append_right, p, τ, x] using hprof j
  · simpa only [Fin.append_left, Fin.append_right, z] using hzd

end Hilbert16.BoxKernels
