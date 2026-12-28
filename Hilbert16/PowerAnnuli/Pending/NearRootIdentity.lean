import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.NearRootBase
import Hilbert16.PowerAnnuli.SwapBase
import Hilbert16.ScalarSubdivision.StateScaling
import Hilbert16.ScalarSubdivision.StateScalingGeometry
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# The scalar identity of the near-root box

In the coordinates `(T, z = U/(kT))` the scalar field is
`z_{log T} = F(O, X) - z`, and `X_j = (Y_j + χ'_j) z^{β_j}` on the diagonal.
Source: 10-terminal.tex:404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC)
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/- Proof sketch. Let `k = N.amplitude p > 0`, `T, U > 0`, `z = U/(kT)`,
`q = stateScalingCoordinate P (nearRootScale N) x = (T, z)` (`stateScaling`).
`stateScalingScalar`: `P.scalar p (stateScalingInverse _ q) / (kT) - T * k / (kT) * z`
(`deriv` of `fun τ => k * τ` is `k`), and `stateScalingInverse (nearRootScale N p) q
= P.coordinate x` (`stateScaling_leftInverse`). By `N.identity x hx.1` with `hc`,
`hm`: `P.scalar p (T, U) = k * T * F`, `F = N.factor.value p X 0`, `X = N.profiles.value p T U`.
So the left side is `F - z`. Right side: `1 * T ^ 0 = 1`; `nearRootValue` at the real
point is `N.factor.field.value (nearRootArg ...) - z`; `nearRootArg` of the
complexified argument is the complexification of `N.factor.arguments p X 0`:
ordinary block `s₀⁻¹ * (s₀ * ω) = ω` (`hs₀`), profile entries
`(Y_j + χ'_j) * z ^ β_j = X_j` (exactly one of `Y_j`, `χ'_j` is `nrCoef * T ^ rate`,
the other `0`; `Real.rpow` algebra as in `nearRoot_profile_bound`;
`Complex.ofReal_cpow` for the complex power of `z > 0`), state `0`. Take real parts. -/
theorem nearRoot_identity (N : AnnulusData P ε) (hc : N.clockPower = 1) (hm : N.statePower = 0)
    {ρ₀ s₀ : ℝ} (hs₀ : s₀ ≠ 0) :
    ∀ x ∈ P.region ∩ nearRootSet N ρ₀,
      stateScalingScalar P (nearRootScale N) (fun j => x (Fin.castAdd 2 j))
          (stateScalingCoordinate P (nearRootScale N) x) =
        1 * Real.rpow (stateScalingCoordinate P (nearRootScale N) x).1 ((0 : ℚ) : ℝ) *
          (nearRootValue N s₀ (complexify (Fin.append (Fin.append
            (nearRootOrdinary N s₀ (fun j => x (Fin.castAdd 2 j)))
            ((nearRootProfiles N).value (fun j => x (Fin.castAdd 2 j))
              (stateScalingCoordinate P (nearRootScale N) x).1 1))
            (fun _ : Fin 1 => (stateScalingCoordinate P (nearRootScale N) x).2)))).re := by
  intro x hx
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let τ : ℝ := (P.coordinate x).1
  let u : ℝ := (P.coordinate x).2
  let k : ℝ := N.amplitude p
  let z : ℝ := u / (k * τ)
  let X : Space N.profiles.count := N.profiles.value p τ u
  have hp : (fun j => x (Fin.castAdd 2 j)) = p := rfl
  have hτ : 0 < τ := by simpa [τ] using P.positive_clock x hx.1
  have hu : 0 < u := by simpa [u] using N.positive_state x hx.1
  have hk : 0 < k := by simpa [k, p] using hx.2.1
  have hkt : 0 < k * τ := mul_pos hk hτ
  have hz : 0 < z := div_pos hu hkt
  have hs : nearRootScale N p τ ≠ 0 := by
    change k * τ ≠ 0
    exact mul_ne_zero hk.ne' hτ.ne'
  have hcoord : stateScalingCoordinate P (nearRootScale N) x = (τ, z) := by
    simp [stateScalingCoordinate, stateScaling, nearRootScale, p, τ, u, k, z]
  have hq : (τ, z) = stateScaling (nearRootScale N p) (P.coordinate x) := by
    simpa [stateScalingCoordinate] using hcoord.symm
  have hN := N.identity x hx.1
  change P.scalar p (τ, u) = N.amplitude p * Real.rpow τ (N.clockPower : ℝ) *
    u ^ N.statePower * N.factor.value p (N.profiles.value p τ u) 0 at hN
  rw [hc, hm] at hN
  simp only [Rat.cast_one, zpow_zero, mul_one] at hN
  have hN' : P.scalar p (τ, u) = k * τ * N.factor.value p X 0 := by
    simpa [k, X] using hN
  have hscalar : stateScalingScalar P (nearRootScale N) p (τ, z) =
      N.factor.value p X 0 - z := by
    rw [hq, stateScalingScalar]
    rw [stateScaling_leftInverse (nearRootScale N p) (P.coordinate x) hs]
    change P.scalar p (τ, u) / (k * τ) -
      τ * deriv (fun t : ℝ => k * t) τ / (k * τ) * z = _
    rw [hN']
    rw [show deriv (fun t : ℝ => k * t) τ = k from deriv_const_mul_id k]
    field_simp [hkt.ne', z]
  have hprofile : ∀ j,
      ((nearRootProfiles N).value p τ 1 j +
        (if nrRate N j = 0 then nrCoef N j p else 0)) *
          Real.rpow z (N.profiles.statePower j : ℝ) = N.profiles.value p τ u j := by
    intro j
    let β : ℝ := (N.profiles.statePower j : ℝ)
    have hbase : (nearRootProfiles N).value p τ 1 j +
        (if nrRate N j = 0 then nrCoef N j p else 0) =
        nrCoef N j p * Real.rpow τ (nrRate N j : ℝ) := by
      by_cases hr : nrRate N j = 0
      · simp [nearRootProfiles, ScalarProfiles.value, hr]
      · simp [nearRootProfiles, ScalarProfiles.value, hr]
    rw [hbase]
    dsimp [nrCoef, ScalarProfiles.value]
    have hrate : (nrRate N j : ℝ) =
        (N.profiles.clockPower j : ℝ) + β := by
      simp [nrRate, β]
    rw [hrate, Real.rpow_add hτ, Real.div_rpow hu.le hkt.le,
      Real.mul_rpow hk.le hτ.le]
    have hkβ : Real.rpow k β ≠ 0 := (Real.rpow_pos_of_pos hk β).ne'
    have hτβ : Real.rpow τ β ≠ 0 := (Real.rpow_pos_of_pos hτ β).ne'
    rw [div_eq_mul_inv]
    field_simp [hkβ, hτβ]
    <;> ring
  let Y : Space N.profiles.count := fun j =>
    (nearRootProfiles N).value p τ 1 j
  let v : Space (nrOrdCount N + N.profiles.count + 1) :=
    Fin.append (Fin.append (nearRootOrdinary N s₀ p)
      Y) (fun _ : Fin 1 => z)
  have hOrd : ∀ i, (s₀⁻¹ : ℂ) •
      argOrdC (complexify v) (Fin.castAdd N.profiles.count i) =
        (N.factor.ordinary p i : ℂ) := by
    intro i
    simp [argOrdC, complexify, v, Y, nearRootOrdinary, Fin.append_left,
      smul_eq_mul, Complex.ofReal_mul, hs₀]
  have hProf : ∀ j, argProfC (complexify v) j = (Y j : ℂ) := by
    intro j
    simp [argProfC, complexify, v, Y, Fin.append_left, Fin.append_right]
  have hOrdProf : ∀ j,
      argOrdC (complexify v) (Fin.natAdd N.factor.ordinaryCount j) =
        ((if nrRate N j = 0 then nrCoef N j p else 0) : ℂ) := by
    intro j
    by_cases hr : nrRate N j = 0
    · simp [argOrdC, complexify, v, Y, nearRootOrdinary, Fin.append_left,
        Fin.append_right, hr]
    · simp [argOrdC, complexify, v, Y, nearRootOrdinary, Fin.append_left,
        Fin.append_right, hr]
  have hstateC : (complexify v) (Fin.last _) = (z : ℂ) := by
    rw [show Fin.last _ = Fin.natAdd _ (0 : Fin 1) by rfl]
    simp [complexify, v, Y, Fin.append_right]
  have harg : nearRootArg N s₀ (complexify v) =
      complexify (N.factor.arguments p X 0) := by
    ext i
    refine Fin.addCases (fun m => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun m => ?_) (fun j => ?_) m
      · simpa [nearRootArg, complexify, WeakFactor.arguments,
          Fin.append_left, Fin.append_right] using hOrd m
      · simp only [nearRootArg, Fin.append_left, Fin.append_right,
          WeakFactor.arguments]
        rw [hProf j, hOrdProf j, hstateC]
        have hpj :
            (Y j + (if nrRate N j = 0 then nrCoef N j p else 0)) *
                Real.rpow z (N.profiles.statePower j : ℝ) = X j := by
          simpa [Y] using hprofile j
        by_cases hr : nrRate N j = 0
        · simpa [hr, Complex.ofReal_add, Complex.ofReal_mul,
            Complex.ofReal_cpow hz.le, complexify, WeakFactor.arguments,
            Fin.append_left, Fin.append_right] using congrArg Complex.ofReal hpj
        · simpa [hr, Complex.ofReal_add, Complex.ofReal_mul,
            Complex.ofReal_cpow hz.le, complexify, WeakFactor.arguments,
            Fin.append_left, Fin.append_right] using congrArg Complex.ofReal hpj
    · have hl : l = 0 := Subsingleton.elim _ _
      subst l
      simp [nearRootArg, v, Y, WeakFactor.arguments,
        complexify, Fin.append_right]
  have hstateRe : ((complexify v) (Fin.last _)).re = z := by rw [hstateC]; simp
  have hvalue : (nearRootValue N s₀ (complexify v)).re =
      N.factor.value p X 0 - z := by
    rw [nearRootValue, harg]
    simp only [Complex.sub_re]
    rw [hstateRe]
    rfl
  rw [hcoord]
  change stateScalingScalar P (nearRootScale N) p (τ, z) =
    1 * Real.rpow τ ((0 : ℚ) : ℝ) * (nearRootValue N s₀ (complexify v)).re
  rw [hscalar, hvalue]
  simp

end Hilbert16.PowerAnnuli
