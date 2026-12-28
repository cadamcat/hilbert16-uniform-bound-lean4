import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.LogSegment
import Hilbert16.BoxKernels.NozeroNormalized
import Hilbert16.Challenge
/-!
# Pure-time profiles along a logarithmic clock segment

On a subarc the chart clock satisfies
`log τ(t) = (1 - s) log τ(start) + s log τ(finish)` at the normalized ratio
`s`. A pure-time profile is therefore the exponential segment
`X_j(s) = c_j exp(r_j log τ(t))`.
Source: 10-terminal.tex:146–173.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The affine segment recovers a value from its normalized ratio. -/
theorem logSegment_of_ratio (u v s τ : ℝ) (hΔ : v ≠ u)
    (hs : s = (τ - u) / (v - u)) : logSegment u v s = τ := by
  have hsub : v - u ≠ 0 := sub_ne_zero.mpr hΔ
  have hlin : logSegment u v s = u + s * (v - u) := by
    simp [logSegment]
    ring
  have hcancel : (τ - u) / (v - u) * (v - u) = τ - u := div_mul_cancel₀ _ hsub
  rw [hlin, hs, hcancel]
  ring

/-- The normalized ratio of an actual subarc lies on the logarithmic segment
between its endpoint clocks. -/
theorem nozero_log_clock_on_segment {P : ScalarIdentityPiece A}
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (subarc : ScalarSubarc P V curve start finish) (t : ℝ) (_ht : t ∈ Icc start finish) :
    let point : ℝ → Space (a + 2) :=
      fun s => Fin.append (A.parameter V) (planeCoordinates (curve s))
    let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
    let u : ℝ := Real.log (τ start)
    let v : ℝ := Real.log (τ finish)
    let ratio : ℝ := (Real.log (τ t) - u) / (v - u)
    v ≠ u ∧ logSegment u v ratio = Real.log (τ t) := by
  let p := A.parameter V
  let point : ℝ → Space (a + 2) := fun s => Fin.append p (planeCoordinates (curve s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let u : ℝ := Real.log (τ start)
  let v : ℝ := Real.log (τ finish)
  let ratio : ℝ := (Real.log (τ t) - u) / (v - u)
  have hΔ : v ≠ u := by
    simpa [v, u, τ, point, p] using nozero_clock_log_ne P subarc
  have hs : ratio = (Real.log (τ t) - u) / (v - u) := rfl
  exact ⟨hΔ, logSegment_of_ratio u v ratio (Real.log (τ t)) hΔ hs⟩

/-- A pure-time profile at a subarc instant is the exponential of the
logarithmic segment at the normalized clock ratio. -/
theorem nozero_zero_power_profile_on_segment {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (subarc : ScalarSubarc P V curve start finish) (t : ℝ) (ht : t ∈ Icc start finish) :
    let point : ℝ → Space (a + 2) :=
      fun s => Fin.append (A.parameter V) (planeCoordinates (curve s))
    let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
    let u : ℝ := Real.log (τ start)
    let v : ℝ := Real.log (τ finish)
    let ratio : ℝ := (Real.log (τ t) - u) / (v - u)
    N.profiles.value (A.parameter V) (τ t) 1 =
      logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
        (fun j => N.profiles.coefficient j (A.parameter V)) u v ratio := by
  let p := A.parameter V
  let point : ℝ → Space (a + 2) := fun s => Fin.append p (planeCoordinates (curve s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let u : ℝ := Real.log (τ start)
  let v : ℝ := Real.log (τ finish)
  let ratio : ℝ := (Real.log (τ t) - u) / (v - u)
  have hclock := nozero_log_clock_on_segment (P := P) subarc t ht
  have hseg : logSegment u v ratio = Real.log (τ t) := by
    simpa [point, τ, u, v, ratio, p] using hclock.2
  have hτ : 0 < τ t := P.positive_clock (point t) (subarc.admissible t ht)
  funext j
  have hstate : N.profiles.statePower j = 0 := N.pure_time j
  have hrpow : Real.rpow (τ t) (N.profiles.clockPower j : ℝ) =
      Real.exp (Real.log (τ t) * (N.profiles.clockPower j : ℝ)) := by
    simpa [Real.rpow_eq_pow] using Real.rpow_def_of_pos hτ (N.profiles.clockPower j : ℝ)
  calc
    (N.profiles.value p (τ t) 1) j
        = N.profiles.coefficient j p * Real.rpow (τ t) (N.profiles.clockPower j : ℝ) *
            Real.rpow (1 : ℝ) (N.profiles.statePower j : ℝ) := rfl
    _ = N.profiles.coefficient j p * Real.rpow (τ t) (N.profiles.clockPower j : ℝ) := by
      simp [hstate, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero, mul_one]
    _ = N.profiles.coefficient j p *
          Real.exp ((N.profiles.clockPower j : ℝ) * logSegment u v ratio) := by
      rw [hrpow]
      congr 1
      rw [mul_comm, hseg]
    _ = logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
          (fun j => N.profiles.coefficient j p) u v ratio j := rfl

/-- In physical time, the zero-power chart state has derivative
`amplitude * Δ * f(X(s), z) * s'`, with `X(s)` the logarithmic segment. -/
theorem nozero_zero_power_segment_hasDerivAt {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (subarc : ScalarSubarc P V curve start finish) (t : ℝ) (ht : t ∈ Icc start finish) :
    let point : ℝ → Space (a + 2) :=
      fun s => Fin.append (A.parameter V) (planeCoordinates (curve s))
    let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
    let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
    let u : ℝ := Real.log (τ start)
    let v : ℝ := Real.log (τ finish)
    let ratio : ℝ := (Real.log (τ t) - u) / (v - u)
    HasDerivAt z
      (N.amplitude (A.parameter V) * (v - u) *
        N.factor.value (A.parameter V)
          (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
            (fun j => N.profiles.coefficient j (A.parameter V)) u v ratio)
          (z t) *
        (P.clockVelocity (point t) / τ t / (v - u))) t := by
  let p := A.parameter V
  let point : ℝ → Space (a + 2) := fun s => Fin.append p (planeCoordinates (curve s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
  let u : ℝ := Real.log (τ start)
  let v : ℝ := Real.log (τ finish)
  let ratio : ℝ := (Real.log (τ t) - u) / (v - u)
  have hprof := nozero_zero_power_profile_on_segment N subarc t ht
  have hz := (nozero_zero_power_normalized_hasDerivAt N hpow subarc t ht).2.2.2.2
  simpa [p, point, τ, z, u, v, ratio, hprof] using hz

#print axioms logSegment_of_ratio
#print axioms nozero_log_clock_on_segment
#print axioms nozero_zero_power_profile_on_segment
#print axioms nozero_zero_power_segment_hasDerivAt

end Hilbert16.BoxKernels
