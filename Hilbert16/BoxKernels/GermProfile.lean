import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.GermLogRatio
import Hilbert16.BoxKernels.GermNormalized
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.LogProfile
import Hilbert16.BoxKernels.LogSegment
import Hilbert16.Challenge
/-!
# Pure-time profiles along an endpoint germ

At each instant of a germ interval, the chart clock lies on the affine
segment between the endpoint logarithms. A pure-time profile is the
exponential of that segment, and the zero-power chart state has derivative
`amplitude * Δ * f(X(s), z) * s'`.
Source: 09-subdivision.tex:148–158; 10-terminal.tex:146–173.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The normalized ratio of a germ lies on the logarithmic segment between
its endpoint clocks. -/
theorem germ_log_clock_on_segment (P : ScalarIdentityPiece A) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region)
    (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) (G.time x)) :
    let point : ℝ → Space (a + 2) :=
      fun s => Fin.append p (planeCoordinates (G.flow x s))
    let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
    let u : ℝ := Real.log (τ 0)
    let v : ℝ := Real.log (τ (G.time x))
    let ratio : ℝ := (Real.log (τ t) - u) / (v - u)
    v ≠ u ∧ logSegment u v ratio = Real.log (τ t) := by
  let point : ℝ → Space (a + 2) :=
    fun s => Fin.append p (planeCoordinates (G.flow x s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let u : ℝ := Real.log (τ 0)
  let v : ℝ := Real.log (τ (G.time x))
  let ratio : ℝ := (Real.log (τ t) - u) / (v - u)
  have hΔ : v ≠ u := by
    simpa [v, u, τ, point] using germ_clock_log_ne P p G hp hx hroom
  have hs : ratio = (Real.log (τ t) - u) / (v - u) := rfl
  exact ⟨hΔ, logSegment_of_ratio u v ratio (Real.log (τ t)) hΔ hs⟩

/-- A pure-time profile at a germ instant is the exponential of the
logarithmic segment at the normalized clock ratio. -/
theorem germ_zero_power_profile_on_segment {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (G.time x)) :
    let point : ℝ → Space (a + 2) :=
      fun s => Fin.append p (planeCoordinates (G.flow x s))
    let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
    let u : ℝ := Real.log (τ 0)
    let v : ℝ := Real.log (τ (G.time x))
    let ratio : ℝ := (Real.log (τ t) - u) / (v - u)
    N.profiles.value p (τ t) 1 =
      logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
        (fun j => N.profiles.coefficient j p) u v ratio := by
  let point : ℝ → Space (a + 2) :=
    fun s => Fin.append p (planeCoordinates (G.flow x s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let u : ℝ := Real.log (τ 0)
  let v : ℝ := Real.log (τ (G.time x))
  let ratio : ℝ := (Real.log (τ t) - u) / (v - u)
  have hclock := germ_log_clock_on_segment P p G hp hx hroom t ht
  have hseg : logSegment u v ratio = Real.log (τ t) := by
    simpa [point, τ, u, v, ratio] using hclock.2
  have hτ : 0 < τ t := P.positive_clock (point t) (hroom t ht)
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

/-- In physical time, the zero-power chart state along a germ has derivative
`amplitude * Δ * f(X(s), z) * s'`, with `X(s)` the logarithmic segment. -/
theorem germ_zero_power_segment_hasDerivAt {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (G.time x)) :
    let point : ℝ → Space (a + 2) :=
      fun s => Fin.append p (planeCoordinates (G.flow x s))
    let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
    let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
    let u : ℝ := Real.log (τ 0)
    let v : ℝ := Real.log (τ (G.time x))
    let ratio : ℝ := (Real.log (τ t) - u) / (v - u)
    HasDerivAt z
      (N.amplitude p * (v - u) *
        N.factor.value p
          (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
            (fun j => N.profiles.coefficient j p) u v ratio)
          (z t) *
        (P.clockVelocity (point t) / τ t / (v - u))) t := by
  let point : ℝ → Space (a + 2) :=
    fun s => Fin.append p (planeCoordinates (G.flow x s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
  let u : ℝ := Real.log (τ 0)
  let v : ℝ := Real.log (τ (G.time x))
  let ratio : ℝ := (Real.log (τ t) - u) / (v - u)
  have hprof := germ_zero_power_profile_on_segment N p G hp hx hroom t ht
  have hz :=
    (germ_zero_power_normalized_hasDerivAt N hpow p G hp hx hroom t ht).2.2.2.2
  simpa [point, τ, z, u, v, ratio, hprof] using hz

#print axioms germ_log_clock_on_segment
#print axioms germ_zero_power_profile_on_segment
#print axioms germ_zero_power_segment_hasDerivAt

end Hilbert16.BoxKernels
