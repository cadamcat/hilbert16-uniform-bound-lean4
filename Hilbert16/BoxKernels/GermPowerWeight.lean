import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.LogSegment
import Hilbert16.BoxKernels.PowerReparam
import Hilbert16.BoxKernels.PowerWeight
import Hilbert16.Challenge
/-!
# Signed clock-power field along a reparameterized germ

Normalized logarithmic time turns the chart state into a solution of
`Z' = amplitude * σ * L * τ_e^λ * exp(-|λ| L s_e) * f(X(s), Z)`.
The sign `σ` is the sign of the logarithmic increment, `L` is its absolute
value, and `τ_e` is the dominant endpoint clock.
Source: 10-terminal.tex:180–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem power_weight_coefficient (amplitude lam u v s factor : ℝ) :
    amplitude * powerLengthSign u v * powerLogLength u v *
        Real.rpow (powerDominantClock lam u v) lam *
        Real.exp (-|lam| * powerLogLength u v * powerEndTime lam u v s) *
        factor =
      amplitude * (v - u) *
        Real.rpow (Real.exp (logSegment u v s)) lam *
        factor := by
  have hcore := (power_clock_weight_eq lam u v s).symm
  calc
    amplitude * powerLengthSign u v * powerLogLength u v *
          Real.rpow (powerDominantClock lam u v) lam *
          Real.exp (-|lam| * powerLogLength u v * powerEndTime lam u v s) *
          factor =
        amplitude *
            (powerLengthSign u v * powerLogLength u v *
              Real.rpow (powerDominantClock lam u v) lam *
              Real.exp (-|lam| * powerLogLength u v * powerEndTime lam u v s)) *
          factor := by ring
    _ = amplitude * ((v - u) * Real.rpow (Real.exp (logSegment u v s)) lam) *
          factor := by rw [hcore]
    _ = amplitude * (v - u) * Real.rpow (Real.exp (logSegment u v s)) lam *
          factor := by ring

/-- Along an endpoint germ, normalized logarithmic time turns the chart state
into a solution of `Z' = amplitude * σ * L * τ_e^λ * exp(-|λ| L s_e) * f`. -/
theorem germ_power_weight_hasDerivAt {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region) :
    let point : ℝ → Space (a + 2) :=
      fun s => Fin.append p (planeCoordinates (G.flow x s))
    let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
    let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
    let u : ℝ := Real.log (τ 0)
    let v : ℝ := Real.log (τ (G.time x))
    ∃ Z : ℝ → ℝ, Z 0 = z 0 ∧ Z 1 = z (G.time x) ∧
      ∀ s, s ∈ Icc (0 : ℝ) 1 →
        HasDerivAt Z
          (N.amplitude p * powerLengthSign u v * powerLogLength u v *
            Real.rpow (powerDominantClock (N.clockPower : ℝ) u v) (N.clockPower : ℝ) *
            Real.exp (-|(N.clockPower : ℝ)| * powerLogLength u v *
              powerEndTime (N.clockPower : ℝ) u v s) *
            N.factor.value p
              (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
                (fun j => N.profiles.coefficient j p) u v s)
              (Z s))
          s ∧
        ∃ t, t ∈ Icc (0 : ℝ) (G.time x) ∧ Z s = z t ∧
          N.profiles.value p (τ t) 1 =
            logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
              (fun j => N.profiles.coefficient j p) u v s := by
  let point : ℝ → Space (a + 2) :=
    fun s => Fin.append p (planeCoordinates (G.flow x s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
  let u : ℝ := Real.log (τ 0)
  let v : ℝ := Real.log (τ (G.time x))
  obtain ⟨Z, hZ0, hZ1, hZ⟩ :=
    germ_power_reparam_hasDerivAt N p G hp hx hroom
  refine ⟨Z, ?_, ?_, ?_⟩
  · simpa [point, τ, z, u, v] using hZ0
  · simpa [point, τ, z, u, v] using hZ1
  · intro s hs
    obtain ⟨hderiv, ⟨t, ht, hZt, hprof⟩⟩ := hZ s hs
    refine ⟨?_, t, ?_, ?_, ?_⟩
    · have hderiv' : HasDerivAt Z
          (N.amplitude p * (v - u) *
            Real.rpow (Real.exp (logSegment u v s)) (N.clockPower : ℝ) *
            N.factor.value p
              (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
                (fun j => N.profiles.coefficient j p) u v s)
              (Z s)) s := by
        simpa [point, τ, z, u, v] using hderiv
      rw [power_weight_coefficient]
      exact hderiv'
    · simpa [point, τ, z, u, v] using ht
    · simpa [point, τ, z, u, v] using hZt
    · simpa [point, τ, z, u, v] using hprof

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.power_weight_coefficient
#print axioms Hilbert16.BoxKernels.germ_power_weight_hasDerivAt
