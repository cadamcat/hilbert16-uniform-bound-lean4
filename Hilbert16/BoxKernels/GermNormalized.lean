import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.GermChartDerivative
import Hilbert16.BoxKernels.GermLogRatio
import Hilbert16.Challenge
/-!
# Normalized logarithmic derivative along an endpoint germ

On a germ interval that stays in the scalar region, the ratio
`s = (log τ - log τ(0)) / Δ` runs from `0` to `1`, and the zero-power
chart state has derivative `amplitude * Δ * factor * s'`.
Source: 09-subdivision.tex:148–158; 10-terminal.tex:146–173.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The normalized logarithmic clock of a germ runs from `0` to `1`, and the
chart state has derivative `amplitude * Δ * factor * s'`. -/
theorem germ_zero_power_normalized_hasDerivAt {P : ScalarIdentityPiece A} {ε : ℝ}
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
    let Δ : ℝ := Real.log (τ (G.time x)) - Real.log (τ 0)
    let ratio : ℝ → ℝ := fun s => (Real.log (τ s) - Real.log (τ 0)) / Δ
    let factor : ℝ → ℝ := fun s =>
      N.factor.value p (N.profiles.value p (τ s) 1) (z s)
    Δ ≠ 0 ∧ ratio 0 = 0 ∧ ratio (G.time x) = 1 ∧
      HasDerivAt ratio (P.clockVelocity (point t) / τ t / Δ) t ∧
      HasDerivAt z
        (N.amplitude p * Δ * factor t *
          (P.clockVelocity (point t) / τ t / Δ)) t := by
  let point : ℝ → Space (a + 2) :=
    fun s => Fin.append p (planeCoordinates (G.flow x s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
  let Δ : ℝ := Real.log (τ (G.time x)) - Real.log (τ 0)
  let ratio : ℝ → ℝ := fun s => (Real.log (τ s) - Real.log (τ 0)) / Δ
  let factor : ℝ → ℝ := fun s =>
    N.factor.value p (N.profiles.value p (τ s) 1) (z s)
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr <| by
    simpa [Δ, τ, point] using germ_clock_log_ne P p G hp hx hroom
  have hlog := germ_clock_log_hasDerivAt P p G hp hx ht (hroom t ht)
  have hratio : HasDerivAt ratio (P.clockVelocity (point t) / τ t / Δ) t := by
    have hsub := hlog.sub_const (Real.log (τ 0))
    have hdiv := hsub.div_const Δ
    simpa [ratio, τ, point, Δ] using hdiv
  have hstart : ratio 0 = 0 := by simp [ratio]
  have hfinish : ratio (G.time x) = 1 := by
    unfold ratio
    exact div_self hΔ
  have hstate :=
    germ_zero_power_state_hasDerivAt N hpow p G hp hx ht (hroom t ht)
  have hcoeff :
      N.amplitude p * Δ * factor t * (P.clockVelocity (point t) / τ t / Δ) =
        P.clockVelocity (point t) / τ t * N.amplitude p * factor t := by
    have hcancel : Δ * (P.clockVelocity (point t) / τ t / Δ) =
        P.clockVelocity (point t) / τ t := by
      simpa [div_eq_mul_inv, mul_assoc] using
        mul_div_cancel₀ (P.clockVelocity (point t) / τ t) hΔ
    calc
      N.amplitude p * Δ * factor t * (P.clockVelocity (point t) / τ t / Δ)
          = N.amplitude p * factor t *
              (Δ * (P.clockVelocity (point t) / τ t / Δ)) := by ring
      _ = N.amplitude p * factor t * (P.clockVelocity (point t) / τ t) := by rw [hcancel]
      _ = P.clockVelocity (point t) / τ t * N.amplitude p * factor t := by ring
  have hz : HasDerivAt z
      (N.amplitude p * Δ * factor t * (P.clockVelocity (point t) / τ t / Δ)) t := by
    simpa [z, point, τ, factor, hcoeff] using hstate
  refine ⟨hΔ, hstart, hfinish, hratio, hz⟩

#print axioms germ_zero_power_normalized_hasDerivAt

end Hilbert16.BoxKernels
