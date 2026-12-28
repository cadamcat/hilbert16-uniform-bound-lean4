import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
/-!
# Uniform linearization near a simple zero (zero time exponent)

Let `g(ω, X, z)` be a bounded holomorphic function on a polydisc around a
real point `(ω₀, 0, ζ₀)`, real on real points, with `g(ω₀, 0, ζ₀) = 0` and
`|∂_z g(ω₀, 0, ζ₀)| ≥ m`. On polydiscs whose radii depend only on the bound,
the radius, the margin, the dimension and the finite list of admissible
rates, there are: the moving root `c(ω, X)`, the transverse coefficient
`b = ∂_z g(ω, X, c)`, its diagonal splitting `b = b̄ + D_r H` with
`D_r b̄ = 0` and `H(ω, 0) = 0`, the linearizer `ψ` with `ψ_z g = b ψ`, and the
remainder `g̃(ω, Y, v)` with `g̃(ω, 0, v) = 0` and
`g̃(ω, X e^{r H / b̄}, ψ) b = b̄ D_r ψ`. All are real on real points.
Source: 10-terminal.tex:100–121, 196–245.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric

variable {k r : ℕ}

/-- Replace the state slot of a complex factor argument. -/
def setStateC (w : ComplexSpace (k + r + 1)) (ζ : ℂ) : ComplexSpace (k + r + 1) :=
  Function.update w (Fin.last _) ζ

/-- Coordinatewise complex conjugation. -/
def conjC {n : ℕ} (w : ComplexSpace n) : ComplexSpace n := fun i => star (w i)

/-- Assemble a complex factor argument. -/
def mkArgC (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) : ComplexSpace (k + r + 1) :=
  Fin.append (Fin.append ω X) (fun _ : Fin 1 => z)

/-- Arguments with ordinary block within `ρ` of `ω₀` and profiles below `ρ`;
the state is free. -/
def baseBoxC (ω₀ : ComplexSpace k) (ρ : ℝ) : Set (ComplexSpace (k + r + 1)) :=
  {w | ‖argOrdC w - ω₀‖ < ρ ∧ ‖argProfC w‖ < ρ}

/-- The polydisc of radius `ρ` around `(ω₀, 0, ζ₀)`. -/
def polyC (ω₀ : ComplexSpace k) (ζ₀ : ℂ) (ρ : ℝ) : Set (ComplexSpace (k + r + 1)) :=
  {w | ‖argOrdC w - ω₀‖ < ρ ∧ ‖argProfC w‖ < ρ ∧ ‖w (Fin.last _) - ζ₀‖ < ρ}

/-- The rate Euler operator `D_r = Σ_j r_j X_j ∂_{X_j}` on the profile block. -/
def rateEuler (rt : Fin r → ℚ) (F : ComplexSpace (k + r + 1) → ℂ)
    (w : ComplexSpace (k + r + 1)) : ℂ :=
  ∑ j, (rt j : ℂ) * argProfC w j * coordDeriv (Fin.castAdd 1 (Fin.natAdd k j)) F w

/-- The state derivative `∂_z F`. -/
def stateDeriv (F : ComplexSpace (k + r + 1) → ℂ) (w : ComplexSpace (k + r + 1)) : ℂ :=
  deriv (fun ζ => F (setStateC w ζ)) (w (Fin.last _))

/-- The profile change `Y_j = X_j exp(r_j H / b̄)`. -/
def profChange (rt : Fin r → ℚ) (H B : ComplexSpace (k + r + 1) → ℂ)
    (w : ComplexSpace (k + r + 1)) : ComplexSpace r :=
  fun j => argProfC w j * Complex.exp ((rt j : ℂ) * H w / B w)

/-- Uniform linearized data of `g` around `(ω₀, 0, ζ₀)`: root branch on the
base box of radius `ρ₁`, unique within `4 ρ₂` of `ζ₀`; linearizer on the
state tube of radius `ρ₂` around the root; remainder on the polydisc
`‖ω - ω₀‖ < ρ₁`, `‖Y‖, |v| < ρ₂`, bounded by `M₁`; size constant `C₁`.
Source: 10-terminal.tex:100–121, 196–245. -/
structure ZeroLinearization (g : ComplexSpace (k + r + 1) → ℂ) (rt : Fin r → ℚ)
    (ω₀ : ComplexSpace k) (ζ₀ : ℂ) (ρ₁ ρ₂ M₁ C₁ : ℝ) where
  /-- The moving root `c(ω, X)`. -/
  root : ComplexSpace (k + r + 1) → ℂ
  root_read : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → root w = root w'
  root_analytic : AnalyticOnNhd ℂ root (baseBoxC ω₀ ρ₁)
  root_eq : ∀ w ∈ baseBoxC ω₀ ρ₁, g (setStateC w (root w)) = 0
  root_near : ∀ w ∈ baseBoxC ω₀ ρ₁, ‖root w - ζ₀‖ < ρ₂
  root_unique : ∀ w ∈ baseBoxC ω₀ ρ₁, ∀ ζ : ℂ, ‖ζ - ζ₀‖ < 4 * ρ₂ →
    g (setStateC w ζ) = 0 → ζ = root w
  /-- The invariant `b̄(ω, X)` and the potential `H(ω, X)`. -/
  bbar : ComplexSpace (k + r + 1) → ℂ
  pot : ComplexSpace (k + r + 1) → ℂ
  bbar_read : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → bbar w = bbar w'
  pot_read : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → pot w = pot w'
  bbar_analytic : AnalyticOnNhd ℂ bbar (baseBoxC ω₀ ρ₁)
  pot_analytic : AnalyticOnNhd ℂ pot (baseBoxC ω₀ ρ₁)
  bbar_ne : ∀ w ∈ baseBoxC ω₀ ρ₁, bbar w ≠ 0
  bbar_euler : ∀ w ∈ baseBoxC ω₀ ρ₁, rateEuler rt bbar w = 0
  /-- `D_r H = b - b̄` with `b = ∂_z g(ω, X, c)`. -/
  pot_euler : ∀ w ∈ baseBoxC ω₀ ρ₁,
    rateEuler rt pot w = stateDeriv g (setStateC w (root w)) - bbar w
  /-- The linearizer `ψ(ω, X, z)` on the state tube around the root. -/
  lin : ComplexSpace (k + r + 1) → ℂ
  lin_analytic : AnalyticOnNhd ℂ lin
    {w | w ∈ baseBoxC ω₀ ρ₁ ∧ ‖w (Fin.last _) - root w‖ < ρ₂}
  lin_eq : ∀ w, w ∈ baseBoxC ω₀ ρ₁ → ‖w (Fin.last _) - root w‖ < ρ₂ →
    stateDeriv lin w * g w = stateDeriv g (setStateC w (root w)) * lin w
  lin_regular : ∀ w, w ∈ baseBoxC ω₀ ρ₁ → ‖w (Fin.last _) - root w‖ < ρ₂ →
    stateDeriv lin w ≠ 0
  lin_size : ∀ w, w ∈ baseBoxC ω₀ ρ₁ → ‖w (Fin.last _) - root w‖ < ρ₂ →
    ‖lin w‖ ≤ C₁ * ‖w (Fin.last _) - root w‖
  prof_size : ∀ w ∈ baseBoxC ω₀ ρ₁, ‖profChange rt pot bbar w‖ ≤ C₁ * ‖argProfC w‖
  /-- The remainder `g̃(ω, Y, v)`. -/
  rem : BoundedAnalyticField (k + r + 1)
  rem_bound : rem.bound = M₁
  rem_room : polyC ω₀ 0 ρ₁ ∩ {w | ‖argProfC w‖ < ρ₂ ∧ ‖w (Fin.last _)‖ < ρ₂} ⊆ rem.domain
  rem_zero : ∀ w ∈ rem.domain, argProfC w = 0 → rem.value w = 0
  /-- `g̃(ω, X e^{rH/b̄}, ψ) · b = b̄ · D_r ψ` on the small part of the tube. -/
  rem_eq : ∀ w, w ∈ baseBoxC ω₀ ρ₁ → ‖w (Fin.last _) - root w‖ < ρ₂ / C₁ →
    ‖argProfC w‖ < ρ₂ / C₁ →
    rem.value (mkArgC (argOrdC w) (profChange rt pot bbar w) (lin w)) *
        stateDeriv g (setStateC w (root w)) = bbar w * rateEuler rt lin w
  /-- Reality on real points. -/
  root_real : ∀ x : Space (k + r + 1), complexify x ∈ baseBoxC ω₀ ρ₁ →
    (root (complexify x)).im = 0
  bbar_real : ∀ x : Space (k + r + 1), complexify x ∈ baseBoxC ω₀ ρ₁ →
    (bbar (complexify x)).im = 0
  pot_real : ∀ x : Space (k + r + 1), complexify x ∈ baseBoxC ω₀ ρ₁ →
    (pot (complexify x)).im = 0
  lin_real : ∀ x : Space (k + r + 1), complexify x ∈ baseBoxC ω₀ ρ₁ →
    ‖complexify x (Fin.last _) - root (complexify x)‖ < ρ₂ → (lin (complexify x)).im = 0

end Hilbert16.BoxKernels
