import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
/-!
# Additive action data near a simple zero (nonzero time exponent)

Let `c(ω, X)` be the moving root of a bounded holomorphic `g(ω, X, z)` and
`ψ` its linearizer, `b = ∂_z g(ω, X, c)`. For a time exponent `λ ≠ 0` the
diagonal inversion `b = (λ + D_r) H + R` with `D_r R = -λ R` and `R(ω, 0) = 0`,
the shift `h` solving `H = H₀ h^λ + R log h` near `1` with `H₀ = H(ω, 0)`, the
profile change `Y_j = X_j h^{r_j}`, the ratio `R / (λ H₀ h^λ)` and the
additive remainder `ĝ(ω, (Y, R / (λ H₀ h^λ)), v)` with
`ĝ · λ b = (λ H₀ h^λ + R) D_r ψ` are the complex data of the additive action
form. All are real on real points.
Source: 10-terminal.tex:196–218, 266–316.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric

variable {k r : ℕ}

/-- The argument with the same ordinary block and state and zero profiles. -/
def zeroProfC (w : ComplexSpace (k + r + 1)) : ComplexSpace (k + r + 1) :=
  mkArgC (argOrdC w) 0 (w (Fin.last _))

/-- The profile change `Y_j = X_j h^{r_j}`. -/
def shiftProf (rt : Fin r → ℚ) (h : ComplexSpace (k + r + 1) → ℂ)
    (w : ComplexSpace (k + r + 1)) : ComplexSpace r :=
  fun j => argProfC w j * h w ^ ((rt j : ℚ) : ℂ)

/-- The ratio `γ / w = R / (λ H₀ h^λ)`. -/
def ratioC (lam : ℚ) (pot rest h : ComplexSpace (k + r + 1) → ℂ)
    (w : ComplexSpace (k + r + 1)) : ℂ :=
  rest w / ((lam : ℂ) * pot (zeroProfC w) * h w ^ ((lam : ℚ) : ℂ))

/-- Uniform additive action data of `g` with root `root` and linearizer
`lin` around `(ω₀, 0)`: the potential `H`, the resonant part `R` and the
shift `h` on the base box of radius `ρ₁`; the remainder `ĝ` on the polydisc
`‖ω - ω₀‖ < ρ₁`, `‖(Y, γ/w)‖, |v| < ρ₃`, bounded by `M`; size constant `C`.
Source: 10-terminal.tex:266–316. -/
structure NonzeroLinearization (g : ComplexSpace (k + r + 1) → ℂ) (rt : Fin r → ℚ) (lam : ℚ)
    (ω₀ : ComplexSpace k) (root lin : ComplexSpace (k + r + 1) → ℂ) (ρ₁ ρ₃ M C : ℝ) where
  /-- The potential `H(ω, X)`, the resonant part `R(ω, X)` and the shift `h(ω, X)`. -/
  pot : ComplexSpace (k + r + 1) → ℂ
  rest : ComplexSpace (k + r + 1) → ℂ
  shift : ComplexSpace (k + r + 1) → ℂ
  pot_read : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → pot w = pot w'
  rest_read : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → rest w = rest w'
  shift_read : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → shift w = shift w'
  pot_analytic : AnalyticOnNhd ℂ pot (baseBoxC ω₀ ρ₁)
  rest_analytic : AnalyticOnNhd ℂ rest (baseBoxC ω₀ ρ₁)
  shift_analytic : AnalyticOnNhd ℂ shift (baseBoxC ω₀ ρ₁)
  /-- `(λ + D_r) H + R = b` with `b = ∂_z g(ω, X, c)`. -/
  pot_eq : ∀ w ∈ baseBoxC ω₀ ρ₁,
    (lam : ℂ) * pot w + rateEuler rt pot w + rest w = stateDeriv g (setStateC w (root w))
  /-- `D_r R = -λ R`. -/
  rest_euler : ∀ w ∈ baseBoxC ω₀ ρ₁, rateEuler rt rest w = -(lam : ℂ) * rest w
  /-- `H₀ = H(ω, 0) ≠ 0`. -/
  base_ne : ∀ w ∈ baseBoxC ω₀ ρ₁, pot (zeroProfC w) ≠ 0
  /-- `H = H₀ h^λ + R log h`. -/
  shift_eq : ∀ w ∈ baseBoxC ω₀ ρ₁,
    pot w = pot (zeroProfC w) * shift w ^ ((lam : ℚ) : ℂ) + rest w * Complex.log (shift w)
  shift_near : ∀ w ∈ baseBoxC ω₀ ρ₁, ‖shift w - 1‖ ≤ 1 / 2
  prof_size : ∀ w ∈ baseBoxC ω₀ ρ₁, ‖shiftProf rt shift w‖ ≤ C * ‖argProfC w‖
  ratio_size : ∀ w ∈ baseBoxC ω₀ ρ₁, ‖ratioC lam pot rest shift w‖ ≤ C * ‖argProfC w‖
  /-- The additive remainder `ĝ(ω, (Y, γ/w), v)`. -/
  remA : BoundedAnalyticField (k + (r + 1) + 1)
  remA_bound : remA.bound = M
  remA_room : polyC (r := r + 1) ω₀ 0 ρ₁ ∩
    {w | ‖argProfC w‖ < ρ₃ ∧ ‖w (Fin.last _)‖ < ρ₃} ⊆ remA.domain
  remA_zero : ∀ w ∈ remA.domain, argProfC w = 0 → remA.value w = 0
  /-- `ĝ(ω, (X h^r, R/(λ H₀ h^λ)), ψ) · λ b = (λ H₀ h^λ + R) D_r ψ` on the
  small part of the state tube. -/
  remA_eq : ∀ w, w ∈ baseBoxC ω₀ ρ₁ → ‖w (Fin.last _) - root w‖ < ρ₃ / C →
    ‖argProfC w‖ < ρ₃ / C →
    remA.value (mkArgC (argOrdC w)
        (Fin.snoc (shiftProf rt shift w) (ratioC lam pot rest shift w)) (lin w)) *
        ((lam : ℂ) * stateDeriv g (setStateC w (root w))) =
      ((lam : ℂ) * pot (zeroProfC w) * shift w ^ ((lam : ℚ) : ℂ) + rest w) *
        rateEuler rt lin w
  /-- Reality on real points. -/
  pot_real : ∀ x : Space (k + r + 1), complexify x ∈ baseBoxC ω₀ ρ₁ →
    (pot (complexify x)).im = 0
  rest_real : ∀ x : Space (k + r + 1), complexify x ∈ baseBoxC ω₀ ρ₁ →
    (rest (complexify x)).im = 0
  shift_real : ∀ x : Space (k + r + 1), complexify x ∈ baseBoxC ω₀ ρ₁ →
    (shift (complexify x)).im = 0

end Hilbert16.BoxKernels
