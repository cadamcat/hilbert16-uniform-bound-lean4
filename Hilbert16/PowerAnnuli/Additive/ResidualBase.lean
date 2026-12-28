import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.PowerAnnuli.Additive.AnnularShift
import Hilbert16.PowerAnnuli.AnnularDiagonal
/-!
# The residual form of a large-weight logarithmic annulus

For annulus data `Du = A T u F(X)` (time power one, state power one) put
`w₀ = |A| T` and `v = log u`. A profile `X_j = χ_j T^{a_j} u^{b_j}` is pure
when `b_j = 0` (then `a_j ≠ 0`) and fast otherwise. With `F⁰ = F(X⁰, 0)` the
factor at the pure profiles, the annular diagonal `F⁰ = (1 + D_p) H + R`
(`D_p` the rate Euler operator of the pure profiles with rates `a_j`) and the
shift `H = H₀ h + R log h` give the action clock `w = w₀ H₀ h`, the invariant
`γ = w₀ R`, the ratio `γ / w = R / (H₀ h)`, the shifted pure profiles
`Y_j = X_j h^{a_j}` (pure powers of `w`) and the residual
`z = v - v₋ - κ (A(w) - q)` with `A(w) = w + γ log (w / q)`, whose equation
`z_w = κ (1 + γ / w) (F / F⁰ - 1)` is analytic in the shifted pure profiles,
the ratio, the fast amplitudes `X_j h^{a_j} e^{-b_j z}` and `z`, and
vanishes when the fast amplitudes vanish.

This file records the complex data of that residual form around one real
ordinary center: all functions read only the ordinary block and the pure
profiles.
Source: 10-terminal.tex:470-517.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC polyC rateEuler mkArgC)

variable {k r : ℕ}

/-- Keep the ordinary block, the pure profiles and the state; zero the fast
profiles. -/
def pureMask (b : Fin r → ℚ) (w : ComplexSpace (k + r + 1)) : ComplexSpace (k + r + 1) :=
  mkArgC (argOrdC w) (fun j => if b j = 0 then argProfC w j else 0) (w (Fin.last _))

/-- The factor with zero state slot. -/
def factorAt (f : ComplexSpace (k + r + 1) → ℂ) (w : ComplexSpace (k + r + 1)) : ℂ :=
  f (mkArgC (argOrdC w) (argProfC w) 0)

/-- The pure part `F⁰` of the factor: fast profiles and state set to zero. -/
def diagInput (f : ComplexSpace (k + r + 1) → ℂ) (b : Fin r → ℚ)
    (w : ComplexSpace (k + r + 1)) : ℂ :=
  factorAt f (pureMask b w)

/-- The rates of the diagonal: `a_j` on pure profiles, the dummy rate `1` on
fast profiles (which the pure part does not read). -/
def diagRates (a b : Fin r → ℚ) : Fin r → ℚ := fun j => if b j = 0 then a j else 1

/-- The ratio `γ / w = R / (H₀ h)`. -/
def ratioA (pot rest shift : ComplexSpace (k + r + 1) → ℂ) (w : ComplexSpace (k + r + 1)) : ℂ :=
  rest w / (pot (zeroProfA w) * shift w)

/-- The residual profile slots `X_j h^{a_j} e^{-b_j z}`: the shifted pure
profiles (`b_j = 0`) and the fast amplitudes. -/
def residSlots (a b : Fin r → ℚ) (shift : ComplexSpace (k + r + 1) → ℂ)
    (w : ComplexSpace (k + r + 1)) (z : ℂ) : ComplexSpace r :=
  fun j => argProfC w j * shift w ^ ((a j : ℚ) : ℂ) * Complex.exp (-((b j : ℚ) : ℂ) * z)

/-- The argument of the residual field at `(ω, X)` and residual `z`: the
residual slots, the ratio, and `z` in the state slot. -/
def residArg (a b : Fin r → ℚ) (pot rest shift : ComplexSpace (k + r + 1) → ℂ)
    (w : ComplexSpace (k + r + 1)) (z : ℂ) : ComplexSpace (k + (r + 1) + 1) :=
  mkArgC (argOrdC w) (Fin.snoc (residSlots a b shift w z) (ratioA pot rest shift w)) z

/-- Uniform residual data of a factor `f` with profile powers `(a_j, b_j)`
around the real ordinary center `ω₀`: the potential `H`, the resonant part
`R` and the shift `h` on the base box of radius `ρ₁`, all reading only the
ordinary block and the pure profiles; the residual field `G` on the polydisc
`‖ω - ω₀‖ < ρ₁`, `‖(Y, γ/w)‖, |z| < ρ₃`, bounded by `M`, vanishing at zero
fast amplitudes, with `G = (1 + γ/w)(F / F⁰ - 1)` at residual arguments;
size constant `C`. Source: 10-terminal.tex:470-517. -/
structure AnnularResidual (f : ComplexSpace (k + r + 1) → ℂ) (a b : Fin r → ℚ)
    (ω₀ : ComplexSpace k) (ρ₁ ρ₃ M C : ℝ) where
  pot : ComplexSpace (k + r + 1) → ℂ
  rest : ComplexSpace (k + r + 1) → ℂ
  shift : ComplexSpace (k + r + 1) → ℂ
  pot_read : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → pot w = pot w'
  rest_read : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → rest w = rest w'
  shift_read : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → shift w = shift w'
  pot_pure : ∀ w, pot w = pot (pureMask b w)
  rest_pure : ∀ w, rest w = rest (pureMask b w)
  shift_pure : ∀ w, shift w = shift (pureMask b w)
  pot_analytic : AnalyticOnNhd ℂ pot (baseBoxC ω₀ ρ₁)
  rest_analytic : AnalyticOnNhd ℂ rest (baseBoxC ω₀ ρ₁)
  shift_analytic : AnalyticOnNhd ℂ shift (baseBoxC ω₀ ρ₁)
  /-- `(1 + D_p) H + R = F⁰`. -/
  pot_eq : ∀ w ∈ baseBoxC ω₀ ρ₁,
    pot w + rateEuler (diagRates a b) pot w + rest w = diagInput f b w
  /-- `D_p R = -R`. -/
  rest_euler : ∀ w ∈ baseBoxC ω₀ ρ₁, rateEuler (diagRates a b) rest w = -rest w
  /-- `F⁰` is a unit near `1`. -/
  diag_near : ∀ w ∈ baseBoxC ω₀ ρ₁, ‖diagInput f b w - 1‖ ≤ 1 / 2
  /-- `H₀ = H(ω, 0) = F⁰(ω, 0)`. -/
  base_eq : ∀ w ∈ baseBoxC ω₀ ρ₁, pot (zeroProfA w) = diagInput f b (zeroProfA w)
  /-- `H = H₀ h + R log h`. -/
  shift_eq : ∀ w ∈ baseBoxC ω₀ ρ₁,
    pot w = pot (zeroProfA w) * shift w + rest w * Complex.log (shift w)
  shift_near : ∀ w ∈ baseBoxC ω₀ ρ₁, ‖shift w - 1‖ ≤ 1 / 2
  shift_lin : ∀ w ∈ baseBoxC ω₀ ρ₁, ‖shift w - 1‖ ≤ C * ‖argProfC w‖
  slot_size : ∀ w ∈ baseBoxC ω₀ ρ₁, ∀ j,
    ‖argProfC w j * shift w ^ ((a j : ℚ) : ℂ)‖ ≤ C * ‖argProfC w j‖
  ratio_size : ∀ w ∈ baseBoxC ω₀ ρ₁, ‖ratioA pot rest shift w‖ ≤ C * ‖argProfC w‖
  /-- The residual field `G(ω, (Y, Ẽ), γ/w, z)`. -/
  resid : BoundedAnalyticField (k + (r + 1) + 1)
  resid_bound : resid.bound = M
  resid_room : polyC (r := r + 1) ω₀ 0 ρ₁ ∩
    {w | ‖argProfC w‖ < ρ₃ ∧ ‖w (Fin.last _)‖ < ρ₃} ⊆ resid.domain
  /-- `G` vanishes when the fast amplitudes vanish. -/
  resid_zero : ∀ w ∈ resid.domain,
    (∀ j : Fin r, b j ≠ 0 → argProfC w (Fin.castSucc j) = 0) → resid.value w = 0
  /-- `G = (1 + γ/w)(F / F⁰ - 1)` at residual arguments. -/
  resid_eq : ∀ w ∈ baseBoxC ω₀ ρ₁, ∀ z : ℂ, ‖argProfC w‖ < ρ₃ / C → ‖z‖ < ρ₃ →
    resid.value (residArg a b pot rest shift w z) =
      (1 + ratioA pot rest shift w) * (factorAt f w / diagInput f b w - 1)
  pot_real : ∀ x : Space (k + r + 1), complexify x ∈ baseBoxC ω₀ ρ₁ →
    (pot (complexify x)).im = 0
  rest_real : ∀ x : Space (k + r + 1), complexify x ∈ baseBoxC ω₀ ρ₁ →
    (rest (complexify x)).im = 0
  shift_real : ∀ x : Space (k + r + 1), complexify x ∈ baseBoxC ω₀ ρ₁ →
    (shift (complexify x)).im = 0

end Hilbert16.PowerAnnuli
