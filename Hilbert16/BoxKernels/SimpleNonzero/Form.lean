import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Additive action form of a simple-root box with nonzero time exponent

On a simple-root box with time exponent `λ ≠ 0`, the moving-root linearizer
`v = ψ(ω, X, z)` turns the prepared equation into
`Dv = B τ^λ b(ω, X) v + g(ω, X, v)` with `g(ω, 0, v) = 0` and `D = τ ∂_τ`.
The diagonal inversion `b = (λ + D_X) H + R`, `D_X R = -λ R`,
`H₀ = H(0) = b(ω, 0) / λ`, the shift `h` solving `H = H₀ h^λ + R log h`
near `1`, the action `w = B |H₀| (τ h)^λ`, the sign `σ = sgn(B H₀)`, the
invariant `γ = σ B τ^λ R / λ` and the profiles `Y_j = X_j h^{r_j}` turn it
into the additive equation `v_w = σ (1 + γ / w) v + w⁻¹ ĝ(ω, Y, γ / w, v)`
with `ĝ = 0` at zero profiles.
This file records the data of the additive form which the terminal catalog
uses above a large level of `B τ^λ`: analytic readings of `h`, `H₀`, `R` and
`v` on an open set of factor arguments, the bounded analytic field `ĝ` on a
fixed complex room around every realized ordinary block, smallness of the
realized profiles and states, the constancy of `γ` and the exact additive
equation along actual paths.
Source: 10-terminal.tex:196–218, 266–316.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-- Normal-form data of one root branch of a simple-root box with nonzero
time exponent. The support is a set of physical points that actual paths
never leave, on which the moving root selected by the form is the one
followed by the state. The readings are functions of the factor argument
`(ω, X, z)`: `base` reads only `ω`; `shift` and `rest` read only `(ω, X)`. The profile block of the
additive remainder has one extra slot for `γ / w`. Source: 10-terminal.tex:196–218, 266–316. -/
structure SimpleNonzeroForm (N : TerminalBoxForm P ε) where
  /-- The physical points of the branch. -/
  supp : Set (Space (a + 2))
  supp_sub : supp ⊆ P.region
  /-- Open real domain of the readings. -/
  dom : Set (Space (N.factor.ordinaryCount + N.profiles.count + 1))
  dom_open : IsOpen dom
  /-- The shift `h(ω, X)`. -/
  shift : Space (N.factor.ordinaryCount + N.profiles.count + 1) → ℝ
  /-- The constant `H₀(ω) = b(ω, 0) / λ`. -/
  base : Space (N.factor.ordinaryCount + N.profiles.count + 1) → ℝ
  /-- The homogeneous part `R(ω, X)` of the transverse coefficient. -/
  rest : Space (N.factor.ordinaryCount + N.profiles.count + 1) → ℝ
  /-- The linear state `v = ψ(ω, X, z)`. -/
  lin : Space (N.factor.ordinaryCount + N.profiles.count + 1) → ℝ
  base_ord : ∀ w w', argOrd w = argOrd w' → base w = base w'
  shift_ord_prof : ∀ w w', argOrd w = argOrd w' → argProf w = argProf w' → shift w = shift w'
  rest_ord_prof : ∀ w w', argOrd w = argOrd w' → argProf w = argProf w' → rest w = rest w'
  shift_analytic : AnalyticOnNhd ℝ shift dom
  base_analytic : AnalyticOnNhd ℝ base dom
  rest_analytic : AnalyticOnNhd ℝ rest dom
  lin_analytic : AnalyticOnNhd ℝ lin dom
  shift_pos : ∀ w ∈ dom, 0 < shift w
  base_ne : ∀ w ∈ dom, base w ≠ 0
  /-- The linear state is a regular reading of the chart state. -/
  lin_regular : ∀ w ∈ dom,
    deriv (fun z => lin (Function.update w (Fin.last _) z)) (w (Fin.last _)) ≠ 0
  /-- The realized arguments lie in a compact subset of the reading domain. -/
  phys_dom : ∃ K : Set (Space (N.factor.ordinaryCount + N.profiles.count + 1)),
    IsCompact K ∧ K ⊆ dom ∧ ∀ x ∈ supp,
      boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) ∈ K
  /-- The branch is cut out of the piece by an open set of arguments. -/
  suppDom : Set (Space (N.factor.ordinaryCount + N.profiles.count + 1))
  suppDom_open : IsOpen suppDom
  supp_arg : ∀ x ∈ supp, boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) ∈ suppDom
  supp_dom : ∀ x ∈ P.region, boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) ∈ suppDom →
    x ∈ supp
  /-- The additive remainder `ĝ(ω, (Y, γ / w), v)`. -/
  remA : BoundedAnalyticField (N.factor.ordinaryCount + (N.profiles.count + 1) + 1)
  /-- Complex room of the additive remainder around every realized ordinary block. -/
  radius : ℝ
  radius_positive : 0 < radius
  remA_room : ∀ x ∈ supp,
    ∀ w : ComplexSpace (N.factor.ordinaryCount + (N.profiles.count + 1) + 1),
    ‖argOrdC w - complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))‖ < radius →
    ‖argProfC w‖ < radius → ‖w (Fin.last _)‖ < radius → w ∈ remA.domain
  /-- The additive remainder vanishes at zero profiles. -/
  remA_zero : ∀ w ∈ remA.domain, argProfC w = 0 → remA.value w = 0
  /-- A size bound for the realized profiles, the ratio `γ / w` and the
  linear state, small against the room. -/
  size : ℝ
  size_positive : 0 < size
  size_room : 64 * size ≤ radius
  phys_prof : ∀ x ∈ supp, ∀ j,
    let p := fun i => x (Fin.castAdd 2 i)
    let wa := boxArg N p (P.coordinate x)
    |N.profiles.coefficient j p *
      ((P.coordinate x).1 * shift wa) ^ (N.profiles.clockPower j : ℝ)| ≤ size
  phys_ratio : ∀ x ∈ supp,
    let wa := boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x)
    |rest wa / (N.clockPower * base wa * shift wa ^ (N.clockPower : ℝ))| ≤ size
  phys_lin : ∀ x ∈ supp,
    |lin (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x))| ≤ size
  /-- Actual paths starting on the branch stay on it. -/
  supp_path : ∀ (V : PolynomialVectorField), V.DegreeLE d → ∀ (curve : ℝ → Plane) (start finish : ℝ),
    (∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s) →
    (∀ s ∈ Icc start finish, Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) →
    Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ supp →
    ∀ s ∈ Icc start finish, Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ supp
  /-- The invariant `γ = σ B τ^λ R / λ` is constant along path segments. -/
  gamma_const : ∀ (V : PolynomialVectorField), V.DegreeLE d → ∀ (curve : ℝ → Plane) (start finish : ℝ),
    (∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s) →
    (∀ s ∈ Icc start finish, Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ supp) →
    ∀ s ∈ Icc start finish, ∀ t ∈ Icc start finish,
    let p := A.parameter V
    let wa := fun u => boxArg N p (chartAlong P V curve u)
    N.amplitude p * (chartAlong P V curve s).1 ^ (N.clockPower : ℝ) * rest (wa s) =
      N.amplitude p * (chartAlong P V curve t).1 ^ (N.clockPower : ℝ) * rest (wa t)
  /-- The exact additive equation along actual paths, in the action
  `w = B |H₀| (τ h)^λ`. -/
  dynamics_action : ∀ (V : PolynomialVectorField), V.DegreeLE d →
    ∀ (curve : ℝ → Plane) (start finish : ℝ),
    (∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s) →
    (∀ s ∈ Icc start finish, Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ supp) →
    ∀ s ∈ Icc start finish,
    let p := A.parameter V
    let y := fun u => chartAlong P V curve u
    let wa := fun u => boxArg N p (y u)
    let act := fun u => N.amplitude p * |base (wa u)| * ((y u).1 * shift (wa u)) ^ (N.clockPower : ℝ)
    let σ := base (wa s) / |base (wa s)|
    let γ := σ * N.amplitude p * (y s).1 ^ (N.clockPower : ℝ) * rest (wa s) / N.clockPower
    let v := fun u => lin (wa u)
    let Y := fun j => N.profiles.coefficient j p *
      ((y s).1 * shift (wa s)) ^ (N.profiles.clockPower j : ℝ)
    ∃ a' : ℝ, HasDerivAt act a' s ∧ a' ≠ 0 ∧
      HasDerivAt v (a' * (σ * (1 + γ / act s) * v s +
        remA.realValue (mkArg (N.factor.ordinary p) (Fin.snoc Y (γ / act s)) (v s)) / act s)) s

namespace SimpleNonzeroForm

variable {N : TerminalBoxForm P ε} (Fm : SimpleNonzeroForm N)

/-- The action `w = B |H₀| (τ h)^λ` along a curve. -/
def actionAt (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ) : ℝ :=
  N.amplitude (A.parameter V) * |Fm.base (boxArg N (A.parameter V) (chartAlong P V curve s))| *
    ((chartAlong P V curve s).1 *
      Fm.shift (boxArg N (A.parameter V) (chartAlong P V curve s))) ^ (N.clockPower : ℝ)

/-- The smaller endpoint action of a subarc. -/
def actionLo (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ) : ℝ :=
  min (Fm.actionAt V curve start) (Fm.actionAt V curve finish)

/-- The larger endpoint action of a subarc. -/
def actionHi (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ) : ℝ :=
  max (Fm.actionAt V curve start) (Fm.actionAt V curve finish)

theorem actionLo_le_hi (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ) :
    Fm.actionLo V curve start finish ≤ Fm.actionHi V curve start finish :=
  min_le_max

/-- The invariant `γ = σ B τ^λ R / λ` at a time of a curve. -/
def gammaAt (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ) : ℝ :=
  let wa := boxArg N (A.parameter V) (chartAlong P V curve s)
  Fm.base wa / |Fm.base wa| * N.amplitude (A.parameter V) *
    (chartAlong P V curve s).1 ^ (N.clockPower : ℝ) * Fm.rest wa / N.clockPower

/-- The outer value `Q = A(p) = p + γ log (p / q)` of the action primitive of a
subarc, with `q` and `p` its smaller and larger endpoint actions. -/
def outerAction (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ) : ℝ :=
  Fm.actionHi V curve start finish + Fm.gammaAt V curve start *
    Real.log (Fm.actionHi V curve start finish / Fm.actionLo V curve start finish)

end SimpleNonzeroForm

end Hilbert16.BoxKernels
