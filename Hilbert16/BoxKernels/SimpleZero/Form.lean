import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.ZeroNozero.LogPath
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Linearized clock form of a simple-root box with zero time exponent

On a simple-root box with zero time exponent the moving-root linearizer
`v = ψ(X, z)`, the diagonal splitting `b = b̄ + D_X H` and the clock
`ρ = τ exp(H / b̄)` turn the prepared equation into
`dv / d log ρ = B b̄ v + g̃(Y, v)` with `Y_j = b_j ρ^{r_j}` and `g̃(0, v) = 0`.
This file records exactly the data of that normal form which the terminal
catalog uses: analytic readings of the clock `θ = log ρ` and the linear state
`v` on an open set of factor arguments, the bounded analytic field `g̃` on a
fixed complex room around every realized ordinary block, smallness of the
realized profiles and states relative to that room, and the exact equation
along actual paths.

The data refer to one root branch: the form carries its support, a set of
physical points that actual paths never leave, on which the moving root
selected by the form is the one followed by the state. A box is covered by
finitely many such forms. The diagonal invariant `b̄` reads the ordinary
block and the profiles (resonant monomials are constant along the clock
orbits) and is constant along actual paths.
Source: 10-terminal.tex:196–245.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

section Blocks

variable {k r : ℕ}

/-- The ordinary block of a factor argument. -/
def argOrd (w : Space (k + r + 1)) : Space k := fun i => w (Fin.castAdd 1 (Fin.castAdd r i))

/-- The profile block of a factor argument. -/
def argProf (w : Space (k + r + 1)) : Space r := fun j => w (Fin.castAdd 1 (Fin.natAdd k j))

/-- The ordinary block of a complex factor argument. -/
def argOrdC (w : ComplexSpace (k + r + 1)) : ComplexSpace k :=
  fun i => w (Fin.castAdd 1 (Fin.castAdd r i))

/-- The profile block of a complex factor argument. -/
def argProfC (w : ComplexSpace (k + r + 1)) : ComplexSpace r :=
  fun j => w (Fin.castAdd 1 (Fin.natAdd k j))

/-- Assemble an argument from an ordinary block, a profile block and a state. -/
def mkArg (ω : Space k) (X : Space r) (z : ℝ) : Space (k + r + 1) :=
  Fin.append (Fin.append ω X) (fun _ : Fin 1 => z)

end Blocks

/-- The realized factor argument of a box at the chart point `y = (τ, z)`. -/
def boxArg (N : TerminalBoxForm P ε) (p : Space a) (y : Plane) :
    Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
  N.factor.arguments p (N.profiles.value p y.1 1) y.2

/-- Normal-form data of one root branch of a zero-exponent simple-root box.
The readings are functions of the factor argument `(ω, X, z)`: `bbar` and
`pot` read only `(ω, X)`. Source: 10-terminal.tex:196–245. -/
structure SimpleZeroForm (N : TerminalBoxForm P ε) where
  /-- The physical points of the branch. -/
  supp : Set (Space (a + 2))
  supp_sub : supp ⊆ P.region
  /-- Open real domain of the readings. -/
  dom : Set (Space (N.factor.ordinaryCount + N.profiles.count + 1))
  dom_open : IsOpen dom
  /-- The invariant transverse coefficient `b̄(ω, X)`. -/
  bbar : Space (N.factor.ordinaryCount + N.profiles.count + 1) → ℝ
  /-- The diagonal potential `H(ω, X)`. -/
  pot : Space (N.factor.ordinaryCount + N.profiles.count + 1) → ℝ
  /-- The linear state `v = ψ(ω, X, z)`. -/
  lin : Space (N.factor.ordinaryCount + N.profiles.count + 1) → ℝ
  bbar_prof : ∀ w w', argOrd w = argOrd w' → argProf w = argProf w' → bbar w = bbar w'
  pot_ord_prof : ∀ w w', argOrd w = argOrd w' → argProf w = argProf w' → pot w = pot w'
  bbar_analytic : AnalyticOnNhd ℝ bbar dom
  pot_analytic : AnalyticOnNhd ℝ pot dom
  lin_analytic : AnalyticOnNhd ℝ lin dom
  bbar_ne : ∀ w ∈ dom, bbar w ≠ 0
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
  /-- The remainder field `g̃(ω, Y, v)`. -/
  rem : BoundedAnalyticField (N.factor.ordinaryCount + N.profiles.count + 1)
  /-- Complex room of `g̃` around every realized ordinary block. -/
  radius : ℝ
  radius_positive : 0 < radius
  rem_room : ∀ x ∈ supp, ∀ w : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1),
    ‖argOrdC w - complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))‖ < radius →
    ‖argProfC w‖ < radius → ‖w (Fin.last _)‖ < radius → w ∈ rem.domain
  /-- `g̃` vanishes at zero profiles. -/
  rem_zero : ∀ w ∈ rem.domain, argProfC w = 0 → rem.value w = 0
  /-- A size bound for realized profiles and states, small against the room
  and the forcing integral of every profile rate. -/
  size : ℝ
  size_positive : 0 < size
  size_room : 64 * size ≤ radius
  size_forcing : ∀ j, 64 * size * rem.bound * (N.profiles.count + 1) ≤
    radius * radius * |(N.profiles.clockPower j : ℝ)|
  phys_prof : ∀ x ∈ supp, ∀ j,
    |N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i)) *
      Real.exp ((N.profiles.clockPower j : ℝ) *
        (Real.log (P.coordinate x).1 +
          pot (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x)) /
            bbar (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x))))| ≤ size
  phys_lin : ∀ x ∈ supp,
    |lin (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x))| ≤ size
  /-- Actual paths starting on the branch stay on it. -/
  supp_path : ∀ (V : PolynomialVectorField), V.DegreeLE d → ∀ (curve : ℝ → Plane) (start finish : ℝ),
    (∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s) →
    (∀ s ∈ Icc start finish, Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) →
    Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ supp →
    ∀ s ∈ Icc start finish, Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ supp
  /-- The invariant `b̄` is constant along actual paths on the branch. -/
  bbar_path : ∀ (V : PolynomialVectorField), V.DegreeLE d → ∀ (curve : ℝ → Plane) (start finish : ℝ),
    (∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s) →
    (∀ s ∈ Icc start finish, Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ supp) →
    ∀ s ∈ Icc start finish,
      bbar (boxArg N (A.parameter V) (chartAlong P V curve s)) =
        bbar (boxArg N (A.parameter V) (chartAlong P V curve start))
  /-- The exact linearized equation along actual paths, in the clock
  `θ = log τ + H / b̄`, with `Y_j = b_j exp(r_j θ)`. -/
  dynamics : ∀ (V : PolynomialVectorField), V.DegreeLE d → ∀ (curve : ℝ → Plane) (start finish : ℝ),
    (∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s) →
    (∀ s ∈ Icc start finish, Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ supp) →
    ∀ s ∈ Icc start finish,
    let p := A.parameter V
    let θ := fun t => Real.log (chartAlong P V curve t).1 +
      pot (boxArg N p (chartAlong P V curve t)) / bbar (boxArg N p (chartAlong P V curve t))
    let v := fun t => lin (boxArg N p (chartAlong P V curve t))
    ∃ θ' : ℝ, HasDerivAt θ θ' s ∧ θ' ≠ 0 ∧
      HasDerivAt v (θ' * (N.amplitude p * bbar (boxArg N p (chartAlong P V curve s)) * v s +
        rem.realValue (mkArg (N.factor.ordinary p)
          (fun j => N.profiles.coefficient j p * Real.exp ((N.profiles.clockPower j : ℝ) * θ s))
          (v s)))) s

end Hilbert16.BoxKernels
