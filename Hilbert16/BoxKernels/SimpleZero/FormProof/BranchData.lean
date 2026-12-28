import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.RootHyp
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.MixedField
/-!
# The real readings of one root branch

From uniform linearized data at a centre `(ω₀, 0, ζ₀)` of the factor of a
box, the readings of the root branch are the real parts of the complex root,
invariant, potential and linearizer at real arguments. The reading domain is
a tube of state width `ρ₂/2` around the real root over the ordinary ball of
radius `7ρ₁/8` and the profile ball of radius `min(ρ₁/2, ρ₂/(2C₁))`; the
support is cut out by the same tube over the ordinary ball of radius `3ρ₁/4`.
Realized states are either within the tolerance of the selected root or
farther than `2ρ₂` from it, so actual paths stay on the branch.
Source: 10-terminal.tex:196–245.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε} {ρ₁ ρ₂ M₁ C₁ : ℝ} {ω₀ : Space N.factor.ordinaryCount} {ζ₀ : ℝ}

/-- The realized profiles are below the tolerance in the sup norm. -/
theorem realized_prof_norm {x : Space (a + 2)} (hx : x ∈ P.region) (hε : 0 < ε) :
    ‖argProf (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x))‖ < ε := by
  refine (pi_norm_lt_iff hε).mpr fun j => ?_
  have h := N.profile_small x hx j
  have e : argProf (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x)) j =
      N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j := by
    simp [argProf, boxArg, ScalarFactor.arguments]
  rw [e, Real.norm_eq_abs]; exact h

theorem argOrdC_complexify (w : Space (N.factor.ordinaryCount + N.profiles.count + 1)) :
    argOrdC (complexify w) = complexify (argOrd w) := by
  funext i; simp [argOrdC, argOrd, complexify]

theorem argProfC_complexify (w : Space (N.factor.ordinaryCount + N.profiles.count + 1)) :
    argProfC (complexify w) = complexify (argProf w) := by
  funext i; simp [argProfC, argProf, complexify]

theorem boxArg_ord (p : Space a) (y : Plane) :
    argOrd (boxArg N p y) = N.factor.ordinary p := by
  funext i; simp [argOrd, boxArg, ScalarFactor.arguments]

theorem boxArg_last (p : Space a) (y : Plane) :
    boxArg N p y (Fin.last _) = y.2 := by
  have hl : (Fin.last (N.factor.ordinaryCount + N.profiles.count) :
      Fin (N.factor.ordinaryCount + N.profiles.count + 1)) =
      Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1) := rfl
  rw [hl]; simp [boxArg, ScalarFactor.arguments]

namespace ZeroLinearization

variable (L : ZeroLinearization N.factor.field.value N.profiles.clockPower (complexify ω₀) ζ₀
  ρ₁ ρ₂ M₁ C₁)

/-- The real root reading. -/
def rRoot (w : Space (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ :=
  (L.root (complexify w)).re

/-- The real invariant reading `b̄`. -/
def rBbar (w : Space (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ :=
  (L.bbar (complexify w)).re

/-- The real potential reading `H`. -/
def rPot (w : Space (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ :=
  (L.pot (complexify w)).re

/-- The real linear state reading `ψ`. -/
def rLin (w : Space (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ :=
  (L.lin (complexify w)).re

variable (ρ₁ ρ₂ C₁) in
/-- The profile radius of the branch domain. -/
def profRad : ℝ := min (ρ₁ / 2) (ρ₂ / (2 * C₁))

/-- The tube of state width `ρ₂/2` around the real root over the ordinary
ball of radius `t` around `ω₀` and the profile ball. -/
def tube (t : ℝ) : Set (Space (N.factor.ordinaryCount + N.profiles.count + 1)) :=
  {w | ‖argOrd w - ω₀‖ < t ∧ ‖argProf w‖ < profRad ρ₁ ρ₂ C₁ ∧
    |w (Fin.last _) - L.rRoot w| < ρ₂ / 2}

/-- The physical points of the branch. -/
def brSupp : Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧
    boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) ∈ L.tube (3 * ρ₁ / 4)}

/-- Real points of the ordinary and profile balls complexify into the base box. -/
theorem complexify_mem_baseBoxC {w : Space (N.factor.ordinaryCount + N.profiles.count + 1)}
    (hω : ‖argOrd w - ω₀‖ < ρ₁) (hX : ‖argProf w‖ < ρ₁) :
    complexify w ∈ baseBoxC (complexify ω₀) ρ₁ := by
  refine ⟨?_, ?_⟩
  · rw [argOrdC_complexify]
    have : complexify (argOrd w) - complexify ω₀ = complexify (argOrd w - ω₀) := by
      funext l; simp [complexify]
    rw [this, Hilbert16.TerminalAnnuli.norm_complexify]; exact hω
  · rw [argProfC_complexify, Hilbert16.TerminalAnnuli.norm_complexify]; exact hX

end ZeroLinearization

end Hilbert16.BoxKernels
