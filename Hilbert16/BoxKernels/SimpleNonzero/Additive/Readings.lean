import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Spec
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixedPath
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Readings of a nonzero-exponent root branch along actual paths

Along a curve: the sign `σ = H₀ / |H₀|`, the profiles `Y_j = b_j (τ h)^{r_j}`
and the linear state `v = ψ`. Along an actual path segment on the branch the
additive equation holds with the sign and the invariant `γ` frozen at any one
time.
Source: 10-terminal.tex:281–316.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

namespace SimpleNonzeroForm

variable (Fm : SimpleNonzeroForm N)

/-- The factor argument along a curve. -/
abbrev waAt (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ) :
    Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
  boxArg N (A.parameter V) (chartAlong P V curve s)

/-- The sign `σ = H₀ / |H₀|` along a curve. -/
def sigAt (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ) : ℝ :=
  Fm.base (waAt V curve s) / |Fm.base (waAt V curve s)|

/-- The realized profiles `Y_j = b_j (τ h)^{r_j}` along a curve. -/
def yAt (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ) : Space N.profiles.count :=
  fun j => N.profiles.coefficient j (A.parameter V) *
    ((chartAlong P V curve s).1 * Fm.shift (waAt V curve s)) ^ (N.profiles.clockPower j : ℝ)

/-- The linear state along a curve. -/
def vAt (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ) : ℝ := Fm.lin (waAt V curve s)

/-- The additive field of the branch at frozen sign and invariant. -/
def addG (V : PolynomialVectorField) (curve : ℝ → Plane) (σ γ s : ℝ) : ℝ :=
  σ * (1 + γ / Fm.actionAt V curve s) * Fm.vAt V curve s +
    Fm.remA.realValue (mkArg (N.factor.ordinary (A.parameter V))
      (Fin.snoc (Fm.yAt V curve s) (γ / Fm.actionAt V curve s)) (Fm.vAt V curve s)) /
      Fm.actionAt V curve s

/-- The base reads only the ordinary block, which is constant along a curve. -/
theorem base_const (V : PolynomialVectorField) (curve : ℝ → Plane) (s t : ℝ) :
    Fm.base (waAt V curve s) = Fm.base (waAt V curve t) := by
  apply Fm.base_ord
  rw [argOrd_boxArg, argOrd_boxArg]

theorem sigAt_const (V : PolynomialVectorField) (curve : ℝ → Plane) (s t : ℝ) :
    Fm.sigAt V curve s = Fm.sigAt V curve t := by
  unfold sigAt; rw [Fm.base_const V curve s t]

/-- The additive equation along an actual path segment on the branch, with the
sign and the invariant frozen at a time `t₀`. -/
theorem dyn_frozen (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane)
    (start finish : ℝ) (hγ : ∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s)
    (hsupp : ∀ s ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ Fm.supp)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc start finish) {s : ℝ} (hs : s ∈ Icc start finish) :
    ∃ a' : ℝ, HasDerivAt (Fm.actionAt V curve) a' s ∧ a' ≠ 0 ∧
      HasDerivAt (Fm.vAt V curve)
        (Fm.addG V curve (Fm.sigAt V curve t₀) (Fm.gammaAt V curve t₀) s * a') s := by
  obtain ⟨a', h1, h2, h3⟩ := Fm.dynamics_action V hV curve start finish hγ hsupp s hs
  refine ⟨a', h1, h2, ?_⟩
  have hgam : Fm.gammaAt V curve t₀ = Fm.gammaAt V curve s := by
    have hc := Fm.gamma_const V hV curve start finish hγ hsupp t₀ ht₀ s hs
    simp only at hc
    have hb := Fm.base_const V curve t₀ s
    simp only [waAt] at hb
    unfold gammaAt
    dsimp only
    rw [hb]
    calc _ = Fm.base (boxArg N (A.parameter V) (chartAlong P V curve s)) /
            |Fm.base (boxArg N (A.parameter V) (chartAlong P V curve s))| *
          (N.amplitude (A.parameter V) * (chartAlong P V curve t₀).1 ^ (N.clockPower : ℝ) *
            Fm.rest (boxArg N (A.parameter V) (chartAlong P V curve t₀))) / (N.clockPower : ℝ) := by
          ring
      _ = _ := by rw [hc]; ring
  rw [hgam, Fm.sigAt_const V curve t₀ s]
  have h3' : HasDerivAt (Fm.vAt V curve) _ s := h3
  convert h3' using 1
  unfold addG gammaAt sigAt vAt yAt actionAt
  ring

end SimpleNonzeroForm

end Hilbert16.BoxKernels
