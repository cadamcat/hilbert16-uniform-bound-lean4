import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionTime
/-!
# The residual layer field in the normalized action clock

For large weights with bounded end-weight ratio, the residual `z` of the
annulus between two times `t₁, t₂` is written in the normalized action clock
`t ∈ [0, 1]`, `A = A(t₁) + (A(t₂) - A(t₁)) t`. Let the inner end be the end of
smaller action (`t = 0` when the action increases, `t = 1` otherwise), `τ` the
clock from the inner end, `δ = γ / w_in`, `M = |A(t₂) - A(t₁)| / w_in` and
`y = w / w_in`, so that `y + δ log y = 1 + M τ`. The residual slots are the
pure slots at the inner end times `y^{a_j}`, the fast slots carried by the left
and right layer amplitudes times `y^{a_j}` (anchored at the inner end) or
`(y / (1 + M))^{a_j}` (anchored at the outer end, `Q = (1 + M) w_in`), and the
ratio `γ / w = δ / y`. In this clock `z_t = c (y / (y + δ)) G(ω, slots, δ/y, z)`
times the rate, with `c = κ σ D`. The field below subtracts the value at zero
fast slots, so that it vanishes identically at zero layers; on the residual
room that value is zero.

Argument layout: time, `r` left amplitudes, `r` right amplitudes, state, and
the ordinary parameter `(ω, (Y, δ), M)`.
Source: 10-terminal.tex:519-530.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalModels
open Hilbert16.BoxKernels (argOrdC argProfC mkArgC)

variable {k r : ℕ}

section Layout

variable (k r)

/-- The ordinary parameter dimension of the residual layer specs:
the ordinary block, the pure inner slots with `δ`, and `M`. -/
abbrev lyDim : ℕ := k + (r + 1) + 1

/-- The argument space of the residual layer field. -/
abbrev LyArg := ComplexSpace (1 + r + r + 1 + lyDim k r)

variable {k r}

def lyT (w : LyArg k r) : ℂ :=
  w (Fin.castAdd _ (Fin.castAdd 1 (Fin.castAdd r (Fin.castAdd r (0 : Fin 1)))))

def lyE (w : LyArg k r) : ComplexSpace r := fun j =>
  w (Fin.castAdd _ (Fin.castAdd 1 (Fin.castAdd r (Fin.natAdd 1 j))))

def lyH (w : LyArg k r) : ComplexSpace r := fun j =>
  w (Fin.castAdd _ (Fin.castAdd 1 (Fin.natAdd (1 + r) j)))

def lyZ (w : LyArg k r) : ℂ := w (Fin.castAdd _ (Fin.natAdd (1 + r + r) (0 : Fin 1)))

def lyEta (w : LyArg k r) : ComplexSpace (lyDim k r) := fun l => w (Fin.natAdd (1 + r + r + 1) l)

/-- The ordinary block of the parameter. -/
def lyO (w : LyArg k r) : ComplexSpace k := argOrdC (lyEta w)

/-- The pure inner slots of the parameter. -/
def lyY (w : LyArg k r) : ComplexSpace r := fun j => argProfC (lyEta w) (Fin.castSucc j)

/-- The ratio `δ = γ / w_in` of the parameter. -/
def lyδ (w : LyArg k r) : ℂ := argProfC (lyEta w) (Fin.last r)

/-- The relative action length `M` of the parameter. -/
def lyM (w : LyArg k r) : ℂ := lyEta w (Fin.last _)

end Layout

/-- The clock from the inner end. -/
def innerTime (σ : Bool) (t : ℂ) : ℂ := if σ then t else 1 - t

/-- The argument of the holomorphic action coordinate. -/
def lyAct (σ : Bool) (w : LyArg k r) : (ℂ × ℂ) × ℂ := ((lyδ w, lyM w), innerTime σ (lyT w))

/-- The action ratio `y = w / w_in`. -/
def lyRatio (σ : Bool) (w : LyArg k r) : ℂ := complexActionTime (lyAct σ w)

/-- The anchoring factor of the left layer amplitudes. -/
def lyLeftPow (σ : Bool) (c : ℝ) (w : LyArg k r) : ℂ :=
  if σ then complexActionStartProfile c (lyAct σ w) else complexActionEndProfile c (lyAct σ w)

/-- The anchoring factor of the right layer amplitudes. -/
def lyRightPow (σ : Bool) (c : ℝ) (w : LyArg k r) : ℂ :=
  if σ then complexActionEndProfile c (lyAct σ w) else complexActionStartProfile c (lyAct σ w)

/-- The residual slots: pure slots, fast slots and the ratio `δ / y`. -/
def lySlots (a b : Fin r → ℚ) (σ : Bool) (w : LyArg k r) : ComplexSpace (r + 1) :=
  Fin.snoc (fun j => if b j = 0 then lyY w j * complexActionStartProfile (a j) (lyAct σ w)
      else lyE w j * lyLeftPow σ (a j) w + lyH w j * lyRightPow σ (a j) w)
    (lyδ w / lyRatio σ w)

/-- The residual slots with the fast slots set to zero. -/
def lySlots0 (a b : Fin r → ℚ) (σ : Bool) (w : LyArg k r) : ComplexSpace (r + 1) :=
  Fin.snoc (fun j => if b j = 0 then lyY w j * complexActionStartProfile (a j) (lyAct σ w)
      else 0)
    (lyδ w / lyRatio σ w)

/-- The residual field argument. -/
def lyMap (a b : Fin r → ℚ) (σ : Bool) (w : LyArg k r) : ComplexSpace (k + (r + 1) + 1) :=
  mkArgC (lyO w) (lySlots a b σ w) (lyZ w)

/-- The residual field argument at zero fast slots. -/
def lyMap0 (a b : Fin r → ℚ) (σ : Bool) (w : LyArg k r) : ComplexSpace (k + (r + 1) + 1) :=
  mkArgC (lyO w) (lySlots0 a b σ w) (lyZ w)

/-- The action factor `y / (y + δ)`. -/
def lyFactor (σ : Bool) (w : LyArg k r) : ℂ := lyRatio σ w / (lyRatio σ w + lyδ w)

/-- The value of the residual layer field with coefficient `c`. -/
def lyValue (G : BoundedAnalyticField (k + (r + 1) + 1)) (a b : Fin r → ℚ) (σ : Bool) (c : ℝ)
    (w : LyArg k r) : ℂ :=
  (c : ℂ) * lyFactor σ w * (G.value (lyMap a b σ w) - G.value (lyMap0 a b σ w))

/-- The domain of the residual layer field. -/
def lyDomain (G : BoundedAnalyticField (k + (r + 1) + 1)) (a b : Fin r → ℚ) (σ : Bool) :
    Set (LyArg k r) :=
  {w | lyAct σ w ∈ complexActionProfileDomain ∧ ‖lyδ w‖ < 1 / 16 ∧ ‖lyFactor σ w‖ < 4 ∧
    lyMap a b σ w ∈ G.domain ∧ lyMap0 a b σ w ∈ G.domain}

end Hilbert16.PowerAnnuli
