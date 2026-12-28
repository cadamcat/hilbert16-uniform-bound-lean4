import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.AdditivePoint
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.PowerAnnuli.LayerLarge.RoomDefs
import Hilbert16.PowerAnnuli.LayerLarge.Spec
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
/-!
# The residual layer point of an actual passage

Between times `t₁` (start side) and `t₂` (finish side) of an actual residual
path, with the residual `z` from a reference time `t_r`, the action increment
from `t_r` is `A(s) - A(t_r) = w(s) - w(t_r) + γ log (w(s) / w(t_r))`. For the
orientation `σ` (action increasing from `t₁` to `t₂`) the inner end is `t₁`
or `t₂`, `L = |A(t₂) - A(t₁)|`, `δ = γ / w_in`, `M = L / w_in` and
`Q = w_in + L`. The residual layer point has rate `L / D`, left amplitudes the
residual slots `X_j h^{a_j} e^{-b_j z}` at `t₁` of the fast slots with
`s b_j < 0`, right amplitudes those at `t₂` with `s b_j > 0` (`s = κ σ`), each
times `(Q / w)^{a_j}` at the outer end, input `z(t₁)`, and parameter the
ordinary block, the pure slots at the inner end, `δ` and `M`.
Source: 10-terminal.tex:519-530.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC mkArg mkArgC)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}

namespace AnnularResidual

variable (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)

/-- The action increment `A(s) - A(s₀)` from the reference time `s₀`. -/
def actInc (V : PolynomialVectorField) (curve : ℝ → Plane) (s₀ s : ℝ) : ℝ :=
  Rd.wAt V curve s - Rd.wAt V curve s₀ +
    Rd.gammaAt V curve s₀ * Real.log (Rd.wAt V curve s / Rd.wAt V curve s₀)

/-- The inner end of the layer passage for the orientation `σ`. -/
def lyIn (σ : Bool) (t₁ t₂ : ℝ) : ℝ := if σ then t₁ else t₂

/-- The action length `L = |A(t₂) - A(t₁)|`. -/
def lyLen (V : PolynomialVectorField) (curve : ℝ → Plane) (tr t₁ t₂ : ℝ) : ℝ :=
  |Rd.actInc V curve tr t₂ - Rd.actInc V curve tr t₁|

/-- The outer action `Q = w_in + L`. -/
def lyQ (σ : Bool) (V : PolynomialVectorField) (curve : ℝ → Plane) (tr t₁ t₂ : ℝ) : ℝ :=
  Rd.wAt V curve (lyIn σ t₁ t₂) + Rd.lyLen V curve tr t₁ t₂

/-- The residual slot `X_j h^{a_j} e^{-b_j z}` at a time, for the residual
from `tr`. -/
def rslotAt (V : PolynomialVectorField) (curve : ℝ → Plane) (tr s : ℝ)
    (j : Fin N.profiles.count) : ℝ :=
  Rd.slotAt V curve s j * Real.exp (-(N.profiles.statePower j : ℝ) * Rd.zAt V curve tr s)

/-- The rate `L / D` of the residual layer point. -/
def lyRate (D : ℕ) (V : PolynomialVectorField) (curve : ℝ → Plane) (tr t₁ t₂ : ℝ) : ℝ :=
  Rd.lyLen V curve tr t₁ t₂ / D

/-- The left amplitudes. -/
def lyLeftAmp (s : ℝ) (σ : Bool) (V : PolynomialVectorField) (curve : ℝ → Plane)
    (tr t₁ t₂ : ℝ) : Space N.profiles.count := fun j =>
  if leftSide s N.profiles.statePower j then
    Rd.rslotAt V curve tr t₁ j * (if σ then 1 else
      Real.rpow (Rd.lyQ σ V curve tr t₁ t₂ / Rd.wAt V curve t₁) ((N.profiles.clockPower j : ℚ) : ℝ))
  else 0

/-- The right amplitudes. -/
def lyRightAmp (s : ℝ) (σ : Bool) (V : PolynomialVectorField) (curve : ℝ → Plane)
    (tr t₁ t₂ : ℝ) : Space N.profiles.count := fun j =>
  if rightSide s N.profiles.statePower j then
    Rd.rslotAt V curve tr t₂ j * (if σ then
      Real.rpow (Rd.lyQ σ V curve tr t₁ t₂ / Rd.wAt V curve t₂) ((N.profiles.clockPower j : ℚ) : ℝ)
      else 1)
  else 0

/-- The parameter: ordinary block, pure inner slots with `δ`, and `M`. -/
def lyParam (σ : Bool) (V : PolynomialVectorField) (curve : ℝ → Plane) (tr t₁ t₂ : ℝ) :
    Space (lyDim N.factor.ordinaryCount N.profiles.count) :=
  mkArg (N.factor.ordinary (A.parameter V))
    (Fin.snoc (fun j => if N.profiles.statePower j = 0 then Rd.slotAt V curve (lyIn σ t₁ t₂) j
        else 0)
      (Rd.gammaAt V curve tr / Rd.wAt V curve (lyIn σ t₁ t₂)))
    (Rd.lyLen V curve tr t₁ t₂ / Rd.wAt V curve (lyIn σ t₁ t₂))

/-- The realized center of the passage: input and parameter. -/
def lyCenter (σ : Bool) (V : PolynomialVectorField) (curve : ℝ → Plane) (tr t₁ t₂ : ℝ) :
    ℝ × Space (lyDim N.factor.ordinaryCount N.profiles.count) :=
  (Rd.zAt V curve tr t₁, Rd.lyParam σ V curve tr t₁ t₂)

end AnnularResidual

section Proj

variable (S : LayerSpec) (rate : ℝ) (E : Space S.left.count) (H : Space S.right.count)
  (zin : ℝ) (η : Space S.ordinaryDimension)

theorem lyPoint_apply : layerEquiv S.left.count S.right.count S.ordinaryDimension
    (lyPoint S rate E H zin η) = (rate, E, H, zin, η) :=
  (layerEquiv S.left.count S.right.count S.ordinaryDimension).apply_symm_apply _

@[simp] theorem lyPoint_rate : layerRate _ _ _ (lyPoint S rate E H zin η) = rate :=
  congrArg (fun w => w.1) (lyPoint_apply S rate E H zin η)

@[simp] theorem lyPoint_left : layerLeft _ _ _ (lyPoint S rate E H zin η) = E :=
  congrArg (fun w => w.2.1) (lyPoint_apply S rate E H zin η)

@[simp] theorem lyPoint_right : layerRight _ _ _ (lyPoint S rate E H zin η) = H :=
  congrArg (fun w => w.2.2.1) (lyPoint_apply S rate E H zin η)

@[simp] theorem lyPoint_input : layerInput _ _ _ (lyPoint S rate E H zin η) = zin :=
  congrArg (fun w => w.2.2.2.1) (lyPoint_apply S rate E H zin η)

@[simp] theorem lyPoint_param : layerParam _ _ _ (lyPoint S rate E H zin η) = η :=
  congrArg (fun w => w.2.2.2.2) (lyPoint_apply S rate E H zin η)

/-- The five room conditions admit a residual layer point. -/
theorem lyPoint_mem_domain (R : LayerRoom S) (hrate : R.thr < rate) (hE : ‖E‖ < R.amp)
    (hH : ‖H‖ < R.amp) (hz : |zin - S.base.stateCenter| < R.inRad)
    (hη : ‖η - S.base.parameterCenter‖ < R.pSlack) :
    lyPoint S rate E H zin η ∈ R.domain := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show R.thr < layerRate _ _ _ _
    rw [lyPoint_rate]; exact hrate
  · show ‖layerLeft _ _ _ _‖ < R.amp
    rw [lyPoint_left]; exact hE
  · show ‖layerRight _ _ _ _‖ < R.amp
    rw [lyPoint_right]; exact hH
  · show |layerInput _ _ _ _ - S.base.stateCenter| < R.inRad
    rw [lyPoint_input]; exact hz
  · show ‖layerParam _ _ _ _ - S.base.parameterCenter‖ < R.pSlack
    rw [lyPoint_param]; exact hη

end Proj

namespace LyRoom

variable {f : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1) → ℂ}

/-- The residual layer point of an actual passage, for a residual layer room
of annulus data. -/
def physPoint {K : LyConst}
    (W : LyRoom N.factor.field.value N.profiles.clockPower N.profiles.statePower ω₀ K)
    (s : ℝ) (σ : Bool) (D : ℕ) (c : ℝ × Space (lyDim N.factor.ordinaryCount N.profiles.count))
    (hc : c ∈ W.centerSet) (V : PolynomialVectorField) (curve : ℝ → Plane) (tr t₁ t₂ : ℝ) :
    LayerPoint (W.spec s σ D c hc) :=
  lyPoint (W.spec s σ D c hc) (W.Rd.lyRate D V curve tr t₁ t₂)
    (W.Rd.lyLeftAmp s σ V curve tr t₁ t₂) (W.Rd.lyRightAmp s σ V curve tr t₁ t₂)
    (W.Rd.zAt V curve tr t₁) (W.Rd.lyParam σ V curve tr t₁ t₂)

end LyRoom

end Hilbert16.PowerAnnuli
