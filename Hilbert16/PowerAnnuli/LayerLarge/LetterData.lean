import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.LetterRaw
import Hilbert16.PowerAnnuli.Additive.LetterRead
import Hilbert16.PowerAnnuli.Large.LargePresentation
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.PowerAnnuli.LayerLarge.RoomDefs
import Hilbert16.PowerAnnuli.LayerLarge.Rooms
import Hilbert16.PowerAnnuli.LayerLarge.Spec
import Hilbert16.PowerAnnuli.Long.LongPresentation
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-!
# Residual layer letters: data and raw arguments

A residual layer letter is given by a residual layer room `W` around a real
ordinary center, the amplitude sign `κ`, the orientation `σ` (weights
increasing along the subarc), the charge unit `D`, the positive trim length `Δ`
(a weight increment), a realized center `c` with a library room `R` of the
layer spec at `c`, two bounded analytic operations for the forward and the
backward trim, and a weight cut `Cw ≥ 2Δ`.

Its arguments are explicit functions of the field block `(B, C, O)`, the four
chart slots `T_L, u_L, T_R, u_R` and the two trim values `y_F, y_B`. With
`κ B > 0` the trim clocks are `T₁ = T_L + σ Δ / (κ B)` and
`T₂ = T_R - σ Δ / (κ B)`. At a clock `T` the action is
`w(T) = κ B T (H₀ h)(T)` (read at the pure profiles), the invariant is
`γ = κ B T_L R(T_L)`, and the action increment from the left end is
`A(T) = w(T) - w(T_L) + γ log (w(T) / w(T_L))`. With `A₁ = A(T₁)`,
`A₂ = A(T₂)`, the action length `L = σ (A₂ - A₁)`, the inner clock
`T_in = T₁` (`σ`) or `T₂`, `w_in = w(T_in)` and `Q = w_in + L`, the kernel
arguments are the residual layer point with rate `L / D`, left amplitudes
`C_j T₁^{a_j} u_L^{b_j} h(T₁)^{a_j} e^{κ b_j A₁}` (times `(Q / w(T₁))^{a_j}`
when `T₁` is the outer end), right amplitudes likewise at `T₂`, input
`y_F - κ A₁`, and parameter the ordinary block, the pure slots at `T_in`,
`γ / w_in` and `L / w_in`. The output is `log u_R + y_B - log u_L - κ A₂`.
The forward trim argument is the large-weight argument from `(T_L, u_L)` to
`T₁`, the backward one from `(T_R, u_R)` to `T₂`.
Source: 10-terminal.tex:519-530; 11-counting.tex:315-434.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (sgnB rdB rdC rdO rdClockL rdStateL rdClockR rdStateR lpDim ClockPar)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-- The data of a residual layer letter of annulus data. -/
structure LyLetterData (N : AnnulusData P ε) where
  K : LyConst
  ω₀ : Space N.factor.ordinaryCount
  W : LyRoom N.factor.field.value N.profiles.clockPower N.profiles.statePower ω₀ K
  κ : Bool
  σ : Bool
  D : ℕ
  Δ : ℝ
  c : ℝ × Space (lyDim N.factor.ordinaryCount N.profiles.count)
  hc : c ∈ W.centerSet
  R : LayerRoom (W.spec (sgnB κ * sgnB σ) σ D c hc)
  opF : BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount)
  opB : BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount)
  Cw : ℝ
  Δ_pos : 0 < Δ
  Δ_cut : 2 * Δ ≤ Cw

namespace LyLetterData

variable {N : AnnulusData P ε} (G : LyLetterData N)

/-- The layer spec of the letter. -/
abbrev spec : LayerSpec := G.W.spec (sgnB G.κ * sgnB G.σ) G.σ G.D G.c G.hc

section Raw

variable (B : ℝ) (Cf : Space N.profiles.count) (O : Space N.factor.ordinaryCount)

/-- The forward trim clock `T₁ = T_L + σ Δ / (κ B)`. -/
def T₁ (TL : ℝ) : ℝ := TL + sgnB G.σ * G.Δ / (sgnB G.κ * B)

/-- The backward trim clock `T₂ = T_R - σ Δ / (κ B)`. -/
def T₂ (TR : ℝ) : ℝ := TR - sgnB G.σ * G.Δ / (sgnB G.κ * B)

/-- The action `w(T) = κ B T (H₀ h)(T)` at a clock `T`. -/
def wE (T : ℝ) : ℝ := G.W.Rd.actE (sgnB G.κ) B Cf O (Real.log T)

/-- The invariant `γ` at the left clock. -/
def gE (TL : ℝ) : ℝ := G.W.Rd.gamE (sgnB G.κ) B Cf O (Real.log TL)

/-- The action increment `A(T)` from the left clock. -/
def incE (TL T : ℝ) : ℝ :=
  G.wE B Cf O T - G.wE B Cf O TL + G.gE B Cf O TL * Real.log (G.wE B Cf O T / G.wE B Cf O TL)

/-- The action increment `A₁` at the forward trim clock. -/
def inc₁ (TL : ℝ) : ℝ := G.incE B Cf O TL (G.T₁ B TL)

/-- The action increment `A₂` at the backward trim clock. -/
def inc₂ (TL TR : ℝ) : ℝ := G.incE B Cf O TL (G.T₂ B TR)

/-- The action length `L = σ (A₂ - A₁)`. -/
def lenE (TL TR : ℝ) : ℝ := sgnB G.σ * (G.inc₂ B Cf O TL TR - G.inc₁ B Cf O TL)

/-- The inner clock. -/
def TinE (TL TR : ℝ) : ℝ := if G.σ then G.T₁ B TL else G.T₂ B TR

/-- The inner action `w_in`. -/
def winE (TL TR : ℝ) : ℝ := G.wE B Cf O (G.TinE B TL TR)

/-- The outer action `Q = w_in + L`. -/
def QE (TL TR : ℝ) : ℝ := G.winE B Cf O TL TR + G.lenE B Cf O TL TR

/-- The left amplitudes. -/
def leftE (TL uL TR : ℝ) : Space N.profiles.count := fun j =>
  if leftSide (sgnB G.κ * sgnB G.σ) N.profiles.statePower j then
    G.W.Rd.slotE Cf O (Real.log (G.T₁ B TL)) (Real.log uL) j *
      Real.exp (sgnB G.κ * (N.profiles.statePower j : ℝ) * G.inc₁ B Cf O TL) *
      (if G.σ then 1 else Real.rpow (G.QE B Cf O TL TR / G.wE B Cf O (G.T₁ B TL))
        ((N.profiles.clockPower j : ℚ) : ℝ))
  else 0

/-- The right amplitudes. -/
def rightE (TL uL TR : ℝ) : Space N.profiles.count := fun j =>
  if rightSide (sgnB G.κ * sgnB G.σ) N.profiles.statePower j then
    G.W.Rd.slotE Cf O (Real.log (G.T₂ B TR)) (Real.log uL) j *
      Real.exp (sgnB G.κ * (N.profiles.statePower j : ℝ) * G.inc₂ B Cf O TL TR) *
      (if G.σ then Real.rpow (G.QE B Cf O TL TR / G.wE B Cf O (G.T₂ B TR))
        ((N.profiles.clockPower j : ℚ) : ℝ) else 1)
  else 0

/-- The input `y_F - κ A₁`. -/
def zinE (TL yF : ℝ) : ℝ := yF - sgnB G.κ * G.inc₁ B Cf O TL

/-- The parameter: ordinary block, pure inner slots with `γ / w_in`, and
`L / w_in`. -/
def paramE (TL uL TR : ℝ) : Space (lyDim N.factor.ordinaryCount N.profiles.count) :=
  Hilbert16.BoxKernels.mkArg O
    (Fin.snoc (fun j => if N.profiles.statePower j = 0 then
        G.W.Rd.slotE Cf O (Real.log (G.TinE B TL TR)) (Real.log uL) j else 0)
      (G.gE B Cf O TL / G.winE B Cf O TL TR))
    (G.lenE B Cf O TL TR / G.winE B Cf O TL TR)

/-- The raw kernel arguments. -/
def kargRaw (TL uL TR yF : ℝ) : LayerPoint G.spec :=
  lyPoint G.spec (G.lenE B Cf O TL TR / G.D) (G.leftE B Cf O TL uL TR) (G.rightE B Cf O TL uL TR)
    (G.zinE B Cf O TL yF) (G.paramE B Cf O TL uL TR)

/-- The raw output `log u_R + y_B - log u_L - κ A₂`. -/
def outRaw (TL uL TR uR yB : ℝ) : ℝ :=
  Real.log uR + yB - Real.log uL - sgnB G.κ * G.inc₂ B Cf O TL TR

/-- The raw forward trim argument. -/
def argsFRaw (TL uL : ℝ) : ClockPar N.profiles.count N.factor.ordinaryCount :=
  lgArgsRaw N.profiles.clockPower N.profiles.statePower B Cf O TL uL (G.T₁ B TL)

/-- The raw backward trim argument. -/
def argsBRaw (TR uR : ℝ) : ClockPar N.profiles.count N.factor.ordinaryCount :=
  lgArgsRaw N.profiles.clockPower N.profiles.statePower B Cf O TR uR (G.T₂ B TR)

end Raw

section Letter

variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

local notation "LP" => Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)
local notation "rB" x:max => rdB L0 N.profiles.count N.factor.ordinaryCount x
local notation "rC" x:max => rdC L0 N.profiles.count N.factor.ordinaryCount x
local notation "rO" x:max => rdO L0 N.profiles.count N.factor.ordinaryCount x
local notation "rTL" x:max => rdClockL L0 N.profiles.count N.factor.ordinaryCount i x
local notation "rUL" x:max => rdStateL L0 N.profiles.count N.factor.ordinaryCount i x
local notation "rTR" x:max => rdClockR L0 N.profiles.count N.factor.ordinaryCount j x
local notation "rUR" x:max => rdStateR L0 N.profiles.count N.factor.ordinaryCount j x

/-- The forward trim argument at a base point. -/
def argsF (x : LP) : ClockPar N.profiles.count N.factor.ordinaryCount :=
  G.argsFRaw (rB x) (rC x) (rO x) (rTL x) (rUL x)

/-- The backward trim argument at a base point. -/
def argsB (x : LP) : ClockPar N.profiles.count N.factor.ordinaryCount :=
  G.argsBRaw (rB x) (rC x) (rO x) (rTR x) (rUR x)

/-- The kernel arguments at a base point. -/
def kargs (x : LP) : LayerPoint G.spec :=
  G.kargRaw (rB x) (rC x) (rO x) (rTL x) (rUL x) (rTR x) (G.opF.value (G.argsF L0 i x))

/-- The output at a base point. -/
def output (x : LP) : ℝ :=
  G.outRaw (rB x) (rC x) (rO x) (rTL x) (rUL x) (rTR x) (rUR x) (G.opB.value (G.argsB L0 j x))

/-- The mismatch at a base point. -/
def mismatch (x : LP) : ℝ := G.output L0 i j x - G.R.kernel.transfer (G.kargs L0 i j x)

/-- Base points with positive chart slots, `κ B > 0`, both end weights above
the cut, the trim clocks in the order of the orientation, the four reading
points in the operation balls, both trim arguments in their operation balls
and the action increasing along the orientation. -/
def preSet : Set LP :=
  LongLetterData.posSet L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i j ∩
    {x | 0 < sgnB G.κ * rB x ∧ G.Cw < sgnB G.κ * rB x * rTL x ∧
      G.Cw < sgnB G.κ * rB x * rTR x ∧
      2 * G.Δ < sgnB G.σ * (sgnB G.κ * rB x) * (rTR x - rTL x) ∧
      readIn N (rO x) (rC x) (Real.log (rTL x)) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2) ∧
      readIn N (rO x) (rC x) (Real.log (rTR x)) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2) ∧
      readIn N (rO x) (rC x) (Real.log (G.T₁ (rB x) (rTL x))) ∈
        ball (readCenter G.ω₀) (G.K.ρ₁ / 2) ∧
      readIn N (rO x) (rC x) (Real.log (G.T₂ (rB x) (rTR x))) ∈
        ball (readCenter G.ω₀) (G.K.ρ₁ / 2) ∧
      G.argsF L0 i x ∈ ball G.opF.center G.opF.radius ∧
      G.argsB L0 j x ∈ ball G.opB.center G.opB.radius ∧
      0 < G.lenE (rB x) (rC x) (rO x) (rTL x) (rTR x)}

/-- The admitted base: pre-base points with admitted kernel arguments. -/
def base : Set LP := G.preSet L0 i j ∩ {x | G.kargs L0 i j x ∈ G.R.domain}

end Letter

end LyLetterData

end Hilbert16.PowerAnnuli
