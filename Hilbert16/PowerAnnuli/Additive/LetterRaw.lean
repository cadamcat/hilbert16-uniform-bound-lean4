import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.PowerAnnuli.Additive.AdditivePoint
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.Family
import Hilbert16.PowerAnnuli.Additive.LetterRead
import Hilbert16.PowerAnnuli.Additive.Pending.ReadAnalytic
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.Long.LongPresentation
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# Residual additive letters: raw kernel arguments

The kernel arguments of a residual additive letter as functions of the field
block `(B, C, O)`, the logarithmic clocks `l_q`, `l_p` of the end with the
smaller and the larger action clock and the logarithmic states of the left
and right ends. With the pure profiles `X⁰_j = C_j e^{a_j l}` (`b_j = 0`) at
an end, the action clock is `w = κ B e^{l} H₀ h`, the invariant
`γ = κ B e^{l} R`, the outer value `Q = w_p / D + (γ_q / D) log (w_p / w_q)`
(the logarithm split into `l_p - l_q` and the logarithms of `H₀ h`), the
ratio `δ = R / (H₀ h)` at the inner end, and the slots
`C_j e^{a_j l + b_j v} h^{a_j}`. Every amplitude is anchored at the left
state: in the forward orientation (inner end on the left) the right
amplitudes carry `e^{κ b_j D (Q - q)}`, in the reversed one the left
amplitudes carry `e^{-κ b_j D (Q - q)}`. The input is `0` (forward) or
`v_R - v_L + κ D (Q - q)` (reversed); the output is
`v_R - v_L - κ D (Q - q)` (forward) or `0` (reversed).
Source: 10-terminal.tex:486-517.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}

section Pure

variable (N)

/-- The pure profiles at the logarithmic clock `lg`; fast slots zero. -/
def pureY (Cf : Space N.profiles.count) (lg : ℝ) : Space N.profiles.count := fun j =>
  if N.profiles.statePower j = 0 then Cf j * Real.exp ((N.profiles.clockPower j : ℝ) * lg) else 0

/-- The reading point: ordinary block and pure profiles. -/
def readIn (O : Space N.factor.ordinaryCount) (Cf : Space N.profiles.count) (lg : ℝ) :
    Space (N.factor.ordinaryCount + N.profiles.count) :=
  Fin.append O (pureY N Cf lg)

end Pure

namespace AnnularResidual

variable (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ) (D : ℕ) (rev : Bool)
variable (B : ℝ) (Cf : Space N.profiles.count) (O : Space N.factor.ordinaryCount)

/-- The action clock `w = κ B e^{l} H₀ h` at an end. -/
def actE (lg : ℝ) : ℝ := κ * B * Real.exp lg * Rd.actRe (readIn N O Cf lg)

/-- The invariant `γ = κ B e^{l} R` at an end. -/
def gamE (lg : ℝ) : ℝ := κ * B * Real.exp lg * Rd.restRe (readIn N O Cf lg)

/-- The outer value `Q` in the rescaled clock. -/
def outerE (lq lp : ℝ) : ℝ :=
  Rd.actE κ B Cf O lp / D + Rd.gamE κ B Cf O lq / D *
    (lp - lq + (Rd.logActRe (readIn N O Cf lp) - Rd.logActRe (readIn N O Cf lq)))

/-- The action increment `Q - q`. -/
def dQE (lq lp : ℝ) : ℝ := Rd.outerE κ D B Cf O lq lp - Rd.actE κ B Cf O lq / D

/-- The ratio `δ = R / (H₀ h)` at the inner end. -/
def deltaE (lq : ℝ) : ℝ := Rd.restRe (readIn N O Cf lq) / Rd.actRe (readIn N O Cf lq)

/-- The slot `C_j e^{a_j l + b_j v} h^{a_j}`. -/
def slotE (lg lv : ℝ) (j : Fin N.profiles.count) : ℝ :=
  Cf j * Real.exp ((N.profiles.clockPower j : ℝ) * lg + (N.profiles.statePower j : ℝ) * lv) *
    Rd.shPowRe (N.profiles.clockPower j) (readIn N O Cf lg)

/-- The outer ratio `Q / p`. -/
def ratioE (lq lp : ℝ) : ℝ := Rd.outerE κ D B Cf O lq lp / (Rd.actE κ B Cf O lp / D)

/-- The anchoring power `(Q / p)^{a_j}`. -/
def powE (lq lp : ℝ) (j : Fin N.profiles.count) : ℝ :=
  Real.rpow (Rd.ratioE κ D B Cf O lq lp) (N.profiles.clockPower j : ℝ)

/-- The slow amplitudes, anchored at the left state `lv`. -/
def slowE (lq lp lv : ℝ) : Space (N.profiles.count + 1) :=
  Fin.snoc (fun j => if N.profiles.statePower j = 0 then
      (if N.profiles.clockPower j < 0 then Rd.slotE Cf O lq lv j
        else Rd.slotE Cf O lp lv j * Rd.powE κ D B Cf O lq lp j)
    else 0) (Rd.deltaE Cf O lq)

/-- The left amplitudes, anchored at the left state `lv`. -/
def leftE (lq lp lv : ℝ) : Space N.profiles.count := fun j =>
  if leftSide κ N.profiles.statePower j then
    Rd.slotE Cf O lq lv j * Real.exp ((if rev then -(κ * D) else 0) *
      (N.profiles.statePower j : ℝ) * Rd.dQE κ D B Cf O lq lp)
  else 0

/-- The right amplitudes, anchored at the left state `lv`. -/
def rightE (lq lp lv : ℝ) : Space N.profiles.count := fun j =>
  if rightSide κ N.profiles.statePower j then
    Rd.slotE Cf O lp lv j * Real.exp ((if rev then 0 else κ * D) *
      (N.profiles.statePower j : ℝ) * Rd.dQE κ D B Cf O lq lp) * Rd.powE κ D B Cf O lq lp j
  else 0

/-- The input state. -/
def inputE (lq lp lvL lvR : ℝ) : ℝ :=
  if rev then lvR - lvL + κ * D * Rd.dQE κ D B Cf O lq lp else 0

/-- The output state. -/
def outputE (lq lp lvL lvR : ℝ) : ℝ :=
  if rev then 0 else lvR - lvL - κ * D * Rd.dQE κ D B Cf O lq lp

/-- The raw kernel arguments. -/
def kargsE (lq lp lvL lvR : ℝ) : BPt N :=
  (additiveLayout (N.profiles.count + 1) N.profiles.count N.profiles.count
    N.factor.ordinaryCount).symm
    (Rd.actE κ B Cf O lq / D, Rd.outerE κ D B Cf O lq lp, Rd.deltaE Cf O lq,
      Rd.slowE κ D B Cf O lq lp lvL, Rd.leftE κ D rev B Cf O lq lp lvL,
      Rd.rightE κ D rev B Cf O lq lp lvL, Rd.inputE κ D rev B Cf O lq lp lvL lvR, O)

end AnnularResidual

section Letter

variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

local notation "LP" => Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)

/-- The logarithmic clock of the inner end (`rev`: the right end). -/
def lgIn (rev : Bool) (x : LP) : ℝ :=
  if rev then LongLetterData.lgR L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) j x
  else LongLetterData.lgL L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i x

/-- The logarithmic clock of the outer end (`rev`: the left end). -/
def lgOut (rev : Bool) (x : LP) : ℝ :=
  if rev then LongLetterData.lgL L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i x
  else LongLetterData.lgR L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) j x

/-- Base points with positive chart slots, both reading points in the
operation balls and `κ B > 0`. -/
def addPre0 (ω₀ : Space N.factor.ordinaryCount) (ρ₁ κ : ℝ) : Set LP :=
  LongLetterData.posSet L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i j ∩
    {x | readIn N (rdO L0 _ _ x) (rdC L0 _ _ x)
          (LongLetterData.lgL L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i x) ∈
          ball (readCenter ω₀) (ρ₁ / 2) ∧
        readIn N (rdO L0 _ _ x) (rdC L0 _ _ x)
          (LongLetterData.lgR L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) j x) ∈
          ball (readCenter ω₀) (ρ₁ / 2) ∧
        0 < κ * rdB L0 N.profiles.count N.factor.ordinaryCount x}

namespace AnnularResidual

variable (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ) (D : ℕ) (rev : Bool)

/-- The kernel arguments of a residual additive letter at a base point. -/
def addKargs (x : LP) : BPt N :=
  Rd.kargsE κ D rev (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x)
    (lgIn L0 i j (N := N) rev x) (lgOut L0 i j (N := N) rev x)
    (LongLetterData.lvL L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i x)
    (LongLetterData.lvR L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) j x)

/-- The output of a residual additive letter at a base point. -/
def addOutput (x : LP) : ℝ :=
  Rd.outputE κ D rev (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x)
    (lgIn L0 i j (N := N) rev x) (lgOut L0 i j (N := N) rev x)
    (LongLetterData.lvL L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i x)
    (LongLetterData.lvR L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) j x)

/-- Base points that also clear the weight cut at both ends, with the inner
action below the outer one and the outer ratio within `1/2` of `1`. -/
def addPre (Cw : ℝ) : Set LP :=
  addPre0 L0 i j ω₀ ρ₁ κ ∩
    {x | Cw < κ * rdB L0 N.profiles.count N.factor.ordinaryCount x *
          Real.exp (LongLetterData.lgL L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i x) ∧
        Cw < κ * rdB L0 N.profiles.count N.factor.ordinaryCount x *
          Real.exp (LongLetterData.lgR L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) j x) ∧
        Rd.actE κ (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x) (lgIn L0 i j (N := N) rev x) <
          Rd.actE κ (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x) (lgOut L0 i j (N := N) rev x) ∧
        |Rd.ratioE κ D (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x) (lgIn L0 i j (N := N) rev x)
          (lgOut L0 i j (N := N) rev x) - 1| < 1 / 2}

/-- The admitted base for a kernel domain `Kd`. -/
def addBase (Cw : ℝ) (Kd : Set (BPt N)) : Set LP :=
  Rd.addPre L0 i j κ D rev Cw ∩ {x | Rd.addKargs L0 i j κ D rev x ∈ Kd}

end AnnularResidual

end Letter

end Hilbert16.PowerAnnuli
