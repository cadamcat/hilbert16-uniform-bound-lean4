import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.Pending.AddBKernel
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# The residual additive point of an actual passage

Between a time `t_q` of smaller action clock and a time `t_p` of larger
action clock of an actual residual path, the residual additive point in the
rescaled clock `W = w / D` has inner action `q = w(t_q)/D`, outer value
`Q = w(t_p)/D + (γ/D) log (w(t_p)/w(t_q))`, `δ = γ / w(t_q)`, slow amplitudes
(the shifted pure profiles at `t_q` for negative powers, at `t_p` times
`(Q D / w(t_p))^{a_j}` for positive powers, and `δ` for the ratio), left
amplitudes (fast slots with `κ b_j < 0` at `t_q`), right amplitudes (fast
slots with `κ b_j > 0` at `t_p`, times `e^{-b_j z(t_p)}` and the same power;
the left ones likewise times `e^{-b_j z(t_q)}`), input `z(t_q)` and the ordinary
block, where `z` is the residual from a reference time at one of the two ends.
Source: 10-terminal.tex:486-517.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC mkArg mkArgC)

/-- The charge unit of a frame: the product of the denominators of its
profile state powers. -/
def frameUnit (F : TerminalAnalyticFrame) : ℕ := ∏ q ∈ F.profilePowers, q.2.den

theorem frameUnit_pos (F : TerminalAnalyticFrame) : 0 < frameUnit F :=
  Finset.prod_pos fun q _ => q.2.den_pos

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
variable (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)

/-- The argument space of the residual additive kernels of annulus data. -/
abbrev BPt (N : AnnulusData P ε) : Type :=
  Space (1 + (1 + (1 + ((N.profiles.count + 1) + (N.profiles.count +
    (N.profiles.count + (1 + N.factor.ordinaryCount)))))))

namespace AnnularResidual

/-- The real residual slot `X_j h^{a_j}` at a time. -/
def slotAt (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ)
    (j : Fin N.profiles.count) : ℝ :=
  (argProfC (argAt N V curve s) j *
    Rd.shift (argAt N V curve s) ^ (((N.profiles.clockPower j : ℚ)) : ℂ)).re

/-- The outer action value `Q`, in the rescaled clock. -/
def outerAt (D : ℕ) (V : PolynomialVectorField) (curve : ℝ → Plane) (tq tp : ℝ) : ℝ :=
  Rd.wAt V curve tp / D +
    Rd.gammaAt V curve tq / D * Real.log (Rd.wAt V curve tp / Rd.wAt V curve tq)

/-- The ratio `δ = γ / q`. -/
def deltaAt (V : PolynomialVectorField) (curve : ℝ → Plane) (tq : ℝ) : ℝ :=
  Rd.gammaAt V curve tq / Rd.wAt V curve tq

/-- The anchoring factor `(Q / p)^{a_j}` of a positive power at the outer end. -/
def outerPow (D : ℕ) (V : PolynomialVectorField) (curve : ℝ → Plane) (tq tp : ℝ)
    (j : Fin N.profiles.count) : ℝ :=
  Real.rpow (Rd.outerAt D V curve tq tp / (Rd.wAt V curve tp / D))
    ((N.profiles.clockPower j : ℚ) : ℝ)

/-- The slow amplitudes. -/
def slowAmpAt (D : ℕ) (V : PolynomialVectorField) (curve : ℝ → Plane) (tq tp : ℝ) :
    Space (N.profiles.count + 1) :=
  Fin.snoc (fun j => if N.profiles.statePower j = 0 then
      (if N.profiles.clockPower j < 0 then Rd.slotAt V curve tq j
        else Rd.slotAt V curve tp j * Rd.outerPow D V curve tq tp j)
    else 0) (Rd.deltaAt V curve tq)

/-- The left amplitudes, for the residual from the reference time `tr`. -/
def leftAmpAt (κ : ℝ) (V : PolynomialVectorField) (curve : ℝ → Plane) (tq tr : ℝ) :
    Space N.profiles.count :=
  fun j => if leftSide κ N.profiles.statePower j then
      Rd.slotAt V curve tq j * Real.exp (-(N.profiles.statePower j : ℝ) * Rd.zAt V curve tr tq)
    else 0

/-- The right amplitudes, for the residual from the reference time `tr`. -/
def rightAmpAt (κ : ℝ) (D : ℕ) (V : PolynomialVectorField) (curve : ℝ → Plane)
    (tq tp tr : ℝ) : Space N.profiles.count :=
  fun j => if rightSide κ N.profiles.statePower j then
      Rd.slotAt V curve tp j * Real.exp (-(N.profiles.statePower j : ℝ) * Rd.zAt V curve tr tp) *
        Rd.outerPow D V curve tq tp j
    else 0

/-- The residual additive point of the passage from `t_q` to `t_p`, for the
residual from the reference time `t_r` (one of the two ends). -/
def addPhysPoint (κ : ℝ) (D : ℕ) (V : PolynomialVectorField) (curve : ℝ → Plane)
    (tq tp tr : ℝ) : BPt N :=
  (additiveLayout (N.profiles.count + 1) N.profiles.count N.profiles.count
    N.factor.ordinaryCount).symm
    (Rd.wAt V curve tq / D, Rd.outerAt D V curve tq tp, Rd.deltaAt V curve tq,
      Rd.slowAmpAt D V curve tq tp, Rd.leftAmpAt κ V curve tq tr,
      Rd.rightAmpAt κ D V curve tq tp tr, Rd.zAt V curve tr tq, N.factor.ordinary (A.parameter V))

end AnnularResidual

end Hilbert16.PowerAnnuli
