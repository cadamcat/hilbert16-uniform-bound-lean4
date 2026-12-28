import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationPair
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The assigned equations for a replacement

Every occurrence of the last stored scalar reads its
assigned slot. The two interchanged coordinates have the
last two positions after the initial offset, and the same
positive power is taken on both lists.
Source: `05-elimination.tex:254–269,310–332,710–724,917–926`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest.EquationPair

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D U W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {p : CommonInputs U W R.mode.fresh} {slot : ℕ → ℕ}
  {f g : U.Expression} {f' g' : W.Expression}

theorem power (pair : R.EquationPair p slot f f') (l : ℕ) :
    R.EquationPair p slot (f.pow l) (f'.pow l) := by
  induction l with
  | zero => exact .const 1
  | succ l ih => exact .mul ih pair

theorem diff (left : R.EquationPair p slot f f') (right : R.EquationPair p slot g g') :
    R.EquationPair p slot (f.diff g) (f'.diff g') :=
  .add left (.mul (.const (-1)) right)

theorem position (keep : p.retains) (i : Fin U.n) (j : Fin W.n)
    (same : j.val = R.mode.fresh + i.val) :
    R.EquationPair p slot (.ordinary i) (.ordinary j) := by
  rw [show j = p.ordinary i from Fin.ext (same.trans (keep i).symm)]
  exact .ordinary i

variable {TU TW : Type} {MU MW KU KW NU NW dU dW : ℕ}
  {FU : FlagSignature MU KU} {FW : FlagSignature MW KW}
  {bU : Space (NU + 2)} {bW : Space (NW + 2)}
  {YU : Fin (dU + 1) → RealPacketField TU FU (NU + 2) bU}
  {YW : Fin (dW + 1) → RealPacketField TW FW (NW + 2) bW}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}
  (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
  {q : CommonInputs HU.endpoint HW.endpoint R.mode.fresh}

theorem regular (keep : q.retains) (late : J.d < dU) (read : slot dU = dW) :
    R.EquationPair q slot (Replacement.regularEquation dU NU MU KU)
      (Replacement.regularEquation dW NW MW KW) := by
  have count : NW + 2 = NU + 2 + R.mode.fresh := q.count
  refine diff (position keep _ _ ?_) (.base late read)
  change NW = R.mode.fresh + NU
  omega

theorem width (keep : q.retains) (late : J.d < dU) (read : slot dU = dW) (power : ℕ) :
    R.EquationPair q slot (Replacement.widthEquation dU NU MU KU power)
      (Replacement.widthEquation dW NW MW KW power) := by
  have count : NW + 2 = NU + 2 + R.mode.fresh := q.count
  refine diff (position keep _ _ ?_) (.mul (EquationPair.power (.base late read) power)
    (position keep _ _ ?_))
  · change NW + 1 = R.mode.fresh + (NU + 1)
    omega
  · change NW = R.mode.fresh + NU
    omega

#print axioms power
#print axioms diff
#print axioms position
#print axioms regular
#print axioms width

end Hilbert16.CleanRoom.LiftRequest.EquationPair
