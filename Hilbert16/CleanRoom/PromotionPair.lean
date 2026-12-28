import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationPair
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PromotionEquationSlot
import Hilbert16.CleanRoom.ReplacementPairs
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The assigned equation for a signed promotion

The lower input positions retain their order. The two
terms of the equation are the last independent variable
and the stored width with the prescribed lateral sign.
Source: `05-elimination.tex:103–135,254–269,310–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem Instruction.promotion_slot {d n m k d' n' m' k' : ℕ}
    {f : PacketFormula d n m k} {g : PacketFormula d' n' m' k'}
    (same : Instruction.absorb f = .absorb g) (l : ℕ) (sign : Bool) :
    d = d' ∧ Instruction.absorb (Replacement.promotionEquation d l m k sign) =
      Instruction.absorb (Replacement.promotionEquation d' l m' k' sign) := by
  cases same
  exact ⟨rfl, rfl⟩

namespace LiftRequest.EquationPair

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {slot : ℕ → ℕ}
  {TU TW : Type} {MU MW KU KW NU NW dU dW : ℕ}
  {FU : FlagSignature MU KU} {FW : FlagSignature MW KW}
  {bU : Space (NU + 1)} {bW : Space (NW + 1)}
  {YU : Fin (dU + 1) → RealPacketField TU FU (NU + 1) bU}
  {YW : Fin (dW + 1) → RealPacketField TW FW (NW + 1) bW}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}
  (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
  {q : CommonInputs HU.endpoint HW.endpoint R.mode.fresh}

theorem promotion (keep : q.retains) (late : J.d < dU) (read : slot dU = dW) (sign : Bool) :
    R.EquationPair q slot (Replacement.promotionEquation dU NU MU KU sign)
      (Replacement.promotionEquation dW NW MW KW sign) := by
  have count : NW + 1 = NU + 1 + R.mode.fresh := q.count
  refine diff (position keep _ _ ?_) (.mul (.const _) (.base late read))
  change NW = R.mode.fresh + NU
  omega

#print axioms promotion
#print axioms Instruction.promotion_slot

end LiftRequest.EquationPair
end Hilbert16.CleanRoom
