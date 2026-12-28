import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionLayout
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessLayout
/-! # Layouts of the two kinds of completed transverse substitution

The paired change list determines the passivity of all the remaining
inputs. The permutation and the two lists of readings use only the
center layout, its retained coordinates and the chosen transverse step.
Source: `05-elimination.tex:84–98,233–245,254–269,334–381`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {p : CommonInputs D E R.mode.fresh} {time : ℕ → ℕ}

theorem Chronological.layout (chron : R.Chronological V) (keep : p.retains)
    (stored : V.earlier.StoresOrdinary) (strict : StrictMono time)
    (clock : ∀ i, I.indexAt E V.earlier i = R.referenceIndex (time i)) :
    ∃ (e' r' : ℕ) (M : Layout V e' r'), R.keepsAt M time := by
  cases mode : R.mode with
  | thickness b u f =>
    have thick : R.mode.fresh = 1 := by rw [mode]; rfl
    exact ⟨_, _, _, thicknessLayout_keeps thick chron.1 keep stored chron strict clock⟩
  | promotion d a q ξ =>
    cases e with
    | zero => exact Fin.elim0 ξ
    | succ e => exact ⟨_, _, _, promotionLayout_keeps mode keep stored chron strict clock⟩

#print axioms Chronological.layout

end Hilbert16.CleanRoom.LiftRequest
