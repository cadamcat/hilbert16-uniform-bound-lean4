import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSlot
import Hilbert16.CleanRoom.Calculus.ScheduledRebuildHead
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedRecut
/-! # The finite data retained between stages of the chart induction

Keep the measured occurrence list, its common frame and the selection
of visible entries. Restriction of the real product and selection of
entries preserve these data. The context occurrence remains in the
underlying list even if a selection omits it.
Source: `04-calculus.tex:197–241,623–652,663–694,927–939,1077–1087`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint JointGrowth JointGrowth.LaterWordsDraft JointGrowth.ReserveDraft
open Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v s r : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C} {X : Fin s → PacketCore Tag F n b}
  {U : Set (Space n)} {W : Set (Space k)}

def SeededOn (V : ServedChart C) (order : ℕ) (X : Fin s → PacketCore Tag F n b) : Prop :=
  (∃ area, CommonFrameRooms V area) ∧
  ∃ (near : ℕ → Set (ComplexSpace n)) (v : ℕ) (Y : Fin v → FrameAtom C) (index : Fin s → Fin v),
    (∀ i, (Y (index i)).core = X i) ∧ Nonempty (ScheduledFrameSeed V near order Y)

theorem SeededOn.restore (h : SeededOn V order X)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (evolution : DirectWindowEvolution C) (regime : PacketRegimeWitness C) :
    ∃ area, ScheduledSourcedOn V area order X := by
  obtain ⟨⟨_, fixed⟩, _, v, Y, index, same, ⟨seed⟩⟩ := h
  obtain ⟨area, chart⟩ := (seed.atPowers close operands evolution fixed regime).full
  exact ⟨area, v, Y, index, same, chart⟩

end Hilbert16.CleanRoom.Route
