import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.ScheduledFullComparison
import Hilbert16.CleanRoom.Calculus.ScheduledChartSolved
import Hilbert16.CleanRoom.Calculus.ScheduledUniformCopies
/-! # The selected old list for a sheet computation

Retain the answers at precisely the displayed occurrences. For each
positive occurrence use the cleanup on its own earlier chart, with
the same determination, native paths and working reserve.
Source: `04-calculus.tex:197–241,494–537,795–869,1068–1087`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Series
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {V : ServedChart K} {old : Fin v → FrameAtom K}
  {order : ℕ} {near : ℕ → Set (ComplexSpace n)}

structure ScheduledTrialInput (V : ServedChart K) (old : Fin v → FrameAtom K) where
  growth : Fin v → PacketRequest m n k b → ℝ
  shape : ∀ e R Q, R.SameGrowthShape Q → growth e R = growth e Q
  answers : PreparedListAnswerData V old growth
  short : answers.ShortWindows
  floors : answers.UniformFloors
  cleanup : ∀ x, (old x).core.tree.array.IsPositive →
    ∃ (D : PacketData (old x).core) (T : RoomComplexPathSupply (old x).core D),
      SelectedBoundedPreparedRepliesInReservedClasses D T V.mark ∧ DatumReceipts D ∧ CarriedOn D V.chart V.power

def ScheduledSourcedChart.trialInput (H : ScheduledSourcedChart V near order old)
    (close : UsesPaidContinuations K) (operands : DerivativeRule.PreparedOperands K)
    (pick : Fin s → Fin v) : ScheduledTrialInput V (old ∘ pick) where
  growth e := H.growth (pick e)
  shape e := H.shape (pick e)
  answers := H.answers.toPreparedListAnswerData.comap pick
  short := H.short.comap pick
  floors := H.floors.comap pick
  cleanup e positive := by
    refine ⟨H.datum (pick e), H.paths (pick e), H.equationReplies close operands (pick e) positive, H.data _, ?_⟩
    unfold CarriedOn
    rw [H.carriers]
    exact ⟨rfl, rfl, rfl⟩

theorem ScheduledSourcedOn.trialInput {Y : Fin s → FrameAtom K}
    (input : ScheduledSourcedOn V near order (fun e => (Y e).core))
    (close : UsesPaidContinuations K) (operands : DerivativeRule.PreparedOperands K) :
    Nonempty (ScheduledTrialInput V Y) := by
  obtain ⟨_, members, index, same, ⟨H⟩⟩ := input
  have eq : members ∘ index = Y := funext fun e => FrameAtom.eq_of_core (same e)
  exact ⟨eq ▸ H.trialInput close operands index⟩

end Hilbert16.CleanRoom.Route
