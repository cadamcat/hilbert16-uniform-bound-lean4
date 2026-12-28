import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSlot
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledPowerInduction
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListRecut
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledRebuildHead
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedRecut
import Hilbert16.CleanRoom.Calculus.ScheduledUniformRecut
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
/-! # The finite data retained between stages of the chart induction

Keep the measured occurrence list, its common frame and the selection
of visible entries. Restriction of the real product and selection of
entries preserve these data. The context occurrence remains in the
underlying list even if a selection omits it.
Source: `04-calculus.tex:197–241,623–652,663–694,927–939,1077–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint JointGrowth JointGrowth.LaterWordsDraft JointGrowth.ReserveDraft
open Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v s r : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C} {X : Fin s → PacketCore Tag F n b}
  {U : Set (Space n)} {W : Set (Space k)}

def ScheduledFrameSeed.recut (seed : ScheduledFrameSeed V near order Y)
    (context : Inside C U W) (inside : ∀ i, Inside (Y i).core U W) (nonempty : W.Nonempty) :
    ScheduledFrameSeed (V.recut context) near order (fun i => recutAtom (Y i) context (inside i)) where
  law := seed.law.recut context inside nonempty
  covers _ := Subset.rfl
  head := by
    obtain ⟨i, same⟩ := seed.head
    exact ⟨i, recut_congr same (inside i)⟩
  growth := seed.growth
  shape := seed.shape
  answers := seed.answers.recut context inside nonempty
  short := seed.short.recut context inside nonempty
  full := seed.full.recut context inside nonempty

def SeededOn (V : ServedChart C) (order : ℕ) (X : Fin s → PacketCore Tag F n b) : Prop :=
  (∃ area, CommonFrameRooms V area) ∧
  ∃ (near : ℕ → Set (ComplexSpace n)) (v : ℕ) (Y : Fin v → FrameAtom C) (index : Fin s → Fin v),
    (∀ i, (Y (index i)).core = X i) ∧ Nonempty (ScheduledFrameSeed V near order Y)

theorem SeededOn.select (h : SeededOn V order X) (pick : Fin r → Fin s) :
    SeededOn V order (fun i => X (pick i)) := by
  obtain ⟨fixed, area, v, Y, index, same, seed⟩ := h
  exact ⟨fixed, area, v, Y, index ∘ pick, fun i => same (pick i), seed⟩

theorem SeededOn.recut (h : SeededOn V order X) (context : Inside C U W)
    (inside : ∀ i, Inside (X i) U W) (nonempty : W.Nonempty) :
    SeededOn (V.recut context) order (fun i => Hilbert16.CleanRoom.recut (X i) U W (inside i)) := by
  obtain ⟨⟨area, fixed⟩, box, v, Y, index, same, ⟨seed⟩⟩ := h
  have fits (i : Fin v) : Inside (Y i).core U W :=
    ⟨context.1, context.2.1, context.2.2.1, context.2.2.2.trans (seed.covers i)⟩
  exact ⟨⟨area, fixed⟩, box, v, fun i => recutAtom (Y i) context (fits i), index,
    fun i => recut_congr (same i) (fits (index i)), ⟨seed.recut context fits nonempty⟩⟩

theorem SourcedAtPowers.seeded (h : SourcedAtPowers V order Y) (index : Fin s → Fin v) :
    SeededOn V order (fun i => (Y (index i)).core) := by
  obtain ⟨area, ⟨H⟩⟩ := h.full
  exact ⟨h.common, area, v, Y, index, fun _ => rfl, ⟨H.seed⟩⟩

theorem SeededOn.restore (h : SeededOn V order X)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (evolution : DirectWindowEvolution C) (regime : PacketRegimeWitness C) :
    ∃ area, ScheduledSourcedOn V area order X := by
  obtain ⟨⟨_, fixed⟩, _, v, Y, index, same, ⟨seed⟩⟩ := h
  obtain ⟨area, chart⟩ := (seed.atPowers close operands evolution fixed regime).full
  exact ⟨area, v, Y, index, same, chart⟩

#print axioms ScheduledFrameSeed.recut
#print axioms SeededOn.select
#print axioms SeededOn.recut
#print axioms SourcedAtPowers.seeded
#print axioms SeededOn.restore

end Hilbert16.CleanRoom.Route
