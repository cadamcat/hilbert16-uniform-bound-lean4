import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledAllActive
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFrame
import Hilbert16.CleanRoom.Calculus.ScheduledDirectHead
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSlot
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledPowerInduction
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListFrame
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListPower
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSolvedInduction
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedData
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
import Hilbert16.CleanRoom.Calculus.ScheduledUniformPower
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedMemberReads
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Rebuilding the native sources of an existing chart

At a smaller side power use the original answer data, retaining all
occurrences even when just one is read. The context occurrence supplies
the native histories at that power, with the original coherence order.
Source: `03-separation.tex:91–147,191–205,1335–1354`,
`04-calculus.tex:34–77,199–241,407–432,663–694,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint JointGrowth JointGrowth.LaterWordsDraft JointGrowth.ReserveDraft Series
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C} {g : Fin v → PacketRequest m n k b → ℝ}
  {D : PreparedListAnswerData V Y g} {area : Set (ComplexSpace n)}

private theorem of_context {K : PacketCore Tag F n b} (eq : K = C) (frame : Series.SameFrame C K)
    (shape : ∀ i R Q, R.SameGrowthShape Q → g i R = g i Q)
    (inside : ∀ i, (Y i).core.realDomain ⊆ C.realDomain)
    (toHead : ∀ i, (Y i).core.realDomain ⊆ K.realDomain)
    (base : NativeHead (D.sameFrame frame) shape toHead)
    (level : base.context.coherenceOrder = order) :
    ∃ B : NativeHead D shape inside, B.context.coherenceOrder = order := by
  subst K
  exact ⟨base, level⟩

set_option maxHeartbeats 3200000 in
theorem rebuildHead (law : ScheduledPreparedFiniteListLaw V near order Y)
    (evolution : DirectWindowEvolution C)
    (fixed : CommonFrameRooms V area)
    (e : Fin v) (head : (Y e).core = C) (regime : PacketRegimeWitness C)
    (shape : ∀ i R Q, R.SameGrowthShape Q → g i R = g i Q)
    (full : D.UniformFloors) :
    ∃ B : NativeHead D.allActive shape law.inside, B.context.coherenceOrder = order := by
  have serve : D.EntryContinuations := full.later
  have frame : Series.SameFrame C (Y e).core := by
    rw [head]
    exact ⟨rfl, rfl, rfl, rfl, rfl, Subset.rfl⟩
  have inside (i) : (Y i).core.realDomain ⊆ (Y e).core.realDomain := (head.symm ▸ law.inside i)
  have next : DirectWindowEvolution (Y e).core := (congrArg DirectWindowEvolution head).mpr (@evolution)
  have marks (l) : TerminalMarksFree ((Y e).core.backgroundAtlas l) := by
    rw [head]
    exact law.background_marks l
  obtain ⟨base, level⟩ := nativeHead_from_direct full.initial serve shape e frame inside fixed
    (head.symm ▸ regime) order (law.coherent e)
    (next.inputs (V := frame.chart V) (frame.readsAtMarks (law.reads.2 e))
      (law.marks e) marks area (g e) order)
  exact of_context head frame shape law.inside inside base level

/-- The measured list and its frame suffice to restore the earlier
histories. The regime can be supplied on the current tail. -/
structure ScheduledFrameSeed (V : ServedChart C) (near : ℕ → Set (ComplexSpace n))
    (order : ℕ) (Y : Fin v → FrameAtom C) where
  law : ScheduledPreparedFiniteListLaw V near order Y
  covers : ∀ i, C.realDomain ⊆ (Y i).core.realDomain
  head : ∃ e, (Y e).core = C
  growth : Fin v → PacketRequest m n k b → ℝ
  shape : ∀ i P Q, P.SameGrowthShape Q → growth i P = growth i Q
  answers : PreparedListAnswerData V Y growth
  short : answers.ShortWindows
  full : answers.UniformFloors

def ScheduledSourcedChart.seed (H : ScheduledSourcedChart V near order Y) :
    ScheduledFrameSeed V near order Y :=
  ⟨H.law, H.covers, H.head, H.growth, H.shape, H.answers.toPreparedListAnswerData, H.short, H.floors⟩

set_option maxHeartbeats 3200000 in
theorem ScheduledFrameSeed.atPowers (seed : ScheduledFrameSeed V near order Y)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (evolution : DirectWindowEvolution C) (fixed : CommonFrameRooms V area)
    (regime : PacketRegimeWitness C) : SourcedAtPowers V order Y := by
  obtain ⟨e, head⟩ := seed.head
  refine ⟨⟨area, fixed⟩, fun p low high => ?_⟩
  have rooms := fixed.atPower low high
  have law := seed.law.atPower_of_service low high (near' := fun _ => area)
    (LaterWordsDraft.PreparedRoomServices.of_fixed rooms.service)
  let D := seed.answers.atPower low high
  have floors : D.UniformFloors := seed.full.atPower low high
  obtain ⟨base, level⟩ := rebuildHead law evolution rooms e head regime seed.shape floors
  exact ⟨_, scheduledChart_of_paid close operands law seed.covers seed.head base.frame level base.receipts
    base.retained base.rate base.classes base.inputs seed.shape floors.allActive.schedule
    ((seed.short.atPower low high).guarded (fun _ a => D.On a univ)) floors.allActive base.sources base.joinless⟩

theorem ScheduledSourcedChart.atPowers (H : ScheduledSourcedChart V near order Y)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (evolution : DirectWindowEvolution C) (fixed : CommonFrameRooms V area) :
    SourcedAtPowers V order Y :=
  H.seed.atPowers close operands evolution fixed H.context.regime

#print axioms rebuildHead
#print axioms ScheduledFrameSeed.atPowers
#print axioms ScheduledSourcedChart.atPowers

end Hilbert16.CleanRoom.Route
