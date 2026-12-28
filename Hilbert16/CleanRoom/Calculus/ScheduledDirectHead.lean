import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.ScheduledAllActive
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledDirectPlan
import Hilbert16.CleanRoom.Calculus.ScheduledDirectProduction
import Hilbert16.CleanRoom.Calculus.ScheduledDirectReceipts
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSupply
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledHeadSource
import Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSources
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListFrame
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
import Hilbert16.CleanRoom.Calculus.ScheduledReservedLater
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSolvedInduction
import Hilbert16.CleanRoom.Calculus.ScheduledSourceExtension
import Hilbert16.CleanRoom.Calculus.ScheduledSourceLayer
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The common frame and the native head at a solved occurrence

The ordinary neighborhood and angular cap are those of the selected
sheet graph. A smaller prescribed cap gives a new scalar recording for
any retained derivative history. The largest common cap supplies the
head itself, including its initial joinless selections.
Source: `03-separation.tex:91–147,191–205,1211–1299,1335–1392`,
`04-calculus.tex:34–77,199–241,704–817,927–939,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint JointGrowth JointGrowth.ReserveDraft Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {Y : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} {D : PreparedListAnswerData V Y g}

namespace JointGrowth.ReserveDraft.DirectWindowPlan

variable {P : ScheduledScalarData V.carrier C growth}
  (B : DirectWindowPlan P near) (advance : DirectWindowState.Continues P near)
  (move : B.Rebases advance) (order : ℕ) (coherence : PacketCoherence C order B.firstPlan)

theorem classes : ScheduledPlanClasses (B.datum advance move order coherence) := B.stable

def HasInputs : Prop :=
  ∃ U : RoomComplexPathSupply C (B.datum advance move order coherence),
    MarkedSamples V.mark U.rooms U.evaluations U.ready ∧ ScheduledHalfInputs U

#print axioms classes

end JointGrowth.ReserveDraft.DirectWindowPlan

namespace Route

def DirectWindowInputs (V : ServedChart C) (near : Set (ComplexSpace n))
    (growth : PacketRequest m n k b → ℝ) (order : ℕ) : Prop :=
  ∀ (P : ScheduledScalarData V.carrier C growth) (B : DirectWindowPlan P near)
    (coherence : PacketCoherence C order B.firstPlan),
    ∃ (advance : DirectWindowState.Continues P near) (move : B.Rebases advance),
      B.HasInputs advance move order coherence

set_option maxHeartbeats 3400000 in
theorem nativeHead_from_direct (initial : D.MeasuredFirst) (serve : D.EntryContinuations)
    (shape : ∀ e R Q, R.SameGrowthShape Q → g e R = g e Q) (e : Fin v)
    (frame : Series.SameFrame C (Y e).core)
    (inside : ∀ i, (Y i).core.realDomain ⊆ (Y e).core.realDomain)
    (fixed : CommonFrameRooms V near) (regime : PacketRegimeWitness (Y e).core)
    (order : ℕ) (coherent : ∀ plan : ∀ R, PlannedPacketRequest (Y e).core R, PacketCoherence (Y e).core order plan)
    (inputs : DirectWindowInputs (frame.chart V) near (g e) order) :
    ∃ H : NativeHead (D.allActive.sameFrame frame) shape inside, H.context.coherenceOrder = order := by
  let S := D.sameFrame frame
  have within : (Y e).core.realDomain ⊆ C.realDomain := frame.realDomain
  obtain ⟨upper, pos, programs⟩ := PreparedListAnswerData.directPlans initial serve shape e within fixed regime
  let bounds : ScheduledSourceBounds m b := ⟨near, fixed.1.opened, fixed.1.contains, upper, pos⟩
  have source (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) (low : ∀ j, cap j ≤ upper j) :
      ∃ ctx : PacketData (Y e).core,
        ctx.carrier = (frame.chart V).carrier ∧ ctx.coherenceOrder = order ∧ DatumReceipts ctx ∧
        RetainedContinuation ctx V.mark ∧ ctx.uniform_forward_anchors.rateConstant = 2 ∧
        ScheduledPlanClasses ctx ∧ (∃ U : RoomComplexPathSupply (Y e).core ctx,
          MarkedSamples V.mark U.rooms U.evaluations U.ready ∧ ScheduledHalfInputs U) ∧
        ∀ area ⊆ near, S.SourcesAt shape e (inside e) ctx area cap positive := by
    let P := D.cappedMember shape e within cap positive
    obtain ⟨B⟩ := programs cap positive low
    obtain ⟨advance, move, U, marked, half⟩ := inputs P B (coherent _)
    let ctx := B.datum advance move order (coherent _)
    refine ⟨ctx, rfl, rfl, B.receipts advance move order (coherent _) ⟨U⟩,
      B.retained advance move order (coherent _) marked, rfl, B.classes advance move order (coherent _),
      ⟨U, marked, half⟩, ?_⟩
    intro area sub a _ Q
    have same : SameFrame (Y e).core (Y e).core := ⟨rfl, rfl, rfl, rfl⟩
    exact Q.hasSource_of_recording (B := P) (x := a) same rfl rfl le_rfl subset_rfl
      ⟨⟨le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl⟩, subset_rfl, le_rfl,
        fun _ _ => le_rfl, rfl⟩ (B.records advance sub a)
  have every : S.LocalSources shape e (inside e) := by
    refine ⟨bounds, fun cap positive low => ?_⟩
    obtain ⟨ctx, carrier, _, receipts, retained, rate, _, _, register⟩ := source cap positive low
    exact ⟨ctx, carrier, rate, retained.histories, receipts.2.2.1, register⟩
  obtain ⟨ctx, carrier, level, receipts, retained, rate, classes, ready, register⟩ :=
    source upper pos (fun _ => le_rfl)
  obtain ⟨H, eq⟩ := nativeHead_from_first inside carrier receipts retained rate classes ready every bounds register
  exact ⟨H, eq ▸ level⟩

#print axioms nativeHead_from_direct

end Route
end Hilbert16.CleanRoom
