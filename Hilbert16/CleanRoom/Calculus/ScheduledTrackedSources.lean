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
import Hilbert16.CleanRoom.Calculus.ScheduledJoinlessSelection
import Hilbert16.CleanRoom.Calculus.ScheduledJointNative
import Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSources
import Hilbert16.CleanRoom.Calculus.ScheduledNativeRegistration
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSolvedInduction
import Hilbert16.CleanRoom.Calculus.ScheduledSourceExtension
import Hilbert16.CleanRoom.Calculus.ScheduledSourceLayer
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedData
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
/-! # The recorded answers retain their original sources

Project the active occurrence with its unchanged controls, admission
reserve and ordinary tests back to the original source.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:34–77,223–241,494–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint JointGrowth JointGrowth.ReserveDraft Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {S : PreparedListAnswerData V L G}
  {shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q}
  {inside : ∀ e, (L e).core.realDomain ⊆ C.realDomain}
  (condition : Fin v → PacketRequest m n k b → Prop)

namespace JointGrowth.ReserveDraft.PreparedListAnswerData

theorem LocalSources.tracked (i : Fin v) (sources : S.LocalSources shape i (inside i)) :
    (S.tracked condition).LocalSources shape i (inside i) := by
  obtain ⟨bounds, make⟩ := sources
  refine ⟨bounds, fun cap pos low => ?_⟩
  obtain ⟨ctx, frame, rate, carried, domains, register⟩ := make cap pos low
  refine ⟨ctx, frame, rate, carried, domains, fun area sub => ?_⟩
  let P := (S.tracked condition).cappedMember shape i (inside i) cap pos
  let B := S.cappedMember shape i (inside i) cap pos
  intro a within Q
  let x : B.Answer := ⟨a.val, a.property.1.1, a.property.2⟩
  have same : SameFrame (L i).core (L i).core := ⟨rfl, rfl, rfl, rfl⟩
  have paid : ScheduledWindowCohort.FitsSource P a B x :=
    ⟨⟨le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl⟩, subset_rfl, le_rfl, fun _ _ => le_rfl, rfl⟩
  exact Q.hasSource_of_earlier same rfl rfl le_rfl subset_rfl paid (register area sub x within)

theorem tracked_joinless {ctx : PacketData C} (i : Fin v)
    (sources : (S.memberScalar shape inside i).JoinlessSources ctx) :
    ((S.tracked condition).memberScalar shape inside i).JoinlessSources ctx := by
  let P := (S.tracked condition).memberScalar shape inside i
  let B := S.memberScalar shape inside i
  intro bound
  obtain ⟨source, read⟩ := sources bound
  refine ⟨source, ?_⟩
  intro area sub a joins within jet taylor angles Q
  let x : B.Answer := (⟨a.1.val, a.1.property.1.1, a.1.property.2⟩, a.2)
  have same : SameFrame (L i).core (L i).core := ⟨rfl, rfl, rfl, rfl⟩
  have paid : ScheduledWindowCohort.FitsSource P a B x :=
    ⟨⟨le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl⟩, subset_rfl, le_rfl, fun _ _ => le_rfl, rfl⟩
  exact Q.hasSource_of_earlier same rfl rfl le_rfl subset_rfl paid
    (read area sub x joins within jet taylor angles)

#print axioms LocalSources.tracked
#print axioms tracked_joinless

end JointGrowth.ReserveDraft.PreparedListAnswerData

def Route.NativeHead.tracked (h : Route.NativeHead S shape inside) :
    Route.NativeHead (S.tracked condition) shape inside :=
  ⟨h.context, h.frame, h.receipts, h.retained, h.rate, h.classes, h.inputs,
    fun i => PreparedListAnswerData.LocalSources.tracked (inside := inside) condition i (h.sources i),
    fun i => PreparedListAnswerData.tracked_joinless condition i (h.joinless i)⟩

#print axioms Route.NativeHead.tracked

end Hilbert16.CleanRoom
