import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledCappedContext
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionData
import Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledSourceExtension
import Hilbert16.CleanRoom.Calculus.ScheduledWordSources
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
/-! # Local native sources of the finite demands

An earlier ordinary neighbourhood and an angular ceiling are fixed
before the selected finite calculation. Its smaller cap determines
a single earlier datum for all the answers and active paths used
on that calculation.
Source: `03-separation.tex:91–112,142–147,191–205,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,291–313,356–402,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open ReserveDraft

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}

def ReserveDraft.PreparedListAnswerData.LocalSources (S : PreparedListAnswerData V Y G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (inside : (Y e).core.realDomain ⊆ C.realDomain) : Prop :=
  ∃ source : ScheduledSourceBounds m b,
    ∀ cap positive, (∀ j, cap j ≤ source.ceiling j) →
    ∃ ctx : PacketData C, ctx.carrier = V.carrier ∧ ctx.uniform_forward_anchors.rateConstant = 2 ∧
      CarriedHistories ctx ctx.availability ∧ CertifiedFamilyRebaseDomains ctx.uniform_forward_anchors ∧
      ∀ area ⊆ source.area, S.SourcesAt shape e inside ctx area cap positive

theorem ReserveDraft.PreparedListAnswers.localSources
    {g₀ : Fin 1 → PacketRequest m n k b → ℝ}
    (S : PreparedListAnswers V (fun _ : Fin 1 => FrameAtom.context C) g₀)
    (shape : ∀ e R Q, R.SameGrowthShape Q → g₀ e R = g₀ e Q)
    (regime : PacketRegimeWitness C)
    (order : ℕ) (coherent : ∀ plan : ∀ R, PlannedPacketRequest C R, PacketCoherence C order plan)
    (service : RoomService V near)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ),
        WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    S.answerData.LocalSources shape 0 subset_rfl := by
  refine ⟨⟨near, service.neighbourhood.opened, service.neighbourhood.contains, service.ceiling 0,
    service.ceiling_positive 0⟩, fun cap pos low => ?_⟩
  obtain ⟨ctx, frame, _, rate, carried, domains, sources⟩ :=
    S.exists_cappedContext shape regime order coherent service window backgrounds cap pos low
  exact ⟨ctx, frame, rate, carried, domains, sources⟩

theorem ListRule.extendedLocalSources (rule : ListRule V Y G Z g) (S : PreparedListAnswerData V Y G)
    (place : Fin w → Option (Fin v)) (e : Fin w) (x : Fin v)
    (used : x ∈ rule.reads place {e}) (old : (Y x).core.realDomain ⊆ C.realDomain)
    (inside : (extendedList Y Z (place e)).core.realDomain ⊆ C.realDomain)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q)
    (shapes : ∀ e R Q, R.SameGrowthShape Q → extendedGrowth G g (place e) R = extendedGrowth G g (place e) Q)
    (sources : S.LocalSources shape x old) :
    (rule.extendScheduledData S place).LocalSources shapes e inside := by
  obtain ⟨source, make⟩ := sources
  refine ⟨source, fun cap positive low => ?_⟩
  obtain ⟨ctx, frame, rate, carried, domains, records⟩ := make cap positive low
  exact ⟨ctx, frame, rate, carried, domains, fun area sub =>
    rule.extendedSourcesAt S place e x used old inside shape shapes (records area sub)⟩

#print axioms ReserveDraft.PreparedListAnswers.localSources
#print axioms ListRule.extendedLocalSources

end Hilbert16.CleanRoom.JointGrowth
