import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.ReservedWindowPhasePlan
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
/-! # The fitted native plans of one prepared list selection -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Ctx : PacketData C}

variable (S : PreparedListAnswers V L G)
  (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (carrier : Ctx.carrier = V.carrier)
  (carried : CarriedHistories Ctx Ctx.availability)

/-- The selected common answer pays the planned controls at the ordinary
service room and includes the phase word. Source:
`03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77,223–241`. -/
theorem exists_commonPreparedAnswer_inPhaseRoom {near : Set (ComplexSpace n)}
    (service : RoomService V near) (R : PacketRequest m n k b) :
    ∃ a : CommonPreparedAnswer S R,
      (Ctx.plan R).working.Refines (a.working.withItems (Ctx.plan R).working) ∧
      [] ∈ a.working.derivatives ∧ a.working.ordinary.larger ⊆ near ∧
      10 ≤ a.working.taylorOrder ∧ ∀ j, a.working.maximumJoinEpsilon j ≤ service.ceiling 0 j := by
  obtain ⟨a, W, on, common, paid, joins, phase, fit, inside, ten, ceiling⟩ :=
    S.exists_commonAnswer_overPlan_inPhaseRoom Ctx R service
  exact ⟨⟨a, W, on, common, paid, joins⟩, fit, phase, inside, ten, ceiling⟩

/-- The selected working plan supplies its own complex continuation. The
context uses its recorded marked continuation and the selected scalar reads
its reply on the literal family of the earlier reference. -/
theorem preparedMemberDatumPlans_from_selectedNative
    (e₀ : Fin v) (retained : RetainedContinuation Ctx V.mark)
    (forward : FullForwardData Ctx) (rebases : CertifiedFamilyRebaseDomains Ctx.uniform_forward_anchors)
    (atMarks : ∀ e, ReadsAtMarks Ctx.carrier V.mark (L e).core)
    (main : ∀ e, TerminalMarksFree (L e).core.toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((L e).core.backgroundAtlas l))
    (select : ∀ R, CommonPreparedAnswer S R)
    (selectFits : ∀ R, (Ctx.plan R).working.Refines ((select R).working.withItems (Ctx.plan R).working)) :
    let extra := fun R => S.reserve (select R).answer + Ctx.familyReserve R
    let setup := preparedMemberSetupWithReserveFloor S shape carrier carried select extra
    (∀ e, PacketCoherence (L e).core Ctx.coherenceOrder (setup e).plan) →
    ∃ D : ∀ e, PacketData (L e).core,
      (∀ e, (D e).plan = (setup e).plan) ∧ (∀ e, DatumReceipts (D e)) ∧
      (∀ e, (D e).uniform_forward_anchors.growthBound = G e) ∧
      (∀ {Q : PacketRequest m n k b} {ι' : Type} (B : ControlledPacketTests F b Q ι'),
        (D e₀).carrier.Carries B → V.carrier.Carries B) ∧
      ∀ R, Nonempty (PreparedListJointPlan S D R) := by
  classical
  intro extra setup coherence
  let prepare e := (setup e).preparedRebases rebases
  have regimes (e : Fin v) : Nonempty (PacketRegimeWitness (L e).core) :=
    (setup e).same.regime_exists Ctx.regime
  let regime (e : Fin v) := Classical.choice (regimes e)
  let D (e : Fin v) := (setup e).datum (regime e) (prepare e) Ctx.coherenceOrder (coherence e)
  have fits (e : Fin v) (Q : PacketRequest m n k b) :
      (Ctx.plan Q).working.Refines (((setup e).plan Q).working.withItems (Ctx.plan Q).working) :=
    preparedMemberSetupWithReserveFloor_contextFits S shape carrier carried select
      selectFits extra e Q
  obtain ⟨nativeSupply, marked⟩ := retained.continued
  have paths (e : Fin v) : Nonempty (RoomComplexPathSupply (L e).core (D e)) := by
    have reserveCovered (Q : PacketRequest m n k b) : Ctx.familyReserve Q ≤ (setup e).reserve Q := by
      have equal := preparedMemberSetupWithReserveFloor_covers S shape carrier carried select Ctx.familyReserve
        Ctx.familyReserve_nonnegative e Q
      change (setup e).reserve Q = S.reserve (select Q).answer + Ctx.familyReserve Q at equal
      rw [equal]
      linarith [S.reserve_nonnegative (select Q).answer]
    have responses := (setup e).reservedControlledReplies_of_context (regime e) (prepare e) (coherence e)
      (V := nativeSupply) forward (fits e) reserveCovered
    exact ⟨(setup e).complexPathsOfReservedControlledReplies (regime e) (prepare e) (coherence e)
      nativeSupply rfl marked (atMarks e) retained.angular (main e) (backgrounds e) responses⟩
  refine ⟨D, fun _ => rfl, fun e => (setup e).receipts (regime e) (prepare e) Ctx.coherenceOrder (coherence e) (paths e),
    fun _ => rfl, ?_, ?_⟩
  · intro Q ι B held
    exact carrier ▸ (setup e₀).chart_projects held
  · intro R
    let chosen := select R
    let reserve := max (S.reserve chosen.answer) (extra R)
    let nonnegative : 0 ≤ reserve := (S.reserve_nonnegative chosen.answer).trans (le_max_left _ _)
    let native := nativeAnchorDemand (replyReferenceRequest chosen.working reserve nonnegative)
    let room := (Ctx.plan native).working.ordinary
    have fitsRoom : chosen.working.Refines (Ctx.plan native).working :=
      ((refines_replyReference chosen.working nonnegative).trans (nativeAnchorDemand_refines _)).trans (Ctx.plan native).refines
    exact ⟨⟨chosen.answer, chosen.working, room, chosen.on, chosen.common,
      fitsRoom.2.2.2.2.2.2.2.2.2.2.2.1, fitsRoom.2.2.2.2.2.2.2.2.2.2.2.2.1, chosen.paid,
      fun e => preparedMemberSetupWithReserveFloor_working S shape carrier carried select extra e R⟩⟩

#print axioms exists_commonPreparedAnswer_inPhaseRoom
#print axioms preparedMemberDatumPlans_from_selectedNative

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
