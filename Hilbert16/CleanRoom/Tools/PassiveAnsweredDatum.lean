import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.LegacyFamilyAdmission
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RetestHistories
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.Tools.JointLawAnsweredContinuation
import Hilbert16.CleanRoom.Tools.JointLawAnsweredDatum
import Hilbert16.CleanRoom.Tools.JointLawAnsweredDatumLaw
import Hilbert16.CleanRoom.Tools.JointLawAnsweredHistories
import Hilbert16.CleanRoom.Tools.JointLawAnsweredRebase
import Hilbert16.CleanRoom.Tools.JointLawAnsweredStates
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RequestRooms.AngularRooms
/-! # Identity transitions on a datum built from answers

An identity valid for every evaluation at an answered request holds at the
datum's selected histories and planned replies. The histories store their
answer, and the planned replies use an answer in a smaller ordinary room.
Source: `04-calculus.tex:46–77,1109–1113,1133–1136`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.Refinement

variable {Tag : Type} {m₀ m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : ScalarAnswers Ctx.carrier Out growth}

/-- The idle bands of every answered evaluation are idle on the selected
histories and the planned replies of the resulting datum. -/
theorem AnsweredSetup.retestSelection (S : AnsweredSetup Ctx P) (node : Fin m₀ ↪o Fin m)
    (unused : ∀ a : P.Answer, ∀ {T : PacketTest F n b (P.working a)}
      (E : PacketEvaluation Out T), Unused node E)
    (regime B : PacketRegimeWitness Out) (prepare : S.PreparedRebases)
    (order : ℕ) (coherence : PacketCoherence Out order S.plan) :
    RetestSelection node B (S.datum regime prepare order coherence) := by
  let D := S.datum regime prepare order coherence
  refine ⟨RetestAnchorFamily.ofRegime D B, ?_, ?_⟩
  · intro h _
    change AnsweredHistory Ctx.availability P at h
    exact unused h.answer (h.state.evaluation ())
  · intro R ι A covers rooms seed i
    obtain ⟨O, small, large, working⟩ := S.plan_working R
    obtain ⟨a, exactRoom⟩ := S.rooms (S.first R) O small large
    have read : ∀ {T : PacketTest F n b (S.plan R).working}
        (E : PacketEvaluation Out T), Unused node E := by
      rw [working.trans exactRoom.symm]
      exact @unused a
    exact read ((D.planned_response R ι A covers rooms seed).evaluation i)

variable {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

set_option maxHeartbeats 800000 in
/-- If all evaluations at one member's answered requests preserve its idle
bands, the member has a datum with matched rooms on its given real regime. -/
theorem ListAnswers.matchedRooms_of_unused (S : ListAnswers V L G) (frame : FrameDatum V Ctx)
    (admissions : Ctx.WorkingAdmissions)
    (shapes : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (B : PacketRegimeWitness (L e).core) (node : Fin m₀ ↪o Fin m)
    (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l))
    (marks : TerminalMarksFree (L e).core.toPacketAtlas)
    (atMarks : ReadsAtMarks V.carrier V.mark (L e).core)
    (coherent : ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (L e).core R,
      PacketCoherence (L e).core Ctx.coherenceOrder plan)
    (unused : ∀ (a : S.Answer) (_ : S.On a {e}) (O : OrdinaryRoom n b),
      O.larger ⊆ (S.working a).controls.ordinary.larger →
      ∀ {T : PacketTest F n b (((S.working a).member e).withRoom O)}
        (E : PacketEvaluation (L e).core T), Unused node E) :
    MatchedRooms node B := by
  obtain ⟨carrier, receipts, retained, _⟩ := frame
  choose a W on same paid joins fits using S.initial_overPlan Ctx
  obtain ⟨U, atFirst⟩ := S.setup_exists shapes carrier retained.histories a W on same paid joins e
  have prepare := U.preparedRebases receipts.2.2.1
  have coherence := coherent U.plan
  have frames (i : Fin m) : TerminalMarksFree ((L e).core.backgroundAtlas i) := by
    rw [(L e).backgroundAtlas_frame]
    exact backgrounds i
  have reads (R : PacketRequest m n k b) : ∃ q, PaysFiniteRequest R q ∧ q.retainedJoins = R.retainedJoins ∧
      (Ctx.plan q).working.Refines ((U.plan R).working.withItems (Ctx.plan q).working) := by
    refine ⟨R, ⟨PacketRequest.refines_refl R, fun _ h => h, le_rfl, le_rfl⟩, rfl, (fits R).trans (withItems_mono ?_ _)⟩
    rw [← atFirst R]
    exact (planOnNativeAnchorRoom_controls (U.answerPlan R) Ctx).1
  have paths := U.complexPaths B prepare rfl coherence retained receipts.2.2.2.2 admissions reads
    (carrier ▸ atMarks) marks frames
  refine ⟨U.datum B prepare _ coherence, U.receipts B prepare _ coherence paths, ?_⟩
  refine U.retestSelection node ?_ B B prepare _ coherence
  intro answer T E
  exact unused answer.1.1 answer.2.1 answer.1.2 answer.2.2.2 E

#print axioms AnsweredSetup.retestSelection
#print axioms ListAnswers.matchedRooms_of_unused

end Hilbert16.CleanRoom.JointGrowth
