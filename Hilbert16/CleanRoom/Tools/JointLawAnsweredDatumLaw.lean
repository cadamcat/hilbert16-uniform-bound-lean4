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
import Hilbert16.CleanRoom.Tools.JointLawAnsweredContinuation
import Hilbert16.CleanRoom.Tools.JointLawAnsweredDatum
import Hilbert16.CleanRoom.Tools.JointLawAnsweredRebase
import Hilbert16.CleanRoom.Tools.JointLawAnsweredStates
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.CleanRoom.Tools.JointLawTerminalMarks
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RequestRooms.AngularRooms
/-! # The packet data of the members of a list

A member of a list with answered requests is a scalar over the packet data of the frame. Its packet data have the
histories, anchors, families, later families and complex lifts of the frame, and the estimates of its answers. The lifts
are evaluated at the marks of the free paths, where the member has the same germs as at the given marks.
Source: `03-separation.tex:78–112,1131–1166,1211–1299,1335–1392`; `04-calculus.tex:34–77,90–158,223–241,695–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates Set

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

theorem withItems_mono {W U : PacketRequest m n k b} (h : W.Refines U) (S : PacketRequest m n k b) :
    (W.withItems S).Refines (U.withItems S) := by
  obtain ⟨_, joins, _, _, side, epsilon, _, _, jet, taylor, backstep, small, large, _⟩ := h
  exact ⟨Subset.rfl, joins, Subset.rfl, fun _ h => h, side, epsilon, fun _ h => h, Subset.rfl, jet, taylor, backstep, small,
    large, fun _ h => h⟩

variable {context : PacketData C} {V : ServedChart C} {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

/-- Every finite request is paid by a common answer which contains the controls of the plan of the packet data. The
plan is prepared first, and the list answers its controls at the demands of the caller.
Source: `03-separation.tex:91–112,132–172`; `04-calculus.tex:46–77,223–241,695–713`. -/
theorem ListAnswers.initial_overPlan (S : ListAnswers V L G) (context : PacketData C) (R : PacketRequest m n k b) :
    ∃ (a : S.Answer) (W : PacketRequest m n k b), S.On a univ ∧ (∀ e, (S.working a).member e = W) ∧
      PaysFiniteRequest R W ∧ W.retainedJoins = R.retainedJoins ∧
      (context.plan R).working.Refines (W.withItems (context.plan R).working) := by
  obtain ⟨a, W, on, same, paid, joins⟩ := S.exists_answer ((context.plan R).working.withItems R)
  have fit : R.Refines ((context.plan R).working.withItems R) := refines_withItems_self (S := (context.plan R).working)
    (context.plan R).refines
  have pays : PaysFiniteRequest R ((context.plan R).working.withItems R) :=
    ⟨fit, (context.plan R).buffer_requests, (context.plan R).safe_interval, (context.plan R).collar_window⟩
  refine ⟨a, W, on, same, pays.trans paid, joins.trans (context.availability.initial_joins R), ?_⟩
  obtain ⟨_, joined, _, _, side, epsilon, _, _, jet, taylor, backstep, small, large, _⟩ := paid.refines
  exact ⟨Subset.rfl, joined, Subset.rfl, fun _ h => h, side, epsilon, fun _ h => h, Subset.rfl, jet, taylor, backstep, small,
    large, fun _ h => h⟩

/-- One member of a list with answered requests, over the packet data of the frame, with a given common answer of
every finite request. Source: `03-separation.tex:91–112,132–172,187–205,1211–1254`; `04-calculus.tex:34–77,95–134,223–241`. -/
theorem ListAnswers.setup_exists (S : ListAnswers V L G) (shapes : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
    (carrier : context.carrier = V.carrier)
    (carried : CarriedHistories context context.availability) (a : PacketRequest m n k b → S.Answer)
    (W : PacketRequest m n k b → PacketRequest m n k b) (on : ∀ R, S.On (a R) univ)
    (same : ∀ R e, (S.working (a R)).member e = W R) (paid : ∀ R, PaysFiniteRequest R (W R))
    (joins : ∀ R, (W R).retainedJoins = R.retainedJoins) (e : Fin v) :
    ∃ U : AnsweredSetup context (S.scalar shapes carrier e), ∀ R, (S.scalar shapes carrier e).working (U.first R) = W R := by
  let first (R : PacketRequest m n k b) : (S.scalar shapes carrier e).Answer :=
    ⟨(a R, (S.working (a R)).controls.ordinary), S.on_subset _ _ _ (subset_univ _) (on R), Subset.rfl, Subset.rfl⟩
  have working (R : PacketRequest m n k b) : (S.scalar shapes carrier e).working (first R) = W R := same R e
  exact ⟨{
    same := sameFrame_of_atom (L e)
    carried := carried
    shape := shapes e
    rooms := fun p O small large => ⟨⟨(p.1.1, O), p.2.1, small.trans p.2.2.1, large.trans p.2.2.2⟩, rfl⟩
    first := first
    paid := fun R => working R ▸ paid R
    joins := fun R => (congrArg PacketRequest.retainedJoins (working R)).trans (joins R) }, working⟩

/-- The packet data of the members of a list with answered requests. At a finite request all members have one common
working request: the common request of an answer for the whole list, in the ordinary room of the plan of the frame for
its anchors. Their families are those which the chart of the frame carries in the angular rooms.
Source: `03-separation.tex:78–112,132–172,1131–1166,1211–1299,1335–1392`;
`04-calculus.tex:34–77,90–158,223–241,695–817`. -/
theorem ListAnswers.datums_exist (S : ListAnswers V L G) (datum : FrameDatum V context)
    (admissions : context.WorkingAdmissions)
    (shapes : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
    (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l))
    (marks : ∀ e, TerminalMarksFree (L e).core.toPacketAtlas)
    (atMarks : ∀ e, ReadsAtMarks V.carrier V.mark (L e).core)
    (coherent : ∀ e, ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (L e).core R,
      PacketCoherence (L e).core context.coherenceOrder plan) :
    ∃ D : ∀ e, PacketData (L e).core, (∀ e, DatumReceipts (D e)) ∧
      (∀ e, (D e).uniform_forward_anchors.growthBound = G e) ∧
      (∀ e R ι A, (D e).familyRooms R ι A → A.InAngularRooms ∧ V.carrier.Carries A) ∧
      ∀ R, ∃ (a : S.Answer) (W : PacketRequest m n k b) (O : OrdinaryRoom n b), S.On a univ ∧
        (∀ e, (S.working a).member e = W) ∧ O.smaller ⊆ W.ordinary.smaller ∧ O.larger ⊆ W.ordinary.larger ∧
        PaysFiniteRequest R W ∧ W.retainedJoins = R.retainedJoins ∧ ∀ e, ((D e).plan R).working = W.withRoom O := by
  obtain ⟨carrier, receipts, retained⟩ := datum
  choose a W on same paid joins fits using S.initial_overPlan context
  have member (e : Fin v) : ∃ out : PacketData (L e).core, DatumReceipts out ∧
      out.uniform_forward_anchors.growthBound = G e ∧
      (∀ R ι A, out.familyRooms R ι A → A.InAngularRooms ∧ V.carrier.Carries A) ∧
      ∀ R, (out.plan R).working = (W R).withRoom (context.plan (nativeAnchorDemand (W R))).working.ordinary := by
    obtain ⟨U, atFirst⟩ := S.setup_exists shapes carrier retained.histories a W on same paid joins e
    obtain ⟨regime⟩ := U.same.regime_exists context.regime
    have prepare := U.preparedRebases receipts.2.2.1
    have coherence := coherent e U.plan
    have frames (i : Fin m) : TerminalMarksFree ((L e).core.backgroundAtlas i) := by
      rw [(L e).backgroundAtlas_frame]
      exact backgrounds i
    have reads (Q : PacketRequest m n k b) : ∃ q, PaysFiniteRequest Q q ∧ q.retainedJoins = Q.retainedJoins ∧
        (context.plan q).working.Refines ((U.plan Q).working.withItems (context.plan q).working) := by
      refine ⟨Q, ⟨PacketRequest.refines_refl Q, fun _ h => h, le_rfl, le_rfl⟩, rfl, (fits Q).trans (withItems_mono ?_ _)⟩
      rw [← atFirst Q]
      exact (planOnNativeAnchorRoom_controls (U.answerPlan Q) context).1
    have paths := U.complexPaths regime prepare rfl coherence retained
      receipts.2.2.2.2 admissions reads (carrier ▸ atMarks e) (marks e) frames
    refine ⟨U.datum regime prepare _ coherence, U.receipts regime prepare _ coherence paths, rfl,
      fun R ι A rooms => ⟨rooms.1, carrier ▸ (U.chart_carries R A).mp rooms.2⟩, fun R => ?_⟩
    change ((S.scalar shapes carrier e).working (U.first R)).withRoom
      (context.plan (nativeAnchorDemand ((S.scalar shapes carrier e).working (U.first R)))).working.ordinary = _
    rw [atFirst R]
  choose D receipts' growth rooms working using member
  refine ⟨D, receipts', growth, rooms, fun R => ⟨a R, W R, (context.plan (nativeAnchorDemand (W R))).working.ordinary,
    on R, same R, ?_, ?_, paid R, joins R, fun e => working e R⟩⟩
  · exact ((nativeAnchorDemand_refines (W R)).trans (context.plan _).refines).2.2.2.2.2.2.2.2.2.2.2.1
  · exact ((nativeAnchorDemand_refines (W R)).trans (context.plan _).refines).2.2.2.2.2.2.2.2.2.2.2.2.1

#print axioms ListAnswers.initial_overPlan
#print axioms ListAnswers.setup_exists
#print axioms ListAnswers.datums_exist

end Hilbert16.CleanRoom.JointGrowth
