import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedWordCoherence
import Hilbert16.CleanRoom.Calculus.RetainedWordFrame
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorAvailability
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorProduction
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledLabelSeed
import Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSources
import Hilbert16.CleanRoom.Calculus.ScheduledMarkedNativeHistories
import Hilbert16.CleanRoom.Calculus.ScheduledMemberPlan
import Hilbert16.CleanRoom.Calculus.ScheduledNativeRegistration
import Hilbert16.CleanRoom.Calculus.ScheduledNegativeLabelValues
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledScalarLater
import Hilbert16.CleanRoom.Calculus.ScheduledSourceExtension
import Hilbert16.CleanRoom.Calculus.ScheduledWordData
import Hilbert16.CleanRoom.Calculus.ScheduledWordInitial
import Hilbert16.CleanRoom.Calculus.ScheduledWordSources
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # The finite native calculation inside the earlier chart

Before selecting the contours, intersect the finite calculation's
ordinary neighbourhood and angular bound with those of the source.
The resulting cap determines one recording datum for all the answers
of the calculation, with the original occurrence and its derivative
words represented on that same frame.
Source: `03-separation.tex:91–112,142–147,191–205,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,356–432,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Cleanup
open Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K} {D : PacketData C}

/-- At its selected cap each derivative's bounded states can be
advanced and the certified family rebased. -/
def WordContinuations (M : ScheduledWordData V C) (inside : C.realDomain ⊆ K.realDomain)
    (D : PacketData C) (hm : 0 < m) : Prop :=
  ∀ (w : List (ComplexDerivativeSlot (n + k))) (near : Set (ComplexSpace n))
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j),
    RealNeighbourhood V.chart near → WindowBackgroundsIn V.chart near V.order →
    let word := scheduledWordData hm D M w
    let smaller := (retainedWordRestriction hm C D w).real_subset.trans inside
    let P := word.answers.cappedMember word.shapes word.selected (word.core.symm ▸ smaller) cap positive
    ∀ ctx : PacketData K, ctx.carrier = V.carrier →
      CertifiedFamilyRebaseDomains ctx.uniform_forward_anchors →
      ∀ B : ScheduledNativePlan ctx P near, ∃ step : ScheduledNativeState.Continues ctx P, B.Rebases step

set_option maxHeartbeats 6500000 in
theorem ScheduledMarkedNativeHistories.of_localSources (hm : 0 < m)
    (M : ScheduledWordData V C) (selected : M.Selected) (inside : C.realDomain ⊆ K.realDomain)
    (side : D.carrier.sidePower ≤ V.power) (service : ChartWindowService V)
    (order : ℕ) (coherent : ∀ plan : ∀ R, PlannedPacketRequest C R, PacketCoherence C order plan)
    (sources : M.answers.LocalSources M.shapes M.selected (M.core.symm ▸ inside))
    (evolves : WordContinuations M inside D hm) :
    ScheduledMarkedNativeHistories V D hm := by
  obtain ⟨source, make⟩ := sources
  obtain ⟨backgrounds, depth, ceilings, positive, rooms⟩ := service
  have windows : ∀ bound : ℕ, ∃ (U : Set (ComplexSpace n)) (ceiling : Fin m → ℝ) (jets : ℕ),
      RealNeighbourhood V.chart U ∧ (∀ j, 0 < ceiling j) ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ ceiling j) →
        WindowServesRoomsWith V.chart V.mark V.order V.power U depth jets Q := by
    intro bound
    obtain ⟨U, jets, real, serve⟩ := rooms bound
    exact ⟨U, ceilings bound, jets, real, positive bound, serve V.power V.room le_rfl⟩
  refine ⟨side, M, inside, selected, ?_⟩
  intro w sign p nonterminal α word chart reachable negative
  have choices : (word.answers.scheduledScalar word.shapes word.selected).GuardedLater ∨ word.answers.InitialWithNames := by
    cases w with
    | nil =>
      left
      obtain ⟨S, same, _⟩ := selected
      change (M.answers.scheduledScalar M.shapes M.selected).GuardedLater
      rw [← same]
      exact S.scalarLater M.shapes M.selected
    | cons slot w => exact Or.inr (M.initial_word_withNames selected D hm slot w)
  have initial := M.initial_word selected D hm w
  obtain ⟨ν, neg, prefixEq, earlier, area, O, jets, cap, pos, seed, schedule, sub, low, real, within,
    bounds, joins, ten, serves⟩ :=
    word.answers.exists_fittedNegativeLabelSchedule initial word.shapes word.selected source choices chart rfl rfl rfl
      sign p nonterminal α reachable negative (backgrounds V.order) windows
  obtain ⟨ctx, frame, rate, carried, domains, records⟩ := make cap pos low
  obtain ⟨B, _⟩ := word.answers.nativePlan initial word.shapes word.selected chart rfl rfl rfl
    frame carried real cap pos
  obtain ⟨step, prepare⟩ := evolves w area cap pos real bounds ctx frame domains B
  have registered := M.sources_word D hm inside (ctx := ctx) (near := area) (cap := cap) (positive := pos)
    (records area sub) w
  have regime : PacketRegimeWitness (word.atoms word.selected).core :=
    word.core.symm ▸ (retainedWordPacket hm C D w).2.regime
  have restricted : (word.atoms word.selected).core.realDomain ⊆ K.realDomain :=
    word.core.symm ▸ (retainedWordRestriction hm C D w).real_subset.trans inside
  have wordOrder : ∀ plan : ∀ R, PlannedPacketRequest (word.atoms word.selected).core R,
      PacketCoherence (word.atoms word.selected).core order plan := by
    rw [word.core]
    exact retainedWordPacket_coherence hm D coherent w
  let P := word.answers.cappedMember word.shapes word.selected restricted cap pos
  have paid (h : P.Answer) (present : h ∈ schedule.answers) : (P.working h).ordinary.larger ⊆ area := by
    exact (congrArg (fun room : OrdinaryRoom n b => room.larger ⊆ area) (serves h present).1).mpr within
  have room : (P.admission seed).ordinary.larger ⊆ area := paid seed schedule.seed_mem
  refine ⟨ν, neg, prefixEq, earlier, area, cap, pos, seed, schedule, depth, jets, real, room, bounds, joins, ?_⟩
  exact B.historyStore step regime prepare order (wordOrder _) rate seed schedule real bounds room ten
    (fun h present => (serves h present).2) (ordinaryDomain_of_realRestriction regime restricted)
    (fun h present => registered h (paid h present))

#print axioms ScheduledMarkedNativeHistories.of_localSources

end Hilbert16.CleanRoom.Route
