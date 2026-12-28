import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorAvailability
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorProduction
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledGuardedEvolution
import Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSources
import Hilbert16.CleanRoom.Calculus.ScheduledMemberPlan
import Hilbert16.CleanRoom.Calculus.ScheduledNativeRegistration
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledSampleSupply
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledScalarLater
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedMember
import Hilbert16.CleanRoom.Calculus.ScheduledSourceExtension
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.ScheduledWordData
import Hilbert16.CleanRoom.Calculus.ScheduledWordInventory
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAdditionalSampleHistories
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
/-! # The registered strip of a finite word list

A common answer fixes the working request and its reserve for every
word. The member can restrict its ordinary room at that distance.
Once the joint cap and room are known, one datum records all the
strip families used in its terminal calculations.
Source: `03-separation.tex:91–112,142–172,1211–1255,1335–1354`,
`04-calculus.tex:34–77,223–241,356–402,505–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K T : PacketCore Tag F n b} {V : ServedChart K}
  {W : PacketRequest m n k b} {reserve : ℝ} {order : ℕ}

structure ScheduledTerminalMember (V : ServedChart K) (C : PacketCore Tag F n b)
    (W : PacketRequest m n k b) (reserve : ℝ) where
  chart : ServedChart C
  frame : chart.chart = V.chart
  marks : chart.mark = V.mark
  order : chart.order = V.order
  power : chart.power = V.power
  growth : PacketRequest m n k b → ℝ
  shape : ∀ R Q, R.SameGrowthShape Q → growth R = growth Q
  scalar : ScheduledScalarData chart.carrier C growth
  seed : scalar.Answer
  common : scalar.working seed = W
  distance : scalar.reserve seed = reserve
  later : scalar.GuardedLater
  rebox : ∀ h : scalar.Answer, ∀ O : OrdinaryRoom n b, O.smaller ⊆ (scalar.working h).ordinary.smaller →
    O.larger ⊆ (scalar.working h).ordinary.larger → ∃ h',
      scalar.working h' = (scalar.working h).withRoom O ∧ scalar.reserve h' = scalar.reserve h
  source : ScheduledSourceBounds m b
  produce : ∀ cap positive, (∀ j, cap j ≤ source.ceiling j) →
    ∀ area ⊆ source.area, RealNeighbourhood chart.chart area →
    let P := scalar.withAngularCap shape cap positive
    ∃ D : PacketData C, D.carrier = chart.carrier ∧ D.uniform_forward_anchors.rateConstant = 2 ∧
      TrackedCertificatesOnTails chart area D growth ∧
      ∀ a : P.Answer, (P.working a).ordinary.larger ⊆ area →
        ScheduledWindowRecording P area a (D.uniform_forward_anchors.certified (P.working a))

set_option maxHeartbeats 4200000 in
theorem terminalMember_of_occurrence (close : UsesPaidContinuations K)
    (M : ScheduledWordData V C) (valid : M.Sourced) (e : Fin M.size)
    (core : (M.atoms e).core = T) (regime : PacketRegimeWitness T)
    (coherent : ∀ plan : ∀ R, PlannedPacketRequest T R, PacketCoherence T order plan)
    (a : M.answers.Answer) (on : M.answers.On a univ) (common : (M.answers.working a).member e = W) :
    Nonempty (ScheduledTerminalMember V T W (M.answers.reserve a)) := by
  subst T
  obtain ⟨inside, localSource⟩ := valid.2.2 e
  obtain ⟨source, make⟩ := localSource
  obtain ⟨A, same, _⟩ := valid.1
  let S := M.answers
  have initial : ∀ R, Nonempty (ScheduledInitialClass S R) := by
    change A.toPreparedListAnswerData = S at same
    rw [← same]
    exact A.initial
  have serve : S.EntryContinuations := valid.2.1.later
  let U := V.toMember (M.atoms e) inside
  let scalar := (S.scheduledScalar M.shapes e).withCarrier U.carrier rfl rfl rfl
  let seed : scalar.Answer := ⟨(a, (S.working a).controls.ordinary), S.on_subset _ _ _ (subset_univ _) on,
    subset_rfl, subset_rfl⟩
  have later : scalar.ItemContinuation := serve.scalar M.shapes e
  refine ⟨⟨U, rfl, rfl, rfl, rfl, M.growth e, M.shapes e, scalar, seed, common, rfl,
    later.guarded, ?_, source, ?_⟩⟩
  · rintro ⟨⟨x, R⟩, used, small, large⟩ O first second
    exact ⟨⟨⟨x, O⟩, used, first.trans small, second.trans large⟩, rfl, rfl⟩
  intro cap positive low area sub real P
  obtain ⟨ctx, frame, rate, carried, domains, records⟩ := make cap positive low
  obtain ⟨B, _⟩ := S.nativePlan initial M.shapes e U rfl rfl rfl frame carried real cap positive
  obtain ⟨step, prepare, _⟩ := close B (B.paidContinuations
    (later.atCap (M.shapes e) cap positive) domains)
  refine ⟨B.datum step regime prepare order (coherent _), rfl, rate, B.tails step regime prepare order (coherent _),
    fun x within => ?_⟩
  exact B.record step (fun t hz => ordinaryDomain_of_realRestriction regime inside (P.ordinary x t hz))
    (records area sub x within)

#print axioms terminalMember_of_occurrence

end Hilbert16.CleanRoom.Route
