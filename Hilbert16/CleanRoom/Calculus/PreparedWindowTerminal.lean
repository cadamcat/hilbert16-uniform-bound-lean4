import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.PreparedBoundedPointLift
import Hilbert16.CleanRoom.Calculus.PreparedWindowSuccessorClass
import Hilbert16.CleanRoom.Calculus.PreparedWindowAdmission
/-! # Exact bounded admissions for the terminal chain

The compact ordinary strip of the selected point family fits the same
intermediate room on each later tail. The terminal advance is fixed
before that family and is measured from its physical working cut.
Source: `03-separation.tex:91–112,142–172,1211–1299,1335–1392`;
`04-calculus.tex:46–77,223–241,695–817`.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.FramePolynomial
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "H" => (P.windowTrackedHistories service regime within)

/-- The selected window replies supply the numerical preparation of the
terminal chain in one ordinary room. -/
def windowTerminalSuccessors (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (O : OrdinaryRoom n b) (localFit : O.larger ⊆ near)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    PreparedTerminalSuccessors ((H).datum regime later targets probes order coherence) where
  Answer := P.answers.Answer
  request := P.answers.working
  admits := fun _ T => T.Exact ∧ WindowTrackedFamily V O.larger growth T.family T.evaluation
  certified := fun a _ h => ⟨a, rfl, h.2.mono localFit⟩
  exact := fun _ _ h => h.1
  growth := by
    intro a S h L refines
    refine ⟨h.2.labels L refines, fun q => ?_⟩
    obtain ⟨B, state⟩ := h.1 q
    let D := (H).datum regime later targets probes order coherence
    change PacketLabelGrowth (D.pathSupply.state (S.history q)).family
      (D.pathSupply.state (S.history q)).evaluation L (growth L)
    rw [state]
    exact framePolyLabelGrowth_reindex _ _ _ _ _ (h.2.labels L refines)
  tail a T h N := ⟨T.reindexCofinal_exact _ (tendsto_add_atTop_nat N) h.1, h.2.reindex _⟩
  nextBeyond := by
    intro a R' lead later hroom fit
    have fits : OrdinaryRoomFits C ((P.answers.working a).withRoom R'.ordinary) R' := by rwa [hroom]
    obtain ⟨a', shift, shift0, pastLead, refines, extension, fitted, joins, collar, serves⟩ :=
      exists_window_successor_class_beyond (within := within) a R' later fits O lead window backgrounds
    have fitted' : OrdinaryRoomFits C (P.answers.working a) (P.answers.working a') := by rwa [hroom] at fitted
    refine ⟨a', shift, shift0, pastLead, refines, extension, fitted', joins, collar, ?_⟩
    rintro cap cap0 old ⟨_, held⟩ clock
    obtain ⟨strip, box, tracked⟩ := held.trackedWindow
    have wide : WindowTrackedPath V near old.family strip box :=
      ⟨{ tracked.toWindowTrackedPathRays with inside := tracked.inside.trans localFit }, tracked.explicit⟩
    obtain ⟨power, low, high, powers⟩ := held.power
    have range i sign j z (here : z ∈ ((old.family.test i).geometry.room sign j).domain) :
        (old.family.test i).ordinary.value z ∈ R'.ordinary.larger := by
      rw [hroom]
      refine ((old.family.test i).full_ordinary_range sign j z here ?_).2
      rw [← (old.family.test i).geometry_backstep, ← (old.family.test i).geometry.common_start sign j]
      exact here.1.le
    obtain ⟨N, next, exact, floor, succ, expr, listed, phase, _, replies, clock', nextStrip, nextHeld, _, angles, caps,
      rooms, rates⟩ := serves cap cap0 old strip box wide tracked.inside (held.mono localFit) clock range power low high
        (fun i => (powers i).ge)
    have localNext : WindowTrackedFamily V O.larger growth next.family next.evaluation :=
      ⟨⟨_, box, nextStrip.whole, nextStrip.references, tracked.compact, tracked.inside, nextStrip.range,
        nextStrip.ordinary, nextStrip.started, nextStrip.slow⟩, nextStrip.explicit, nextHeld.angular, nextHeld.taylor,
        nextHeld.lifts, nextHeld.power, nextHeld.labels⟩
    exact ⟨N, next, ⟨exact, localNext⟩, exact, floor, succ, expr, listed, phase, replies, rates, clock', angles, caps, rooms⟩

set_option maxHeartbeats 4500000 in
/-- A native bounded point lift on the fixed working answer admits the
finite terminal preparations. Normalizing the threshold keeps its
working cuts, paths and evaluation marks. -/
theorem preparedBoundedPointLift_of_windowLift (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (O : OrdinaryRoom n b) (localFit : O.larger ⊆ near)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) (a : P.answers.Answer)
    (lift : WindowTrackedLiftThrough P O.larger a) :
    PreparedBoundedPointLift (P.windowTerminalSuccessors (within := within) later targets probes order coherence O localFit window backgrounds)
      a V.mark := by
  obtain ⟨jets, side, θ, Dfix, θ0, serves⟩ := lift
  refine ⟨jets, side, Dfix, θ, θ0, fun W jet taylor minSide eps boxes ι A marks controls held carried seed => ?_⟩
  obtain ⟨K, G, points⟩ := serves W jet taylor minSide eps boxes ι A marks controls held carried seed
  refine ⟨K, G, fun Lc sign j i z room heights below distance far => ?_⟩
  obtain ⟨ψ, B, E, _, uniform, strict, tracked, forward, _, anchors, rate, bounds, strip, _, past, reads⟩ :=
    points Lc sign j i z room heights below distance far
  obtain ⟨T, same, exact, _, localStrip, clock, mark⟩ :=
    exists_windowHistoryOnRates (within := within) a tracked localFit forward uniform anchors rate
  have tests (q : ℕ) : T.family.test q = B.test q := congrArg (fun A => A.test q) same
  refine ⟨ψ, T, strict, ⟨exact, localStrip⟩, clock, ?_, ?_, fun q => ?_, fun q => ?_⟩
  · rwa [same]
  · rw [same]
    exact ⟨fun e he => bounds.1 (rateGapThreshold_shape B he).2, bounds.2⟩
  · rw [tests q]
    exact past q
  · obtain ⟨atInput, atMark, rest⟩ := reads q
    refine ⟨?_, (mark q).trans atMark, ?_⟩
    · rwa [tests q]
    · rwa [tests q]

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
