import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.IdentityBoundsTransport
import Hilbert16.Blueprint.Pending.LaterWordJoinRefinesRight
import Hilbert16.Blueprint.Pending.LaterWordJoinSame
import Hilbert16.Blueprint.Pending.OverlayLaterStep
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Pending.PreparationRoomFitComp
import Hilbert16.Blueprint.Pending.PreparationRoomFitIdentity
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.PreparationRooms.Kept
import Hilbert16.PreparationRooms.Pending.Comp
import Hilbert16.PreparationRooms.Pending.Identity
/-! # Forward evaluation on prepared old independent inputs -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- A main demand of a weaker request on a weakened test is one of the original request.
Source: 03-separation.tex:91–147 and 04-calculus.tex:34–39,95–109. -/
theorem PacketTest.mainDemandAt_of_weaken {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O : PacketRequest m n k b} {T : PacketTest F n b O} (h : R.Refines O)
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (hd : (T.weaken h).MainDemandAt R sign α z) :
    T.MainDemandAt O sign α z := by
  rcases hd with ⟨j, p, hα, hl, hz⟩ | ⟨v, hv, hrest⟩
  · exact Or.inl ⟨j, p, hα, h.1 hl, T.ownerRegion_weaken_subset h _ _ _ hz⟩
  · obtain ⟨hb, hs, hl, ho, hz⟩ := hrest
    exact Or.inr ⟨v, h.2.2.2.1 v hv, hb, hs, hl, ho, T.ownerRegion_weaken_subset h _ _ _ hz⟩

/-- Coverage of a request covers every weaker request on smaller rooms.
Source: 03-separation.tex:91–147 and 04-calculus.tex:34–39,46–77. -/
theorem PacketTest.CoverAt.weaken {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O : PacketRequest m n k b} {T : PacketTest F n b O}
    {domain : Bool → PacketLabel m → Set ℂ} {background : Fin m → Bool → PacketLabel m → Set ℂ}
    {z : ℂ} (hc : T.CoverAt domain background z) (h : R.Refines O) :
    (T.weaken h).CoverAt domain background z :=
  ⟨fun sign α hd => hc.1 sign α (PacketTest.mainDemandAt_of_weaken h hd),
    fun v hv l hl ho hz => hc.2 v (h.2.2.2.1 v hv) l hl ho (T.ownerRegion_weaken_subset h _ _ _ hz)⟩

/-- Coverage passes to a test on smaller rooms whose request demands fewer labels and uses.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77. -/
theorem PacketTest.CoverAt.ofFewerDemands {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {S W : PacketRequest m n k b} {V : PacketTest F n b S} {U : PacketTest F n b W}
    {domain : Bool → PacketLabel m → Set ℂ} {background : Fin m → Bool → PacketLabel m → Set ℂ}
    {z : ℂ} (hc : V.CoverAt domain background z)
    (hown : ∀ sign j r, U.ownerRegion sign j r ⊆ V.ownerRegion sign j r)
    (hlabels : W.labels ⊆ S.labels) (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses) :
    U.CoverAt domain background z := by
  refine ⟨fun sign α hd => hc.1 sign α ?_, fun v hv l hl ho hz => hc.2 v (huses v hv) l hl ho
    (hown _ _ _ hz)⟩
  rcases hd with ⟨j, p, hα, hl, hz⟩ | ⟨v, hv, hb, hs, hl, ho, hz⟩
  · exact Or.inl ⟨j, p, hα, hlabels hl, hown _ _ _ hz⟩
  · exact Or.inr ⟨v, huses v hv, hb, hs, hl, ho, hown _ _ _ hz⟩

/-- A preparation transports coverage pointwise: wherever the source evaluation covers the demand
of the prepared request, the output evaluation covers the demand of the original request. This is
the step an anchor producer needs to keep the common coverage threshold of an anchor family.
Source: 03-separation.tex:1335–1354,1380–1392; 04-calculus.tex:46–77,245–313. -/
def PreparedCoverageTransport {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b} (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (evaluate : PreparedOverlayEvaluate C Q prepare refines) : Prop :=
  ∀ (R O : PacketRequest m n k b) (hPO : (prepare R).Refines O) (T : PacketTest F n b O)
    (E : PacketEvaluation C T) (z : ℂ), T.CoverAt E.domain E.backgroundRawDomain z →
    (T.weaken (PacketRequest.overlay_refines_right ((refines R).trans hPO))).CoverAt
      (evaluate R O hPO T E).domain (evaluate R O hPO T E).backgroundRawDomain z

/-- Coverage transports compose: the composite reads the first output on its own window,
which keeps its domains.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
theorem PreparedCoverageTransport.comp {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C Q W : PacketCore Tag F n b}
    {prepM : PacketRequest m n k b → PacketRequest m n k b}
    {refM : ∀ R : PacketRequest m n k b, R.Refines (prepM R)}
    {evalM : PreparedOverlayEvaluate C Q prepM refM}
    {prepN : PacketRequest m n k b → PacketRequest m n k b}
    {refN : ∀ R : PacketRequest m n k b, R.Refines (prepN R)}
    {evalN : PreparedOverlayEvaluate Q W prepN refN}
    (hM : PreparedCoverageTransport prepM refM evalM)
    (hN : PreparedCoverageTransport prepN refN evalN) :
    PreparedCoverageTransport (fun R => prepM (prepN R))
      (fun R => (refN R).trans (refM (prepN R)))
      (compOverlayEvaluate evalM evalN) := by
  intro R O hPO T E z hc
  have h := (refM (prepN R)).trans hPO
  exact hN R ((prepN R).overlay O)
    (PacketRequest.overlay_refines_left (PacketRequest.refines_refl _) h)
    (T.weaken (PacketRequest.overlay_refines_right h)) (evalM (prepN R) O hPO T E) z
    (hM (prepN R) O hPO T E z hc)

/-- A source operation prepares the OLD finite demand before any tests,
then constructs actual output evaluations on those same independent input
functions and geometry. All raw prefixes and background representatives
are supplied by PacketEvaluation. This forward property is separate from
numeric bounds, selected-history correspondence and root germ existence.
The map also transports request-level label growth and full differentiated
bounds from any controlled base family to the same family, at the side
weight `sideNeed`; neither the transport nor the side weight depends on the
added transitions or on a raised side weight. Its preparation carries the room-fit clause.
Source: 03-separation.tex:93–103,132–147; 04-calculus.tex:95–127,245–313,1006–1105. -/
structure PreparedPacketEvaluationMap {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C Q : PacketCore Tag F n b) where
  prepare : PacketRequest m n k b → PacketRequest m n k b
  refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)
  controlsSame : ∀ R : PacketRequest m n k b, (prepare R).ControlsSame R
  evaluate : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b (prepare R)),
    PacketEvaluation C T → PacketEvaluation Q (T.weaken (refines R))
  lifts : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b (prepare R))
    (E : PacketEvaluation C T), (evaluate R T E).lift = E.lift
  /-- The terminal determination is preserved.
  Source: 04-calculus.tex:95–127,245–313. -/
  terminal_lifts : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b (prepare R))
    (E : PacketEvaluation C T), (evaluate R T E).terminalLift = E.terminalLift
  /-- The forward evaluation on every test whose request is refined by the preparation, on the
  rooms of that test.
  Source: 04-calculus.tex:46–54,245–313. -/
  evaluateOn : PreparedOverlayEvaluate C Q prepare refines
  /-- At any point covered by the prepared input, the overlay covers
  its requested labels and background uses at that same point.
  Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109,245–313. -/
  coverage : PreparedCoverageTransport prepare refines evaluateOn
  evaluateOn_lift : ∀ (R O : PacketRequest m n k b) (hPO : (prepare R).Refines O)
    (T : PacketTest F n b O) (E : PacketEvaluation C T), (evaluateOn R O hPO T E).lift = E.lift
  evaluateOn_terminalLift : ∀ (R O : PacketRequest m n k b) (hPO : (prepare R).Refines O)
    (T : PacketTest F n b O) (E : PacketEvaluation C T),
    (evaluateOn R O hPO T E).terminalLift = E.terminalLift
  growthTransport : PacketRequest m n k b → ℝ → ℝ
  growthTransport_raiseSideWeight : ∀ (L : PacketRequest m n k b) (W K : ℝ),
    growthTransport (L.raiseSideWeight W) K = growthTransport L K
  /-- The growth constant and the preparation read only the shape of a request.
  Source: 03-separation.tex:93–103; 04-calculus.tex:245–313. -/
  growthControlInvariant : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' →
    (∀ K, growthTransport L K = growthTransport L' K) ∧ (prepare L).SameGrowthShape (prepare L')
  sideNeed : PacketRequest m n k b → ℝ → ℝ
  sideNeed_raiseSideWeight : ∀ (R : PacketRequest m n k b) (W K : ℝ),
    sideNeed (R.raiseSideWeight W) K = sideNeed R K
  /-- Every required transition is generated by a transition at
  the same band. Keeping that input entry keeps the generated entry.
  Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
  prepare_transitions : ∀ L R : PacketRequest m n k b,
    TransitionOrigins L.transitions R.transitions
      (prepare L).transitions (prepare R).transitions
  /-- The preparation keeps the held items and their entering prefixes.
  Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158,280–304. -/
  prepare_held : PreparationKeepsHeld C prepare
  prepare_growthExtension : ∀ L R : PacketRequest m n k b,
    L.GrowthExtension R → (prepare L).GrowthExtension (prepare R)
  prepare_raiseSideWeight : ∀ (R : PacketRequest m n k b) (W : ℝ),
    prepare (R.raiseSideWeight W) = (prepare R).raiseSideWeight W
  growthOfBase : PreparedGrowthTransport prepare refines evaluateOn growthTransport
  boundsOfBase : PreparedBoundsTransport prepare refines evaluateOn sideNeed
  /-- The room-fit clause of the preparation: monotone in the request, and a room of a request
  refined by the preparation that fits a later request over the items of the earlier one on the
  output core fits the prepared later request on the source core (`PreparationRoomFit`).
  Source: 03-separation.tex:91–98,106–112,1146–1162; 04-calculus.tex:46–77,280–304. -/
  prepare_roomFit : PreparationRoomFit C Q prepare
  /-- Retention of a fitted test room contained in the later input room.
  Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
  prepare_keepsIn : PreparationKeepsFittedRoomsIn Q prepare

namespace PreparedPacketEvaluationMap

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q W : PacketCore Tag F n b}

/-- An actual packet is its own forward source; no output-evaluation
existence is assumed in constructing the transport.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
def identity (C : PacketCore Tag F n b) : PreparedPacketEvaluationMap C C where
  prepare := id
  refines := PacketRequest.refines_refl
  controlsSame := PacketRequest.ControlsSame.refl
  evaluate := identityEvaluate C
  coverage := fun R _ hPO _ _ _ covered =>
    covered.weaken (PacketRequest.overlay_refines_right (R.refines_refl.trans hPO))
  lifts := by
    intro R T E
    rfl
  terminal_lifts := by
    intro R T E
    rfl
  evaluateOn := identityOverlayEvaluate C
  evaluateOn_lift := fun _ _ _ _ _ => rfl
  evaluateOn_terminalLift := fun _ _ _ _ _ => rfl
  growthTransport := fun _ K => K
  growthTransport_raiseSideWeight := fun _ _ _ => rfl
  growthControlInvariant := fun _ _ h => ⟨fun _ => rfl, h⟩
  sideNeed := fun _ _ => 0
  sideNeed_raiseSideWeight := fun _ _ _ => rfl
  prepare_transitions := fun _ _ => TransitionOrigins.identity _ _
  prepare_held := PreparationKeepsHeld.identity C
  prepare_growthExtension := fun _ _ h => h
  prepare_raiseSideWeight := fun _ _ => rfl
  growthOfBase := PreparedGrowthTransport.identity C
  boundsOfBase := PreparedBoundsTransport.identity C
  prepare_roomFit := PreparationRoomFit.identity C
  prepare_keepsIn := PreparationKeepsFittedRoomsIn.identity C

/-- Finite preparation composes before the actual test, retaining the
same independent input and every supplied local representative.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
def comp (M : PreparedPacketEvaluationMap C Q) (N : PreparedPacketEvaluationMap Q W) :
    PreparedPacketEvaluationMap C W where
  prepare := fun R => M.prepare (N.prepare R)
  refines := fun R => (N.refines R).trans (M.refines (N.prepare R))
  controlsSame := fun R => (M.controlsSame (N.prepare R)).trans (N.controlsSame R)
  evaluate := compEvaluate M.prepare M.refines M.evaluate N.prepare N.refines N.evaluate
  coverage := PreparedCoverageTransport.comp M.coverage N.coverage
  lifts := by
    intro R T E
    change (N.evaluate R (T.weaken (M.refines (N.prepare R)))
      (M.evaluate (N.prepare R) T E).windowed).lift = E.lift
    exact (N.lifts R _ _).trans (M.lifts (N.prepare R) T E)
  terminal_lifts := by
    intro R T E
    change (N.evaluate R (T.weaken (M.refines (N.prepare R)))
      (M.evaluate (N.prepare R) T E).windowed).terminalLift = E.terminalLift
    exact (N.terminal_lifts R _ _).trans (M.terminal_lifts (N.prepare R) T E)
  evaluateOn := compOverlayEvaluate M.evaluateOn N.evaluateOn
  evaluateOn_lift := fun R O hPO T E =>
    (N.evaluateOn_lift _ _ _ _ _).trans (M.evaluateOn_lift (N.prepare R) O hPO T E)
  evaluateOn_terminalLift := fun R O hPO T E =>
    (N.evaluateOn_terminalLift _ _ _ _ _).trans (M.evaluateOn_terminalLift (N.prepare R) O hPO T E)
  growthTransport := fun L K => N.growthTransport L (M.growthTransport (N.prepare L) K)
  growthTransport_raiseSideWeight := by
    intro L W' K
    change N.growthTransport (L.raiseSideWeight W')
        (M.growthTransport (N.prepare (L.raiseSideWeight W')) K) =
      N.growthTransport L (M.growthTransport (N.prepare L) K)
    rw [N.prepare_raiseSideWeight, M.growthTransport_raiseSideWeight,
      N.growthTransport_raiseSideWeight]
  growthControlInvariant := fun L L' h =>
    ⟨fun K => ((N.growthControlInvariant L L' h).1 _).trans
        (congrArg (N.growthTransport L')
          ((M.growthControlInvariant _ _ (N.growthControlInvariant L L' h).2).1 K)),
      (M.growthControlInvariant _ _ (N.growthControlInvariant L L' h).2).2⟩
  sideNeed := fun R K =>
    max (M.sideNeed (N.prepare R) K) (N.sideNeed R (M.growthTransport (N.prepare R) K))
  sideNeed_raiseSideWeight := by
    intro R W' K
    change max (M.sideNeed (N.prepare (R.raiseSideWeight W')) K)
        (N.sideNeed (R.raiseSideWeight W')
          (M.growthTransport (N.prepare (R.raiseSideWeight W')) K)) =
      max (M.sideNeed (N.prepare R) K) (N.sideNeed R (M.growthTransport (N.prepare R) K))
    rw [N.prepare_raiseSideWeight, M.sideNeed_raiseSideWeight,
      M.growthTransport_raiseSideWeight, N.sideNeed_raiseSideWeight]
  prepare_transitions := fun L R =>
    (N.prepare_transitions L R).trans (M.prepare_transitions _ _)
  prepare_held := PreparationKeepsHeld.comp M.prepare_held
    (PreparationKeepsHeld.of_core N.prepare_held C) N.refines
    (by
      intro R S sub
      exact ((N.controlsSame R).derivatives.subset.trans sub).trans
        (N.controlsSame S).derivatives.symm.subset)
    fun R => (N.controlsSame R).retainedJoins
  prepare_growthExtension := fun L R h =>
    M.prepare_growthExtension _ _ (N.prepare_growthExtension L R h)
  prepare_raiseSideWeight := by
    intro R W'
    change M.prepare (N.prepare (R.raiseSideWeight W')) =
      (M.prepare (N.prepare R)).raiseSideWeight W'
    rw [N.prepare_raiseSideWeight, M.prepare_raiseSideWeight]
  growthOfBase := PreparedGrowthTransport.comp M.growthOfBase N.growthOfBase
    N.prepare_growthExtension
  boundsOfBase := PreparedBoundsTransport.comp M.growthOfBase M.boundsOfBase N.boundsOfBase
    (fun R => (N.controlsSame R).minimumSideWeight)
  prepare_roomFit := PreparationRoomFit.comp M.refines M.prepare_roomFit N.prepare_roomFit
  prepare_keepsIn := PreparationKeepsFittedRoomsIn.comp M.refines N.prepare_roomFit
    M.prepare_keepsIn N.prepare_keepsIn

/-- The identity carrier is realized by an actual evaluation from the
old availability tree, and its real source room contains a genuine anchor.
This verifies more than a conditional map with no possible seed.
Source: 03-separation.tex:78–112; 04-calculus.tex:34–42. -/
theorem identity_nonvacuity (C : PacketCore Tag F n b) (D : PacketData C)
    (R : PacketRequest m n k b) :
    ∃ (O : PacketRequest m n k b) (T : PacketTest F n b O),
      Nonempty (PacketEvaluation C T) ∧
      Nonempty (PreparedPacketEvaluationMap C C) ∧ C.realDomain.Nonempty := by
  obtain ⟨targets⟩ := D.regime.targets_nonempty (D.plan R).working
  obtain ⟨_, history, _⟩ := D.availability.through_anchors R targets
  let state := D.availability.state (history 0)
  exact ⟨state.request, state.family.test (), ⟨state.evaluation ()⟩,
    ⟨identity C⟩, ⟨D.regime.point 0, D.regime.admissible 0⟩⟩

end PreparedPacketEvaluationMap

/-- Forget only ordinary-room demands in a real target sequence; the anchor
points, lifts, logarithms, backgrounds and flag sequence are retained literally. -/
def PacketTargets.weaken {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    (T : PacketTargets C O) (h : R.Refines O) : PacketTargets C R where
  firstBand := T.firstBand
  firstBand_zero := T.firstBand_zero
  point := T.point
  point_admissible := T.point_admissible
  lift := T.lift
  lift_real := T.lift_real
  central := T.central
  logarithm := T.logarithm
  background := T.background
  logarithm_real := T.logarithm_real
  background_real := T.background_real
  ordinary_range := by
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, hs, _⟩
    exact fun q => hs (T.ordinary_range q)
  flag := T.flag
  flag_saturated := T.flag_saturated
  flag_scale := T.flag_scale
  flag_background := T.flag_background

theorem ControlledPacketTests.Covers.weaken {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R O : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b O ι} {expressions : List (RateExpression m)}
    (hcov : A.Covers expressions) (h : R.Refines O)
    (htaylor : R.taylorOrder = O.taylorOrder) :
    (A.weaken h htaylor).Covers expressions :=
  hcov

/-- A coverage-transporting preparation covers the overlay demand with its overlay evaluation.
Source: 03-separation.tex:91–147,1335–1354; 04-calculus.tex:46–77,245–313. -/
theorem coverAt_preparedOverlayEvaluation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C Q : PacketCore Tag F n b}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {evaluate : PreparedOverlayEvaluate C Q prepare refines}
    (hM : PreparedCoverageTransport prepare refines evaluate)
    {R O : PacketRequest m n k b} (hPO : (prepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) {z : ℂ}
    (hc : T.CoverAt E.domain E.backgroundRawDomain z) :
    (T.weaken (PacketRequest.overlay_refines_right ((refines R).trans hPO))).CoverAt
      (preparedOverlayEvaluation prepare refines evaluate hPO E).domain
      (preparedOverlayEvaluation prepare refines evaluate hPO E).backgroundRawDomain z :=
  hM R O hPO T E z hc

/-- The identity preparation keeps the evaluation, so it transports coverage pointwise.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
theorem PreparedCoverageTransport.identity {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) :
    PreparedCoverageTransport (C := C) (Q := C) id PacketRequest.refines_refl
      (identityOverlayEvaluate C) :=
  fun R _ hPO _ _ _ hc => hc.weaken (PacketRequest.overlay_refines_right (R.refines_refl.trans hPO))

/-- Where new evaluations on the weakened anchor tests cover the weaker demand whenever the old
evaluations cover the old demand, the old coverage threshold serves the new evaluations on the
smaller window. Source: 03-separation.tex:1335–1354,1380–1392 and 04-calculus.tex:46–77. -/
theorem IndependentAnchorTests.coverage_transport {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C Q : PacketCore Tag F n b}
    {R O : PacketRequest m n k b} {T' : PacketTargets C O}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests T' expressions) (h : R.Refines O)
    (eval : ∀ q, PacketEvaluation Q ((I.family.test q).weaken h))
    (hcover : ∀ q z, (I.family.test q).CoverAt (I.evaluation q).domain
        (I.evaluation q).backgroundRawDomain z →
      ((I.family.test q).weaken h).CoverAt (eval q).domain (eval q).backgroundRawDomain z) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ I.family.threshold.comparisons, e.1 = t.1) ∧
      ∀ q (z : ℂ), ((I.family.test q).weaken h).InWindow H z.re →
        ((I.family.test q).weaken h).CoverAt (eval q).domain (eval q).backgroundRawDomain z := by
  obtain ⟨H, hH, hcov⟩ := I.coverage
  exact ⟨H, hH, fun q z hwin => hcover q z (hcov q z
    ⟨(sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _).trans hwin.1, hwin.2⟩)⟩

/-- The old coverage threshold serves the weakened evaluations of the same anchor tests.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
theorem IndependentAnchorTests.coverage_weaken {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R O : PacketRequest m n k b} {T' : PacketTargets C O}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests T' expressions) (h : R.Refines O) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ I.family.threshold.comparisons, e.1 = t.1) ∧
      ∀ q (z : ℂ), ((I.family.test q).weaken h).InWindow H z.re →
        ((I.family.test q).weaken h).CoverAt ((I.evaluation q).weaken h).domain
          ((I.evaluation q).weaken h).backgroundRawDomain z :=
  I.coverage_transport h (fun q => (I.evaluation q).weaken h) fun _ _ hc => hc.weaken h

/-- Transport independent anchor tests along a request refinement and a family
of weakened evaluations on any target packet sharing the same anchor points,
first band and lifts, with one coverage threshold for the new evaluations.
Source: 03-separation.tex:1335–1354,1380–1392 and 04-calculus.tex:46–77,704–794. -/
def IndependentAnchorTests.ofEvaluation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C Q : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTargets Q R} {T' : PacketTargets C O}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests T' expressions)
    (h : R.Refines O) (htaylor : R.taylorOrder = O.taylorOrder)
    (hband : T.firstBand = T'.firstBand)
    (hpoint : T.point = T'.point) (hlift_target : T.lift = T'.lift)
    (eval : ∀ q, PacketEvaluation Q ((I.family.test q).weaken h))
    (hlift : ∀ q sign, (eval q).lift sign T.firstBand =
      (I.evaluation q).lift sign T'.firstBand)
    (hcoverage : ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ I.family.threshold.comparisons, e.1 = t.1) ∧
      ∀ q (z : ℂ), ((I.family.test q).weaken h).InWindow H z.re →
        ((I.family.test q).weaken h).CoverAt (eval q).domain (eval q).backgroundRawDomain z) :
    IndependentAnchorTests T expressions where
  subsequence := I.subsequence
  strictMono := I.strictMono
  family := I.family.weaken h htaylor
  evaluation := eval
  comparisons := I.comparisons.weaken h htaylor
  coverage := hcoverage
  anchor_input := fun q => by
    rw [hpoint]
    exact I.anchor_input q

  anchor_room := fun q sign => by
    rw [hband]
    exact (I.family.test q).mem_weaken_domain h (I.anchor_room q sign)
      (by
        change (I.family.test q).workingAnchor - R.backstep <
          ((I.family.test q).workingAnchor : ℂ).re
        rw [Complex.ofReal_re]; linarith [R.backstep_positive])
  anchor_lift := fun q sign => by
    rw [hlift q sign, I.anchor_lift q sign, hlift_target]
  anchors_far := I.anchors_far
  threshold_clockFree := I.threshold_clockFree

/-- Weaken independent anchor tests along a request refinement with equal
Taylor order.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
def IndependentAnchorTests.weaken {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTargets C O} {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests T expressions)
    (h : R.Refines O) (htaylor : R.taylorOrder = O.taylorOrder) :
    IndependentAnchorTests (T.weaken h) expressions :=
  I.ofEvaluation h htaylor rfl rfl rfl (fun q => (I.evaluation q).weaken h)
    (fun _ _ => rfl) (I.coverage_weaken h)

/-- Every point `x ∈ C.realDomain` has free coordinates equal to the real
exponential of its real logarithm branch at `F.freeNode l`. -/
theorem PacketCore.free_eq_exp_realLogarithm {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    {x : Space (n + k)} (hx : x ∈ C.realDomain) (l : Fin k) :
    x (Fin.natAdd n l) =
      Real.exp (C.realLogarithm x hx (F.freeNode l)).value.re := by
  have h := (C.flag_identity true C.firstBand (C.realLift x)
    (fun j => (x j : ℂ)) (C.realLogarithm x hx) (C.realBackground x hx)).1 l
  have hre := congrArg Complex.re h
  simpa only [Complex.exp_re, C.real_logarithm_values x hx (F.freeNode l),
    Real.cos_zero, mul_one, Complex.ofReal_re] using hre.symm

/-- Every point `x ∈ C.realDomain` has strictly positive free coordinates
`0 < x (Fin.natAdd n l)`. -/
theorem PacketCore.free_pos_of_mem_realDomain {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    {x : Space (n + k)} (hx : x ∈ C.realDomain) (l : Fin k) :
    0 < x (Fin.natAdd n l) := by
  rw [C.free_eq_exp_realLogarithm hx l]
  exact Real.exp_pos _

/-- Real free target coordinates at index `Fin.natAdd n l` coincide with the
positive flag scale `targets.flag.scale q (F.freeNode l)`. -/
theorem PacketTargets.point_natAdd_eq_scale {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} (targets : PacketTargets C R)
    (q : ℕ) (l : Fin k) :
    targets.point q (Fin.natAdd n l) = targets.flag.scale q (F.freeNode l) := by
  have h := (C.flag_identity true targets.firstBand (targets.lift q)
    (fun j => (targets.point q j : ℂ)) (targets.logarithm q)
    (targets.background q)).1 l
  have hre := congrArg Complex.re h
  have heq : Real.exp (targets.logarithm q (F.freeNode l)).value.re =
      targets.point q (Fin.natAdd n l) := by
    simpa only [Complex.exp_re, targets.logarithm_real q (F.freeNode l),
      Real.cos_zero, mul_one, Complex.ofReal_re] using hre
  rw [targets.flag_scale, heq]

/-- Real free target coordinates at index `Fin.natAdd n l` are strictly
positive. Since `PacketTargets.free q l` is definitionally
`targets.point q (Fin.natAdd n l)`, this gives `0 < targets.free q l`. -/
theorem PacketTargets.point_natAdd_pos {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} (targets : PacketTargets C R)
    (q : ℕ) (l : Fin k) :
    0 < targets.point q (Fin.natAdd n l) := by
  rw [targets.point_natAdd_eq_scale q l, targets.flag_scale q (F.freeNode l)]
  exact Real.exp_pos _

/-- Background label requests are monotone under request refinement. -/
theorem RequestedBackgroundLabel.mono {m n k : ℕ} {b : Space n}
    {R O : PacketRequest m n k b} (h : R.Refines O)
    {sign : Bool} {j : Fin m} {α : Space j.val} {l : Fin m}
    (hreq : RequestedBackgroundLabel R sign j α l) :
    RequestedBackgroundLabel O sign j α l := by
  rcases hreq with ⟨u, hu, hsign, hbg, hlabel⟩
  exact ⟨u, h.2.2.2.1 u hu, hsign, hbg, hlabel⟩

/-- The atom domains of a weakened evaluation lie in those of the evaluation; only the
background and logarithm domains, which are rooms, are cut. -/
theorem PacketAtom.domain_weaken_subset {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R O : PacketRequest m n k b} {T : PacketTest F n b O}
    (E : PacketEvaluation C T) (h : R.Refines O) (a : PacketAtom C) :
    a.domain (E.weaken h) ⊆ a.domain E := by
  cases a with
  | raw => exact subset_rfl
  | backgroundRaw => exact subset_rfl
  | background sign j l => exact fun _ hz => T.weaken_domain_subset h hz
  | logarithm sign j l => exact fun _ hz => T.weaken_domain_subset h hz
  | cutoff => exact subset_rfl

/-- A point of an atom domain past the cut of the weaker request lies in the atom domain of the
weakened evaluation. -/
theorem PacketAtom.mem_domain_weaken {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R O : PacketRequest m n k b} {T : PacketTest F n b O}
    (E : PacketEvaluation C T) (h : R.Refines O) (a : PacketAtom C) {z : ℂ}
    (hz : z ∈ a.domain E) (hcut : T.workingAnchor - R.backstep < z.re) :
    z ∈ a.domain (E.weaken h) := by
  cases a with
  | raw => exact hz
  | backgroundRaw => exact hz
  | background sign j l => exact T.mem_weaken_domain h hz hcut
  | logarithm sign j l => exact T.mem_weaken_domain h hz hcut
  | cutoff => exact hz

@[simp] theorem PacketAtom.evaluation_lift_weaken {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R O : PacketRequest m n k b} {T : PacketTest F n b O}
    (E : PacketEvaluation C T) (h : R.Refines O) (a : PacketAtom C) :
    (a.evaluation (E.weaken h)).lift = (a.evaluation E).lift := by
  cases a <;> rfl

/-- Weaken a formula evaluation along `R.Refines O` on a smaller domain past the cut of `R`,
without changing its independent jets. -/
def FormulaEvaluation.weaken {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} {E : PacketEvaluation C T}
    {f : PacketFormula C} {D D' : Set ℂ}
    (FE : FormulaEvaluation E f D) (h : R.Refines O) (hD : D' ⊆ D)
    (hcut : ∀ z ∈ D', T.workingAnchor - R.backstep < z.re) :
    FormulaEvaluation (E.weaken h) f D' where
  atom_domains := fun a ha z hz =>
    PacketAtom.mem_domain_weaken E h a (FE.atom_domains a ha (hD hz)) (hcut z hz)
  jet := FE.jet
  local_formula := fun z hz => by
    simpa only [PacketAtom.evaluation_lift_weaken, PacketTest.weaken_input] using
      FE.local_formula z (hD hz)

/-- Weaken a uniform background transition along `R.Refines O` when the
requests share the same Taylor order.
See 03-separation.tex:115–147 and 04-calculus.tex:141–158. -/
def UniformBackgroundTransition.weaken {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R O : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b O ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ}
    {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundTransition A E l sign j M H K)
    (h : R.Refines O) (htaylor : R.taylorOrder = O.taylorOrder) :
    UniformBackgroundTransition (A.weaken h htaylor)
      (fun i => (E i).weaken h) l sign j M H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  cutoff_positive := U.cutoff_positive
  evaluation := fun i => (U.evaluation i).weaken h
    (fun _ hz => ⟨(A.test i).weaken_fringe_subset h hz.1,
      (sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _).trans hz.2.1, hz.2.2⟩)
    (fun _ hz => ((A.test i).weaken h).cut_lt_re_of_mem_room (sign := sign) (j := j) hz.1.1)
  estimate := fun i word hword z hz =>
    U.estimate i word (h.2.2.1 hword) z
      ⟨(A.test i).weaken_fringe_subset h hz.1,
        (sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _).trans hz.2.1, hz.2.2⟩
  zero_child := fun i hj word hword z hz =>
    U.zero_child i hj word (h.2.2.1 hword) z
      ⟨(A.test i).weaken_fringe_subset h hz.1,
        (sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _).trans hz.2.1, hz.2.2⟩

theorem SamePacketPath.weaken {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O R' O' : PacketRequest m n k b}
    {T : PacketTest F n b O} {U : PacketTest F n b O'}
    (h : R.Refines O) (h' : R'.Refines O')
    (hsame : SamePacketPath T U) :
    SamePacketPath (T.weaken h) (U.weaken h') :=
  hsame

theorem laterRequestJoin_controlsSame_right {m n k : ℕ} {b : Space n}
    (Q S' : PacketRequest m n k b) :
    (laterRequestJoin Q S').ControlsSame S' :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem laterRequestJoin_refines_left_of_controlsSame {m n k : ℕ} {b : Space n}
    {Q S' : PacketRequest m n k b} (h : Q.ControlsSame S') :
    Q.Refines (laterRequestJoin Q S') := by
  have hsmall : (laterRequestJoin Q S').ordinary.smaller ⊆
      (laterRequestJoin Q S').ordinary.larger :=
    subset_closure.trans (laterRequestJoin Q S').ordinary.closure_inside
  have hQsmall : Q.ordinary.smaller ⊆ Q.ordinary.larger :=
    subset_closure.trans Q.ordinary.closure_inside
  refine ⟨Finset.subset_union_left, ?_, ?_, fun _ hu => List.mem_append_left _ hu,
    ?_, ?_, fun _ ht => List.mem_append_left _ ht, ?_, ?_, ?_, ?_,
    hsmall.trans (laterRequestJoin_ordinary_larger_subset_left Q S'),
    (laterRequestJoin_ordinary_larger_subset_left Q S').trans hQsmall,
    fun _ hU => List.mem_append_left _ hU⟩
  · change Q.retainedJoins ⊆ S'.retainedJoins
    rw [h.retainedJoins]
  · change Q.derivatives ⊆ S'.derivatives
    rw [h.derivatives]
  · change Q.minimumSideWeight ≤ S'.minimumSideWeight
    rw [h.minimumSideWeight]
  · intro j
    change S'.maximumJoinEpsilon j ≤ Q.maximumJoinEpsilon j
    rw [h.maximumJoinEpsilon]
  · change Q.normalizations ⊆ S'.normalizations
    rw [h.normalizations]
  · change Q.jetOrder ≤ S'.jetOrder
    rw [h.jetOrder]
  · change Q.taylorOrder ≤ S'.taylorOrder
    rw [h.taylorOrder]
  · change Q.backstep ≤ S'.backstep
    rw [h.backstep]

namespace PreparedPacketEvaluationMap

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b}

/-- Evaluate a prepared evaluation map on any test `T : PacketTest F n b O`
whose request `O` is refined by `M.prepare R`, producing an output evaluation
on `T.weaken ((M.refines R).trans hM)` with the identical lift. -/
def evaluateWeaken (M : PreparedPacketEvaluationMap C Q)
    {R O : PacketRequest m n k b} (hM : (M.prepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    PacketEvaluation Q (T.weaken ((M.refines R).trans hM)) :=
  M.evaluate R (T.weaken hM) (E.weaken hM)

@[simp] theorem evaluateWeaken_lift (M : PreparedPacketEvaluationMap C Q)
    {R O : PacketRequest m n k b} (hM : (M.prepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    (M.evaluateWeaken hM E).lift = E.lift :=
  M.lifts R (T.weaken hM) (E.weaken hM)

/-- Evaluate a prepared evaluation map on a base test `T : PacketTest F n b O`
when `(M.prepare S).Refines O`, landing directly on the overlay request
`S.overlay O`, on the rooms of `T`. -/
def evaluateOverlay (M : PreparedPacketEvaluationMap C Q)
    {S O : PacketRequest m n k b} (hMO : (M.prepare S).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    PacketEvaluation Q
      (T.weaken (PacketRequest.overlay_refines_right ((M.refines S).trans hMO))) :=
  M.evaluateOn S O hMO T E

@[simp] theorem evaluateOverlay_lift (M : PreparedPacketEvaluationMap C Q)
    {S O : PacketRequest m n k b} (hMO : (M.prepare S).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    (M.evaluateOverlay hMO E).lift = E.lift :=
  M.evaluateOn_lift S O hMO T E

/-- The overlay evaluation is the one the transport fields speak about. -/
theorem evaluateOverlay_eq_prepared (M : PreparedPacketEvaluationMap C Q)
    {S O : PacketRequest m n k b} (hMO : (M.prepare S).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    M.evaluateOverlay hMO E = preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hMO E :=
  rfl

/-- Evaluate a prepared evaluation map on a base test `T : PacketTest F n b O`
when `(M.prepare S).Refines O`, landing on any weakened test `T.weaken hWO`
whose request `W` demands a subset of `S`'s `labels` and `domainUses`. -/
def evaluateTo (M : PreparedPacketEvaluationMap C Q)
    {S W O : PacketRequest m n k b}
    (hMO : (M.prepare S).Refines O) (hWO : W.Refines O)
    (hlabels : W.labels ⊆ S.labels)
    (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    PacketEvaluation Q (T.weaken hWO) :=
  PacketEvaluation.ofWeakenLabels
    (PacketRequest.overlay_refines_right ((M.refines S).trans hMO)) hWO hlabels huses
    hWO.2.2.2.2.2.2.2.2.2.2.1 (M.evaluateOverlay hMO E)

@[simp] theorem evaluateTo_lift (M : PreparedPacketEvaluationMap C Q)
    {S W O : PacketRequest m n k b}
    (hMO : (M.prepare S).Refines O) (hWO : W.Refines O)
    (hlabels : W.labels ⊆ S.labels)
    (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    (M.evaluateTo hMO hWO hlabels huses E).lift = E.lift :=
  M.evaluateOverlay_lift hMO E
/-- Where the base evaluation covers the base demand, a coverage-transporting prepared map
covers the demand of any weakened test with fewer labels and uses.
Source: 03-separation.tex:91–147,1335–1354; 04-calculus.tex:46–77,245–313. -/
theorem coverAt_evaluateTo (M : PreparedPacketEvaluationMap C Q)
    (hM : PreparedCoverageTransport M.prepare M.refines M.evaluateOn)
    {S W O : PacketRequest m n k b} (hMO : (M.prepare S).Refines O) (hWO : W.Refines O)
    (hlabels : W.labels ⊆ S.labels) (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) {z : ℂ}
    (hc : T.CoverAt E.domain E.backgroundRawDomain z) :
    (T.weaken hWO).CoverAt (M.evaluateTo hMO hWO hlabels huses E).domain
      (M.evaluateTo hMO hWO hlabels huses E).backgroundRawDomain z :=
  (hM S O hMO T E z hc).ofFewerDemands
    (T.ownerRegion_weaken_mono hWO
      (PacketRequest.overlay_refines_right ((M.refines S).trans hMO))
      hWO.2.2.2.2.2.2.2.2.2.2.1) hlabels huses


end PreparedPacketEvaluationMap

/-- Weakening a controlled test family preserves `UniformForwardThresholds`,
since `weaken` retains `threshold`, `workingAnchor`, and `path`, and the
smaller request has the smaller backstep. -/
theorem ControlledPacketTests.UniformForwardThresholds.weaken
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O : PacketRequest m n k b} {A : ControlledPacketTests F b O ℕ}
    (hU : A.UniformForwardThresholds)
    (h : R.Refines O) (htaylor : R.taylorOrder = O.taylorOrder) :
    (A.weaken h htaylor).UniformForwardThresholds :=
  fun H hH backstep hb => hU H hH backstep
    (hb.trans (by linarith [h.2.2.2.2.2.2.2.2.2.2.1]))

/-- Retain the uniform angular controls when the tests preserve the
member geometry, path starts and working anchors. A smaller backstep
moves the cut forward, preserving the bound on each path start.
Source: 03-separation.tex:91–112,1335–1392 and 04-calculus.tex:36–57. -/
def UniformAnchorGeometry.ofSameGeometry
    {Tag Tag' : Type} {m n k n' : ℕ} {F : FlagSignature m k}
    {b : Space n} {b' : Space n'}
    {C : PacketCore Tag F n b} {Q : PacketCore Tag' F n' b'}
    {O : PacketRequest m n k b} {R : PacketRequest m n' k b'}
    {T' : PacketTargets C O} {T : PacketTargets Q R}
    {expressions' expressions : List (RateExpression m)}
    {I : IndependentAnchorTests T' expressions'}
    {I' : IndependentAnchorTests T expressions}
    (G : UniformAnchorGeometry I)
    (hstart : ∀ q, (I'.family.test q).geometry.commonStart = (I.family.test q).geometry.commonStart)
    (hpoly : ∀ q, (I'.family.test q).geometry.polylogPower = (I.family.test q).geometry.polylogPower)
    (hbuf : ∀ q, (I'.family.test q).geometry.bufferPower = (I.family.test q).geometry.bufferPower)
    (hweight : ∀ q, (I'.family.test q).geometry.sideWeight = (I.family.test q).geometry.sideWeight)
    (heps : ∀ q, (I'.family.test q).geometry.epsilon = (I.family.test q).geometry.epsilon)
    (hpath : ∀ q, (I'.family.test q).path.start = (I.family.test q).path.start)
    (hanchor : ∀ q, (I'.family.test q).workingAnchor = (I.family.test q).workingAnchor)
    (hback : R.backstep ≤ O.backstep) :
    UniformAnchorGeometry I' where
  start := G.start
  path_bound := fun q => by
    rw [hpath q, hanchor q]
    exact (G.path_bound q).trans (max_le_max (by linarith) le_rfl)
  polylogPower := G.polylogPower
  polylog_bound := fun q => (hpoly q).le.trans (G.polylog_bound q)
  bufferPower := G.bufferPower
  buffer_bound := fun q => (hbuf q).le.trans (G.buffer_bound q)
  sideWeight := G.sideWeight
  side_weight_bound := fun q => (hweight q).le.trans (G.side_weight_bound q)
  epsilon := G.epsilon
  epsilon_positive := G.epsilon_positive
  epsilon_fixed := fun q j => (congr_fun (heps q) j).trans (G.epsilon_fixed q j)

/-- Transport `UniformAnchorGeometry` along `IndependentAnchorTests.ofEvaluation`.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
def UniformAnchorGeometry.ofEvaluation
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C Q : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTargets Q R} {T' : PacketTargets C O}
    {expressions : List (RateExpression m)}
    {I : IndependentAnchorTests T' expressions}
    (G : UniformAnchorGeometry I)
    (h : R.Refines O) (htaylor : R.taylorOrder = O.taylorOrder)
    (hband : T.firstBand = T'.firstBand)
    (hpoint : T.point = T'.point) (hlift_target : T.lift = T'.lift)
    (eval : ∀ q, PacketEvaluation Q ((I.family.test q).weaken h))
    (hlift : ∀ q sign, (eval q).lift sign T.firstBand =
      (I.evaluation q).lift sign T'.firstBand)
    (hcoverage : ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ I.family.threshold.comparisons, e.1 = t.1) ∧
      ∀ q (z : ℂ), ((I.family.test q).weaken h).InWindow H z.re →
        ((I.family.test q).weaken h).CoverAt (eval q).domain (eval q).backgroundRawDomain z) (hB : R.backstep = O.backstep) :
    UniformAnchorGeometry
      (I.ofEvaluation h htaylor hband hpoint hlift_target eval hlift hcoverage) :=
  G.ofSameGeometry (fun q => (I.family.test q).weaken_commonStart_of_backstep h hB) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) h.2.2.2.2.2.2.2.2.2.2.1

/-- Transport `UniformAnchorGeometry` along `IndependentAnchorTests.weaken`.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
def UniformAnchorGeometry.weaken
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTargets C O} {expressions : List (RateExpression m)}
    {I : IndependentAnchorTests T expressions}
    (G : UniformAnchorGeometry I)
    (h : R.Refines O) (htaylor : R.taylorOrder = O.taylorOrder)
    (hB : R.backstep = O.backstep) :
    UniformAnchorGeometry (I.weaken h htaylor) :=
  G.ofEvaluation h htaylor rfl rfl rfl (fun q => (I.evaluation q).weaken h) (fun _ _ => rfl)
    (I.coverage_weaken h) hB

#print axioms PacketTest.weaken
#print axioms PacketTest.weaken_input
#print axioms PacketEvaluation.weaken
#print axioms PacketTargets.weaken
#print axioms ControlledPacketTests.weaken
#print axioms ControlledPacketTests.Covers.weaken
#print axioms IndependentAnchorTests.ofEvaluation
#print axioms IndependentAnchorTests.weaken
#print axioms PacketCore.free_eq_exp_realLogarithm
#print axioms PacketCore.free_pos_of_mem_realDomain
#print axioms PacketTargets.point_natAdd_eq_scale
#print axioms PacketTargets.point_natAdd_pos
#print axioms RequestedBackgroundLabel.mono
#print axioms PacketAtom.domain_weaken_subset
#print axioms PacketAtom.mem_domain_weaken
#print axioms PacketAtom.evaluation_lift_weaken
#print axioms FormulaEvaluation.weaken
#print axioms UniformBackgroundTransition.weaken
#print axioms SamePacketPath.weaken
#print axioms PacketRequest.overlay_controls
#print axioms PacketRequest.overlay_refines_left
#print axioms PacketRequest.overlay_refines_right
#print axioms laterRequestJoin
#print axioms laterRequestJoin_refines_right
#print axioms laterRequestJoin_retainedJoins
#print axioms LaterRequestExtension.of_controlsSame
#print axioms LaterRequestExtension.overlay_step
#print axioms PacketRequest.ControlsSame.refl
#print axioms PacketRequest.ControlsSame.symm
#print axioms PacketRequest.ControlsSame.trans
#print axioms laterRequestJoin_controlsSame_right
#print axioms laterRequestJoin_refines_left_of_controlsSame
#print axioms PacketEvaluation.ofWeakenLabels
#print axioms PacketEvaluation.ofWeakenLabels_lift
#print axioms PreparedPacketEvaluationMap.evaluateWeaken
#print axioms PreparedPacketEvaluationMap.evaluateWeaken_lift
#print axioms PreparedPacketEvaluationMap.evaluateTo
#print axioms PreparedPacketEvaluationMap.evaluateTo_lift
#print axioms PreparedPacketEvaluationMap.evaluateOverlay
#print axioms PreparedPacketEvaluationMap.evaluateOverlay_lift
#print axioms PreparedPacketEvaluationMap.evaluateOverlay_eq_prepared
#print axioms PreparedPacketEvaluationMap.identity
#print axioms PreparedPacketEvaluationMap.comp
#print axioms PreparedPacketEvaluationMap.identity_nonvacuity
#print axioms ControlledPacketTests.UniformForwardThresholds.weaken
#print axioms UniformAnchorGeometry.ofSameGeometry
#print axioms UniformAnchorGeometry.ofEvaluation
#print axioms UniformAnchorGeometry.weaken
#print axioms PacketTest.CoverAt.weaken
#print axioms PacketTest.CoverAt.ofFewerDemands
#print axioms PreparedCoverageTransport.identity
#print axioms PreparedCoverageTransport.comp
#print axioms IndependentAnchorTests.coverage_transport

end Hilbert16.Blueprint

