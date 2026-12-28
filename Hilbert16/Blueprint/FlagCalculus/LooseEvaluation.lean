import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LaterWordJoinLoose
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Pending.PreparationRoomFitComp
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.PreparationRooms.Kept
import Hilbert16.PreparationRooms.Pending.Comp
/-! # Loose prepared evaluation maps -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected word set agrees on equal input word sets. -/
theorem PreparationReadsWords.congr {prepare : PacketRequest m n k b → PacketRequest m n k b} (reads : PreparationReadsWords prepare)
    {R Q : PacketRequest m n k b} (same : R.derivatives = Q.derivatives) :
    (prepare R).derivatives = (prepare Q).derivatives :=
  Finset.Subset.antisymm (reads same.subset) (reads same.symm.subset)

/-- A preparation retaining the request controls preserves the derivative words. -/
theorem PreparationReadsWords.of_controlsSame {prepare : PacketRequest m n k b → PacketRequest m n k b}
    (controls : ∀ R, (prepare R).ControlsSame R) : PreparationReadsWords prepare := by
  intro R Q sub
  rw [(controls R).derivatives, (controls Q).derivatives]
  exact sub

/-- A forward evaluation of `Q` from `C` whose preparation may add derivative
words and orders, with the transports of prepared evaluation maps.
Source: 04-calculus.tex:95–127,356–402. -/
structure LooseEvaluationMap (C Q : PacketCore Tag F n b) where
  prepare : PacketRequest m n k b → PacketRequest m n k b
  refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)
  controlsLoose : ∀ R : PacketRequest m n k b, RequestControlsLoose (prepare R) R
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
  /-- The growth constant and the preparation read only the shape of a request, as for prepared
  evaluation maps (`PreparedPacketEvaluationMap.growthControlInvariant`): a preparation adds
  finite demands and orders fixed by the labels, uses, transitions and words of the request.
  Source: 03-separation.tex:93–103; 04-calculus.tex:245–313,356–402. -/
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

/-- A prepared evaluation map is a loose one.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
def PreparedPacketEvaluationMap.toLoose {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) : LooseEvaluationMap C Q where
  prepare := M.prepare
  refines := M.refines
  controlsLoose := fun R => .of_controlsSame (M.controlsSame R)
  evaluate := M.evaluate
  coverage := M.coverage
  lifts := M.lifts
  terminal_lifts := M.terminal_lifts
  evaluateOn := M.evaluateOn
  evaluateOn_lift := M.evaluateOn_lift
  evaluateOn_terminalLift := M.evaluateOn_terminalLift
  growthTransport := M.growthTransport
  growthTransport_raiseSideWeight := M.growthTransport_raiseSideWeight
  growthControlInvariant := M.growthControlInvariant
  sideNeed := M.sideNeed
  sideNeed_raiseSideWeight := M.sideNeed_raiseSideWeight
  prepare_transitions := M.prepare_transitions
  prepare_held := M.prepare_held
  prepare_growthExtension := M.prepare_growthExtension
  prepare_raiseSideWeight := M.prepare_raiseSideWeight
  growthOfBase := M.growthOfBase
  boundsOfBase := M.boundsOfBase
  prepare_roomFit := M.prepare_roomFit
  prepare_keepsIn := M.prepare_keepsIn

namespace LooseEvaluationMap

variable {C Q : PacketCore Tag F n b}

/-- The identity evaluation. -/
def identity (C : PacketCore Tag F n b) : LooseEvaluationMap C C :=
  (PreparedPacketEvaluationMap.identity C).toLoose

/-- Loose preparations compose before the actual test. The inner preparation
reads only the requested derivative words.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
def comp {W : PacketCore Tag F n b} (M : LooseEvaluationMap C Q) (N : LooseEvaluationMap Q W)
    (words : PreparationReadsWords N.prepare) :
    LooseEvaluationMap C W where
  prepare := fun R => M.prepare (N.prepare R)
  refines := fun R => (N.refines R).trans (M.refines (N.prepare R))
  controlsLoose := fun R => (M.controlsLoose (N.prepare R)).trans (N.controlsLoose R)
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
  prepare_held := (PreparationKeepsHeld.comp M.prepare_held
    (PreparationKeepsHeld.of_core N.prepare_held C) N.refines words
    fun R => (N.controlsLoose R).retainedJoins)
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
    (fun R => (N.controlsLoose R).minimumSideWeight)
  prepare_roomFit := PreparationRoomFit.comp M.refines M.prepare_roomFit N.prepare_roomFit
  prepare_keepsIn := PreparationKeepsFittedRoomsIn.comp M.refines N.prepare_roomFit
    M.prepare_keepsIn N.prepare_keepsIn

/-- Evaluate on any test whose request is refined by a preparation. -/
def evaluateWeaken (M : LooseEvaluationMap C Q) {R O : PacketRequest m n k b}
    (hM : (M.prepare R).Refines O) {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    PacketEvaluation Q (T.weaken ((M.refines R).trans hM)) :=
  M.evaluate R (T.weaken hM) (E.weaken hM)

@[simp] theorem evaluateWeaken_lift (M : LooseEvaluationMap C Q) {R O : PacketRequest m n k b}
    (hM : (M.prepare R).Refines O) {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    (M.evaluateWeaken hM E).lift = E.lift :=
  M.lifts R (T.weaken hM) (E.weaken hM)

/-- Evaluate on a base test, landing on the overlay of the demand, on the rooms of the base
test. -/
def evaluateOverlay (M : LooseEvaluationMap C Q) {S O : PacketRequest m n k b}
    (hMO : (M.prepare S).Refines O) {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    PacketEvaluation Q
      (T.weaken (PacketRequest.overlay_refines_right ((M.refines S).trans hMO))) :=
  preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hMO E

@[simp] theorem evaluateOverlay_lift (M : LooseEvaluationMap C Q) {S O : PacketRequest m n k b}
    (hMO : (M.prepare S).Refines O) {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    (M.evaluateOverlay hMO E).lift = E.lift :=
  M.evaluateOn_lift S O hMO T E

/-- Evaluate on a base test, landing on any weakened test demanding fewer
labels and uses. -/
def evaluateTo (M : LooseEvaluationMap C Q) {S W O : PacketRequest m n k b}
    (hMO : (M.prepare S).Refines O) (hWO : W.Refines O)
    (hlabels : W.labels ⊆ S.labels) (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    PacketEvaluation Q (T.weaken hWO) :=
  PacketEvaluation.ofWeakenLabels
    (PacketRequest.overlay_refines_right ((M.refines S).trans hMO)) hWO hlabels huses
    hWO.2.2.2.2.2.2.2.2.2.2.1 (M.evaluateOverlay hMO E)

@[simp] theorem evaluateTo_lift (M : LooseEvaluationMap C Q) {S W O : PacketRequest m n k b}
    (hMO : (M.prepare S).Refines O) (hWO : W.Refines O)
    (hlabels : W.labels ⊆ S.labels) (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    (M.evaluateTo hMO hWO hlabels huses E).lift = E.lift :=
  M.evaluateOverlay_lift hMO E

/-- The identity loose map transports coverage pointwise.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
theorem coverageTransport_identity (C : PacketCore Tag F n b) :
    PreparedCoverageTransport (identity C).prepare (identity C).refines (identity C).evaluateOn :=
  PreparedCoverageTransport.identity C

/-- Coverage transports of loose maps compose.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
theorem coverageTransport_comp {W : PacketCore Tag F n b} {M : LooseEvaluationMap C Q}
    {N : LooseEvaluationMap Q W}
    (hM : PreparedCoverageTransport M.prepare M.refines M.evaluateOn)
    (hN : PreparedCoverageTransport N.prepare N.refines N.evaluateOn)
    (words : PreparationReadsWords N.prepare) :
    PreparedCoverageTransport (M.comp N words).prepare (M.comp N words).refines
      (M.comp N words).evaluateOn :=
  PreparedCoverageTransport.comp hM hN

/-- Where the base evaluation covers the base demand, a coverage-transporting loose map covers
the demand of any weakened test with fewer labels and uses.
Source: 03-separation.tex:91–147,1335–1354; 04-calculus.tex:46–77,245–313. -/
theorem coverAt_evaluateTo (M : LooseEvaluationMap C Q)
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

end LooseEvaluationMap

/-- Transport independent anchor tests from a base request to the overlay of a
demand along a restriction and a loose evaluation map that transports coverage.
Source: 03-separation.tex:1335–1354,1380–1392; 04-calculus.tex:46–77,245–313. -/
def IndependentAnchorTests.ofOverlayLooseMap {C Q : PacketCore Tag F n b}
    {S O : PacketRequest m n k b} {targets : PacketTargets Q (S.overlay O)}
    {expressions : List (RateExpression m)}
    (P : PacketRestriction C Q) (M : LooseEvaluationMap C Q) (hMO : (M.prepare S).Refines O)
    (I : IndependentAnchorTests
      (targets.ofRestrictionSmaller P
        (show (S.overlay O).ordinary.smaller ⊆ O.ordinary.smaller from Set.Subset.rfl))
      expressions)
    (hM : PreparedCoverageTransport M.prepare M.refines M.evaluateOn) :
    IndependentAnchorTests targets expressions :=
  I.ofEvaluation (PacketRequest.overlay_refines_right ((M.refines S).trans hMO)) rfl rfl rfl rfl
    (fun q => M.evaluateTo hMO (PacketRequest.overlay_refines_right ((M.refines S).trans hMO))
      Set.Subset.rfl (fun _ h => h) (I.evaluation q))
    (fun q sign => congrFun (congrFun (M.evaluateTo_lift hMO
      (PacketRequest.overlay_refines_right ((M.refines S).trans hMO)) Set.Subset.rfl
      (fun _ h => h) (I.evaluation q)) sign) _)
    (I.coverage_transport _ _ fun q _ hc => M.coverAt_evaluateTo hM hMO
      (PacketRequest.overlay_refines_right ((M.refines S).trans hMO)) Set.Subset.rfl
      (fun _ h => h) (I.evaluation q) hc)

/-- Transport uniform anchor geometry along the overlay transport.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
def UniformAnchorGeometry.ofOverlayLooseMap {C Q : PacketCore Tag F n b}
    {S O : PacketRequest m n k b} {targets : PacketTargets Q (S.overlay O)}
    {expressions : List (RateExpression m)}
    (P : PacketRestriction C Q) (M : LooseEvaluationMap C Q) (hMO : (M.prepare S).Refines O)
    {I : IndependentAnchorTests
      (targets.ofRestrictionSmaller P
        (show (S.overlay O).ordinary.smaller ⊆ O.ordinary.smaller from Set.Subset.rfl))
      expressions}
    (G : UniformAnchorGeometry I)
    (hM : PreparedCoverageTransport M.prepare M.refines M.evaluateOn) :
    UniformAnchorGeometry (IndependentAnchorTests.ofOverlayLooseMap P M hMO I hM) :=
  G.ofSameGeometry (fun q => (I.family.test q).weaken_commonStart_of_backstep
      (PacketRequest.overlay_refines_right ((M.refines S).trans hMO)) rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
    (PacketRequest.overlay_refines_right ((M.refines S).trans hMO)).2.2.2.2.2.2.2.2.2.2.1

end Hilbert16.Blueprint
