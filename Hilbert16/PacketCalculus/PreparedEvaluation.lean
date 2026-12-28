import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.PreparationRooms.Kept
/-!
# Prepared forward evaluations before their transports

The finite preparation and the forward evaluation of a prepared evaluation
map are fixed first; growth and bounds transports are proved afterwards from
these data and then complete the map.
Source: 04-calculus.tex:95–127,245–313.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Preparation and forward evaluation of a derived packet. -/
structure PreparedEvaluation (C Q : PacketCore Tag F n b) where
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
  evaluateOn_lift : ∀ (R O : PacketRequest m n k b) (hPO : (prepare R).Refines O)
    (T : PacketTest F n b O) (E : PacketEvaluation C T), (evaluateOn R O hPO T E).lift = E.lift
  evaluateOn_terminalLift : ∀ (R O : PacketRequest m n k b) (hPO : (prepare R).Refines O)
    (T : PacketTest F n b O) (E : PacketEvaluation C T),
    (evaluateOn R O hPO T E).terminalLift = E.terminalLift

namespace PreparedEvaluation

variable {C Q : PacketCore Tag F n b}

/-- Evaluate on any test whose request is refined by a preparation. -/
def evaluateWeaken (M : PreparedEvaluation C Q)
    {R O : PacketRequest m n k b} (hM : (M.prepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    PacketEvaluation Q (T.weaken ((M.refines R).trans hM)) :=
  M.evaluate R (T.weaken hM) (E.weaken hM)

@[simp] theorem evaluateWeaken_lift (M : PreparedEvaluation C Q)
    {R O : PacketRequest m n k b} (hM : (M.prepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    (M.evaluateWeaken hM E).lift = E.lift :=
  M.lifts R (T.weaken hM) (E.weaken hM)

/-- Evaluate on a base test, landing on the overlay of the demand. -/
def evaluateOverlay (M : PreparedEvaluation C Q)
    {S O : PacketRequest m n k b} (hMO : (M.prepare S).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    PacketEvaluation Q
      (T.weaken (PacketRequest.overlay_refines_right ((M.refines S).trans hMO))) :=
  preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hMO E

@[simp] theorem evaluateOverlay_lift (M : PreparedEvaluation C Q)
    {S O : PacketRequest m n k b} (hMO : (M.prepare S).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    (M.evaluateOverlay hMO E).lift = E.lift :=
  M.evaluateOn_lift S O hMO T E

/-- Complete a prepared evaluation by its transports and the room-fit clause of its
preparation, when the preparation keeps all controls.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def toMap (M : PreparedEvaluation C Q)
    (coverage : PreparedCoverageTransport M.prepare M.refines M.evaluateOn)
    (controlsSame : ∀ R : PacketRequest m n k b, (M.prepare R).ControlsSame R)
    (growthTransport : PacketRequest m n k b → ℝ → ℝ)
    (growthTransport_raiseSideWeight : ∀ (L : PacketRequest m n k b) (W K : ℝ),
      growthTransport (L.raiseSideWeight W) K = growthTransport L K)
    (growthControlInvariant : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' →
      (∀ K, growthTransport L K = growthTransport L' K) ∧
        (M.prepare L).SameGrowthShape (M.prepare L'))
    (sideNeed : PacketRequest m n k b → ℝ → ℝ)
    (sideNeed_raiseSideWeight : ∀ (R : PacketRequest m n k b) (W K : ℝ),
      sideNeed (R.raiseSideWeight W) K = sideNeed R K)
    (prepare_transitions : ∀ L R : PacketRequest m n k b,
      TransitionOrigins L.transitions R.transitions (M.prepare L).transitions (M.prepare R).transitions)
    (prepare_held : PreparationKeepsHeld C M.prepare)
    (prepare_growthExtension : ∀ L R : PacketRequest m n k b,
      L.GrowthExtension R → (M.prepare L).GrowthExtension (M.prepare R))
    (prepare_raiseSideWeight : ∀ (R : PacketRequest m n k b) (W : ℝ),
      M.prepare (R.raiseSideWeight W) = (M.prepare R).raiseSideWeight W)
    (growthOfBase : PreparedGrowthTransport M.prepare M.refines M.evaluateOn growthTransport)
    (boundsOfBase : PreparedBoundsTransport M.prepare M.refines M.evaluateOn sideNeed)
    (prepare_roomFit : PreparationRoomFit C Q M.prepare)
    (prepare_keepsIn : PreparationKeepsFittedRoomsIn Q M.prepare) :
    PreparedPacketEvaluationMap C Q where
  prepare := M.prepare
  refines := M.refines
  controlsSame := controlsSame
  evaluate := M.evaluate
  coverage := coverage
  lifts := M.lifts
  terminal_lifts := M.terminal_lifts
  evaluateOn := M.evaluateOn
  evaluateOn_lift := M.evaluateOn_lift
  evaluateOn_terminalLift := M.evaluateOn_terminalLift
  growthTransport := growthTransport
  growthTransport_raiseSideWeight := growthTransport_raiseSideWeight
  growthControlInvariant := growthControlInvariant
  sideNeed := sideNeed
  sideNeed_raiseSideWeight := sideNeed_raiseSideWeight
  prepare_transitions := prepare_transitions
  prepare_held := prepare_held
  prepare_growthExtension := prepare_growthExtension
  prepare_raiseSideWeight := prepare_raiseSideWeight
  growthOfBase := growthOfBase
  boundsOfBase := boundsOfBase
  prepare_roomFit := prepare_roomFit
  prepare_keepsIn := prepare_keepsIn

/-- Complete a prepared evaluation by its transports and the room-fit clause of its
preparation as a loose map.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def toLoose (M : PreparedEvaluation C Q)
    (coverage : PreparedCoverageTransport M.prepare M.refines M.evaluateOn)
    (growthTransport : PacketRequest m n k b → ℝ → ℝ)
    (growthTransport_raiseSideWeight : ∀ (L : PacketRequest m n k b) (W K : ℝ),
      growthTransport (L.raiseSideWeight W) K = growthTransport L K)
    (growthControlInvariant : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' →
      (∀ K, growthTransport L K = growthTransport L' K) ∧ (M.prepare L).SameGrowthShape (M.prepare L'))
    (sideNeed : PacketRequest m n k b → ℝ → ℝ)
    (sideNeed_raiseSideWeight : ∀ (R : PacketRequest m n k b) (W K : ℝ),
      sideNeed (R.raiseSideWeight W) K = sideNeed R K)
    (prepare_transitions : ∀ L R : PacketRequest m n k b,
      TransitionOrigins L.transitions R.transitions (M.prepare L).transitions (M.prepare R).transitions)
    (prepare_held : PreparationKeepsHeld C M.prepare)
    (prepare_growthExtension : ∀ L R : PacketRequest m n k b,
      L.GrowthExtension R → (M.prepare L).GrowthExtension (M.prepare R))
    (prepare_raiseSideWeight : ∀ (R : PacketRequest m n k b) (W : ℝ),
      M.prepare (R.raiseSideWeight W) = (M.prepare R).raiseSideWeight W)
    (growthOfBase : PreparedGrowthTransport M.prepare M.refines M.evaluateOn growthTransport)
    (boundsOfBase : PreparedBoundsTransport M.prepare M.refines M.evaluateOn sideNeed)
    (prepare_roomFit : PreparationRoomFit C Q M.prepare)
    (prepare_keepsIn : PreparationKeepsFittedRoomsIn Q M.prepare) :
    LooseEvaluationMap C Q where
  prepare := M.prepare
  refines := M.refines
  controlsLoose := M.controlsLoose
  evaluate := M.evaluate
  coverage := coverage
  lifts := M.lifts
  terminal_lifts := M.terminal_lifts
  evaluateOn := M.evaluateOn
  evaluateOn_lift := M.evaluateOn_lift
  evaluateOn_terminalLift := M.evaluateOn_terminalLift
  growthTransport := growthTransport
  growthTransport_raiseSideWeight := growthTransport_raiseSideWeight
  growthControlInvariant := growthControlInvariant
  sideNeed := sideNeed
  sideNeed_raiseSideWeight := sideNeed_raiseSideWeight
  prepare_transitions := prepare_transitions
  prepare_held := prepare_held
  prepare_growthExtension := prepare_growthExtension
  prepare_raiseSideWeight := prepare_raiseSideWeight
  growthOfBase := growthOfBase
  boundsOfBase := boundsOfBase
  prepare_roomFit := prepare_roomFit
  prepare_keepsIn := prepare_keepsIn

end PreparedEvaluation

end Hilbert16.PacketCalculus
