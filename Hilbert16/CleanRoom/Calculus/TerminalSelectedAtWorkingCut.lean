import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalCappedAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalInputsAt
import Hilbert16.CleanRoom.Calculus.TerminalRawGrowthClock
import Hilbert16.CleanRoom.Calculus.TerminalReadyAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalRecouplingAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalSourcesAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.Retest.FormalArray
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.CoupledGrowthPropagation
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.Pending.LateFarThreshold
import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.TerminalRequestAt
import Hilbert16.Separation.UniformFamilies
/-! # Terminal sources on the selected working windows
Source: `03-separation.tex:91–112,435–500,1118–1147,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The numerical source margin on a terminal successor. -/
def terminalWorkingSourceMargin (back safe rate old : ℝ) (levels : ℕ) : ℝ :=
  let clock := max old 0
  let step := rate * Real.log 3 + |safe|
  terminalInputsMargin back clock (coupledGrowthClockBound clock step levels) clock
    (coupledGrowthWidth 0 step levels) rate safe + 4

set_option maxHeartbeats 3000000 in
/-- The selected successor and its actual reply receipts suffice for the
terminal sources. The resulting margin reads only numerical data of the
request and the preceding chain. -/
theorem exists_capped_terminal_sources_atWorkingCut (D : PacketData C) {ell : Space m}
    (P : TerminalWorkingPrefix D (packetLastBand C) ell)
    (zero : ∀ q, EarlierTerminalZero (P.member q) (ell (packetLastBand C)))
    (K : Set (ComplexSpace n)) (compact : IsCompact K) (room : P.request.ordinary.larger ⊆ K)
    (terminalRoom : TerminalRoomAt C (packetLastBand C) ell (ell (packetLastBand C)) K)
    {R' : PacketRequest m n k b} (S : ControlledHistoryFamily D R')
    {cap : ℝ}
    (angles : ∀ j, S.controls.epsilon j ≤ P.request.maximumJoinEpsilon j)
    (angle : S.controls.epsilon (packetLastBand C) ≤ cap)
    (refines : (terminalRequestAt C P.request (packetLastBand C) ell (ell (packetLastBand C))
      P.request.ordinary).Refines R')
    (later : LaterRequestExtension P.request R')
    (joins : R'.retainedJoins = P.request.retainedJoins)
    {shift : ℝ} (shiftNonneg : 0 ≤ shift) (rel : P.source.Successor shift S)
    (rooms : ∀ q sign j, ((S.family.test q).geometry.room sign j).domain ⊆
      ((P.source.family.test q).geometry.room sign j).domain)
    (exact : S.Exact) (floor : S.StartFloor) (expressions : ExpressionsKept P.source.family S.family)
    (phase : UniformGoodContourPhase S.family) (certified : D.uniform_forward_anchors.certified R' S)
    {old : ℝ}
    (oldClock : ClockValuesAtMost P.coupling.control.far.threshold old)
    (ownClock : ClockValuesAtMost S.family.threshold 0)
    (losses : NumericalSourceLossesOn S.evaluation S.bounds)
    (rateOnly : S.bounds.threshold.ClockFree) :
    ∃ step : WorkingCutRecoupling P cap,
      step.shift = shift ∧
      WorkingCutTerminalSources step.next (ell (packetLastBand C)) (fun q => zero q)
        (terminalWorkingSourceMargin R'.backstep R'.safeIntervalLength
          D.uniform_forward_anchors.rateConstant old (packetLastBand C).val) := by
  let last := packetLastBand C
  let a := ell last
  have below : ∀ j ∈ R'.retainedJoins, j < last := by
    intro j hj
    have requestState : (D.pathSupply.state (P.member 0).history).request = P.request := by
      rw [P.coupling.history 0, P.source.request 0]
    rw [joins, ← requestState] at hj
    exact (P.member 0).no_later_joins j hj
  have newClock := clockValuesAtMost_of_clockFree rateOnly 0
  obtain ⟨G, I, innerClock, boundsClock⟩ :=
    exists_terminal_inputs_recoupled_atWorkingCut D P a S refines later joins rel expressions phase
      rooms oldClock newClock ownClock losses
  obtain ⟨coupling, hG, controlClock, late, proxies⟩ :=
    exists_uniform_terminal_control_atWorkingCut S exact G I below innerClock
  let v := max old 0
  have vNonneg : 0 ≤ v := le_max_right _ _
  have within : max (max old 0) 0 ≤ v := max_le le_rfl vNonneg
  have coupledBounds : ClockValuesAtMost coupling.coupled.bounds.threshold v := by
    rw [hG]
    exact boundsClock.mono within
  obtain ⟨growth, growthBack, growthClock⟩ := exists_coupled_raw_growth_clockWithin coupling.coupled coupling.control
    D.uniform_forward_anchors.rateConstant_positive S.rate vNonneg (controlClock.mono within) coupledBounds
    (fun hp => (proxies hp).1.mono within) (fun hp => (proxies hp).2)
  obtain ⟨labels, _, _, _, _, _, window, _, _, _⟩ :=
    terminal_working_request_facts P a S refines later joins
  let next : TerminalWorkingPrefix D last ell := {
    request := R'
    source := S
    coupling := coupling
    window := window
    certified := certified }
  let step : WorkingCutRecoupling P cap := {
    next := next
    shift := shift
    shift_nonneg := shiftNonneg
    relation := rel
    later := later
    joins := joins
    rooms := rooms
    angles := angles
    angle := angle
    labels := labels }
  have aBudget : a < max 0 (childBudget a) + 1 := by
    have : a < childBudget a := by
      unfold childBudget
      linarith [le_max_left a 0]
    linarith [le_max_right 0 (childBudget a)]
  have props := terminalRequestAt_refines_properties P.request a P.request.ordinary
    (fun sign => room.trans (terminalRoom.1 sign a (Or.inl rfl) aBudget.le))
    (fun c hc sign t ht => terminalRoom.2.1 c hc sign t (room ht))
    (fun sign => ⟨K, compact, room, fun c hc hb => terminalRoom.1 sign c hc hb.le⟩) R' refines
  exact ⟨step, rfl, workingCutTerminalSources_of_selected_growth D next a (fun q => zero q)
    props.1 props.2.1 props.2.2.1 props.2.2.2 floor late growth growthClock growthBack (controlClock.mono within)⟩

#print axioms exists_capped_terminal_sources_atWorkingCut

end Hilbert16.CleanRoom
