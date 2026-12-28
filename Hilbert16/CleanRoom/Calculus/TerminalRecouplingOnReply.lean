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
import Hilbert16.CleanRoom.Calculus.PositiveCappedTerminalFamily
import Hilbert16.CleanRoom.Calculus.PositiveTerminalAlong
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalInputsAt
import Hilbert16.CleanRoom.Calculus.TerminalRawGrowthClock
import Hilbert16.CleanRoom.Calculus.TerminalReadySources
import Hilbert16.CleanRoom.Calculus.TerminalRecouplingClock
import Hilbert16.CleanRoom.Calculus.TerminalReplyClock
import Hilbert16.CleanRoom.Calculus.TerminalSelectedControl
import Hilbert16.CleanRoom.Calculus.TerminalSourceAt
import Hilbert16.Retest.FormalArray
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.CoupledGrowthPropagation
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.Pending.LateFarThreshold
import Hilbert16.Separation.Pending.UniformTerminalFacts
import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.TerminalRequestAt
import Hilbert16.Separation.UniformFamilies
/-! # Terminal isolation on the selected capped reply

The successor's forward estimate bounds its original clock comparisons.
The coupled control and raw growth estimates then give one numerical
length for isolating the last coefficient on that same successor.
Source: `03-separation.tex:91–112,435–500,1118–1147,1335–1427`;
`04-calculus.tex:46–77,101–122`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The clock cap after the cuts, inherited joins and inner proxies have
been compared with the selected reply's working anchors. -/
def terminalReplyClockBound (old offset shift : ℝ) : ℝ :=
  max old (offset + max 1 shift + 1)

/-- The numerical source margin on a terminal successor. -/
def terminalReplySourceMargin (back safe rate old offset shift : ℝ) (levels : ℕ) : ℝ :=
  let clock := terminalReplyClockBound old offset shift
  let step := rate * Real.log 3 + |safe|
  terminalInputsMargin back clock (coupledGrowthClockBound clock step levels) clock
    (coupledGrowthWidth 0 step levels) rate safe + 4

set_option maxHeartbeats 3000000 in
/-- The selected successor and its actual reply receipts suffice for the
terminal sources. The resulting margin reads only numerical data of the
request and the preceding chain. -/
theorem exists_capped_terminal_sources_on_reply (D : PacketData C) {ell : Space m}
    (P : UniformPrefixFamily D (packetLastBand C) ell)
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
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (phase : UniformHorizontalPhase S.family) (certified : D.uniform_forward_anchors.certified R' S)
    {offset old : ℝ} (offsetNonneg : 0 ≤ offset)
    (anchor : ∀ q, (P.source.family.test q).workingAnchor ≤ (P.source.family.test q).path.anchor + offset)
    (oldClock : ClockValuesAtMost P.coupling.control.far.threshold old)
    (ownClock : ClockValuesAtMost S.family.threshold 0)
    (losses : NumericalSourceLossesOn S.evaluation S.bounds)
    {far : RateThreshold m} (common : CommonFar S.family far)
    (ready : ∀ q z, ForwardTarget S.family far q z → S.bounds.threshold.Ready (S.family.test q).path z.re) :
    ∃ step : CappedTerminalRecoupling P cap,
      step.shift = shift ∧
      TerminalSourcesAtMargin step.next (ell (packetLastBand C)) (fun q => zero q)
        (terminalReplySourceMargin R'.backstep R'.safeIntervalLength
          D.uniform_forward_anchors.rateConstant old offset shift (packetLastBand C).val) := by
  let last := packetLastBand C
  let a := ell last
  have below : ∀ j ∈ R'.retainedJoins, j < last := by
    intro j hj
    have requestState : (D.pathSupply.state (P.member 0).history).request = P.request := by
      rw [P.coupling.history 0, P.source.request 0]
    rw [joins, ← requestState] at hj
    exact (P.member 0).no_later_joins j hj
  have offset' q : (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + (offset + shift) := by
    rcases rel q with ⟨path, atAnchor, _, _⟩
    rcases path with ⟨_, _, _, _, pathAnchor, _⟩
    rw [atAnchor, ← pathAnchor]
    linarith [anchor q]
  have newClock := clockValuesAtMost_of_forwardTargets S.forward common ready offset'
  obtain ⟨G, I, innerClock, boundsClock⟩ :=
    exists_uniform_terminal_inputs_recoupled D P a S refines later joins rel expressions phase
      anchor oldClock newClock ownClock losses
  obtain ⟨coupling, hG, controlClock, late, proxies⟩ := exists_uniform_terminal_control_on_reply S exact G I
    below clock (add_nonneg offsetNonneg shiftNonneg) offset' ownClock innerClock
  let v := terminalReplyClockBound old offset shift
  have h₀ : 0 ≤ offset + max 1 shift + 1 := by linarith [le_max_left (1 : ℝ) shift]
  have h₁ : offset + shift + 1 ≤ offset + max 1 shift + 1 := by
    linarith [le_max_right (1 : ℝ) shift]
  have h₂ : offset + shift - R'.backstep ≤ offset + max 1 shift + 1 := by
    linarith [R'.backstep_positive]
  have h₃ : offset + max 1 shift ≤ offset + max 1 shift + 1 := by linarith
  have capLe : max (max (max old (offset + max 1 shift)) (offset + shift - R'.backstep)) 0 ≤ v :=
    max_le (max_le (max_le (le_max_left _ _) (h₃.trans (le_max_right _ _))) (h₂.trans (le_max_right _ _)))
      (h₀.trans (le_max_right _ _))
  have controlLe : max (max (max (max old (offset + max 1 shift)) (offset + shift - R'.backstep)) 0)
      (offset + shift + 1) ≤ v := max_le capLe (h₁.trans (le_max_right _ _))
  have vNonneg : 0 ≤ v := h₀.trans (le_max_right _ _)
  have coupledBounds : ClockValuesAtMost coupling.coupled.bounds.threshold v := by
    rw [hG]
    exact boundsClock.mono capLe
  obtain ⟨growth, growthBack, growthClock⟩ := exists_coupled_raw_growth_clockWithin coupling.coupled coupling.control
    D.uniform_forward_anchors.rateConstant_positive S.rate vNonneg (controlClock.mono controlLe) coupledBounds
    (fun hp => (proxies hp).1.mono capLe) (fun hp => (proxies hp).2)
  obtain ⟨labels, _, _, _, _, _, window, _, _, _⟩ :=
    uniform_terminal_request_facts P a S refines later joins
  let next : UniformPrefixFamily D last ell := {
    request := R'
    source := S
    coupling := coupling
    window := window
    clock := clock
    anchor_offset := ⟨offset + shift, offset'⟩
    certified := certified }
  let step : CappedTerminalRecoupling P cap := {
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
  exact ⟨step, rfl, terminalSourcesAtMargin_of_selected_growth D next a (fun q => zero q)
    props.1 props.2.1 props.2.2.1 props.2.2.2 floor late growth growthClock growthBack (controlClock.mono controlLe)⟩

#print axioms exists_capped_terminal_sources_on_reply

end Hilbert16.CleanRoom
