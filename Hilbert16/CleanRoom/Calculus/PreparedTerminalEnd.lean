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
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalPrefixReindex
import Hilbert16.CleanRoom.Calculus.TerminalRecouplingOnReply
import Hilbert16.CleanRoom.Calculus.TerminalSourceAt
import Hilbert16.CleanRoom.Calculus.TerminalTrackedPlan
import Hilbert16.CleanRoom.Calculus.TerminalTrackedRead
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.TerminalRequestAt
import Hilbert16.Separation.UniformFamilies
/-! # The last-band comparison on the prepared successor

Source: `03-separation.tex:91–112,1118–1147,1380–1394,1410–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.PreparedTerminalSuccessors

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} (P : PreparedTerminalSuccessors D)

set_option maxHeartbeats 4500000 in
/-- For the fixed last-band answer, one distance serves all the tracked
prefixes with the given bounds on their existing clock and anchor offset. -/
theorem terminal
    (a : P.Answer) (ell : Space m)
    (K : Set (ComplexSpace n)) (compact : IsCompact K)
    (room : (P.request a).ordinary.larger ⊆ K)
    (terminal : TerminalRoomAt C (packetLastBand C) ell (ell (packetLastBand C)) K)
    (extension : let R := P.request a
      LaterRequestExtension R (terminalRequestAt C R (packetLastBand C) ell (ell (packetLastBand C)) R.ordinary))
    (fit : let R := P.request a
      OrdinaryRoomFits C (R.withRoom R.ordinary)
        (terminalRequestAt C R (packetLastBand C) ell (ell (packetLastBand C)) R.ordinary))
    (offset old : ℝ) (offsetNonneg : 0 ≤ offset) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ lastPrefix : UniformPrefixFamily D (packetLastBand C) ell,
      lastPrefix.request = P.request a → lastPrefix.source.Exact →
      (∀ c, c ∈ earlierChildSet C (packetLastBand C) ell (ell (packetLastBand C)) → ∀ sign,
        (C.tree.array sign).coeff
          (exponentOfCoordinates m (Function.update ell (packetLastBand C) c)) = 0) →
      (∀ i, (lastPrefix.source.family.test i).workingAnchor ≤ (lastPrefix.source.family.test i).path.anchor + offset) →
      ClockValuesAtMost lastPrefix.coupling.control.far.threshold old →
      ClockValuesAtMost lastPrefix.source.family.threshold 0 →
      (∀ h : lastPrefix.request = P.request a, P.admits a (h ▸ lastPrefix.source)) →
      ∀ cap : Fin m → ℝ, (∀ j, 0 < cap j) →
        (∀ j, j < packetLastBand C → (lastPrefix.source.family.test 0).geometry.epsilon j ≤ cap j) →
      ∀ anchor : ℕ → ℝ,
      (∀ᶠ i in atTop, (lastPrefix.source.family.test i).workingAnchor + L ≤ anchor i) →
      TerminalReadsOn lastPrefix.source ell anchor cap L := by
  let last := packetLastBand C
  let R := P.request a
  let Q := terminalRequestAt C R last ell (ell last) R.ordinary
  obtain ⟨a', shift, shift0, refines, compatible, _, joins, _, serve⟩ :=
    P.next a Q extension rfl fit
  let W := P.request a'
  let margin := terminalReplySourceMargin W.backstep W.safeIntervalLength
    D.uniform_forward_anchors.rateConstant old offset shift last.val
  let L : ℝ := max 3 (max (margin + shift) (1 + max 0 old + 4))
  refine ⟨L, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro lastPrefix req exact zero atAnchor oldClock familyClock prepared
    cap capPos earlierAngles anchor past
  rcases lastPrefix with ⟨Rold, family, coupled, window, clock, boundedAnchor, certified⟩
  dsimp only at req
  subst Rold
  let lastPrefix : UniformPrefixFamily D last ell := ⟨R, family, coupled, window, clock, boundedAnchor, certified⟩
  have lastFresh : last ∉ R.retainedJoins := by
    intro used
    have readState : (D.pathSupply.state (lastPrefix.member 0).history).request = R := by
      rw [lastPrefix.coupling.history 0, lastPrefix.source.request 0]
    rw [← readState] at used
    exact (lt_irrefl last) ((lastPrefix.member 0).no_later_joins last used)
  obtain ⟨N, next, nextHeld, nextExact, floor, successor, expressions, nextClock, phase, receipts, _,
    nextFamilyClock, angles, freshAngles, inside⟩ :=
    serve cap capPos family (prepared rfl) familyClock
  have nextCert := P.certified a' next nextHeld
  let index := fun q : ℕ => q + N
  let cofinal := tendsto_add_atTop_nat N
  let tail := family.reindexCofinal index cofinal
  have tailCert : D.uniform_forward_anchors.certified R tail := P.certified a tail (P.tail a family (prepared rfl) N)
  obtain ⟨tailPrefix, tailReq, tailSource, tailClock, _⟩ :=
    exists_uniform_prefix_on_cofinal lastPrefix exact index cofinal tailCert
  rcases tailPrefix with ⟨Rtail, tailFamily, tailCoupled, tailWindow, tailClockListed, tailOffset, tailKept⟩
  dsimp only at tailReq
  subst Rtail
  dsimp only at tailSource
  have sameTail : tailFamily = tail := eq_of_heq tailSource
  subst tailFamily
  let QP : UniformPrefixFamily D last ell :=
    ⟨R, tail, tailCoupled, tailWindow, tailClockListed, tailOffset, tailKept⟩
  have hzero : ∀ q, EarlierTerminalZero (QP.member q) (ell last) := fun _ => zero
  have hclock : ClockValuesAtMost QP.coupling.control.far.threshold old := by
    change ClockValuesAtMost tailCoupled.control.far.threshold old
    change tailCoupled.control.far.threshold = coupled.control.far.threshold at tailClock
    exact tailClock.symm ▸ oldClock
  have hangle j : next.controls.epsilon j ≤ R.maximumJoinEpsilon j := by
    rw [← next.controls.epsilon_fixed 0 j]
    exact (angles 0 j).trans ((family.family.test (index 0)).join_epsilon_guard j)
  have hlastCap : next.controls.epsilon last ≤ cap last := by
    rw [← next.controls.epsilon_fixed 0 last]
    exact freshAngles 0 last lastFresh
  obtain ⟨losses, far, common, ready⟩ := receipts
  obtain ⟨step, actualShift, sources⟩ := exists_capped_terminal_sources_on_reply D QP hzero K compact room
    terminal next hangle hlastCap refines compatible joins shift0 successor inside nextExact floor expressions
    nextClock phase nextCert offsetNonneg (fun q => atAnchor (index q)) hclock nextFamilyClock losses common ready
  have roomOfCoefficient sign : K ⊆ (C.coefficient sign (Function.update ell last (ell last))).domain := by
    have less : ell last < childBudget (ell last) := by
      unfold childBudget
      linarith [le_max_left (ell last) 0]
    exact terminal.1 sign (ell last) (Or.inl rfl) (by linarith [le_max_right 0 (childBudget (ell last))])
  have pastTail : ∀ᶠ q in atTop, (QP.source.family.test q).workingAnchor +
      max (margin + step.shift) (1 + max 0 old + 4) ≤ anchor (index q) := by
    filter_upwards [cofinal.eventually past] with q late
    rw [actualShift]
    change (family.family.test (q + N)).workingAnchor +
      max (margin + shift) (1 + max 0 old + 4) ≤ anchor (q + N)
    have h := le_max_right (3 : ℝ) (max (margin + shift) (1 + max 0 old + 4))
    change _ + L ≤ _ at late
    dsimp only [L] at late
    linarith
  have oldEpsilon j (below : j < last) : (QP.source.family.test 0).geometry.epsilon j ≤ cap j := by
    change (family.family.test (index 0)).geometry.epsilon j ≤ cap j
    rw [family.controls.epsilon_fixed (index 0) j, ← family.controls.epsilon_fixed 0 j]
    exact earlierAngles j below
  have readyTerminal := cappedTerminalFamilyOn_of_sources QP hzero K compact room roomOfCoefficient
    step hclock sources (fun q => anchor (index q)) pastTail
  exact TerminalReadsOn.of_tail (terminalReadsOn_of_selected_family QP hzero K _ cap (le_max_left _ _) oldEpsilon readyTerminal)

#print axioms terminal

end Hilbert16.CleanRoom.JointGrowth.PreparedTerminalSuccessors
