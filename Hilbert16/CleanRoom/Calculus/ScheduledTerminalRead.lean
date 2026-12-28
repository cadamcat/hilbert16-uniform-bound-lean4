import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PreparedWindowGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalEdge
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalPhase
import Hilbert16.CleanRoom.Calculus.ScheduledWindowContinuation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalCappedAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalReadAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalSelectedAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalSourcesAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalTrackedPlan
import Hilbert16.CleanRoom.Calculus.TerminalTrackedRead
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.TerminalRequestAt
import Hilbert16.Separation.UniformFamilies
/-! # The final comparison of a scheduled terminal visit

The inherited clock and the answer's safe interval determine
the terminal margin. The same distance works for every smaller
angle cap at the last band.
Source: `03-separation.tex:91–112,142–172,1118–1166,1335–1354`,
`04-calculus.tex:34–77,223–241,505–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}
  {R : PacketRequest m n k b} {P : ScheduledScalarData V.carrier C growth}
  {p : Fin m} {ell : Space m} {clock : ℝ}

structure TerminalPrefixAt (V : ServedChart C) (near : Set (ComplexSpace n))
    (growth : PacketRequest m n k b → ℝ) (R : PacketRequest m n k b)
    (clock : ℝ) (Q : TerminalWorkingPrefix D p ell) : Prop where
  request : Q.request = R
  ready : TerminalStripAt V near growth Q.source
  listed : ∃ t ∈ Q.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor
  control : ClockValuesAtMost Q.coupling.control.far.threshold clock
  packet : ClockValuesAtMost Q.coupling.coupled.bounds.threshold clock

theorem TerminalPrefixAt.tail {Q T : TerminalWorkingPrefix D p ell}
    (state : TerminalPrefixAt V near growth R clock Q) {N : ℕ} (tail : WorkingPrefixTail Q T N) :
    TerminalPrefixAt V near growth R clock T := by
  rcases Q with ⟨W, S, coupling, window, cert⟩
  rcases T with ⟨W', S', coupling', window', cert'⟩
  have req := tail.request
  dsimp only at req
  subst W'
  have source := tail.source
  dsimp only at source
  have eq := eq_of_heq source
  subst S'
  obtain ⟨strip, box, tracked, within⟩ := state.ready.strip
  exact ⟨state.request, ⟨S.reindexCofinal_exact _ (tendsto_add_atTop_nat N) state.ready.exact,
    cert', state.ready.clock, state.ready.tracked.reindex _,
    strip.reindex _, box, tracked.reindex _, within⟩, state.listed,
    tail.control_threshold.symm ▸ state.control, tail.bounds_threshold.symm ▸ state.packet⟩

set_option maxHeartbeats 4400000 in
theorem ScheduledTerminalVisit.readLast {seed : P.Answer} (visit : ScheduledTerminalVisit P seed ell)
    (tails : TrackedCertificatesOnTails V near D growth)
    (fixed : FixedWindowAdvance V near D P visit.finish.answer)
    (joins : (P.working visit.parent).retainedJoins = Finset.univ.filter (· < packetLastBand C))
    (K : Set (ComplexSpace n)) (compact : IsCompact K)
    (room : (P.working visit.parent).ordinary.larger ⊆ K)
    (terminal : TerminalRoomAt C (packetLastBand C) ell (ell (packetLastBand C)) K)
    (zero : ∀ c ∈ earlierChildSet C (packetLastBand C) ell (ell (packetLastBand C)), ∀ sign,
        (C.tree.array sign).coeff (exponentOfCoordinates m (Function.update ell (packetLastBand C) c)) = 0)
    (old : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ Q : TerminalWorkingPrefix D (packetLastBand C) ell,
      TerminalPrefixAt V near growth (P.working visit.parent) old Q →
      ∀ cap : Fin m → ℝ, (∀ j, 0 < cap j) →
        (∀ j, j < packetLastBand C → (Q.source.family.test 0).geometry.epsilon j ≤ cap j) →
      ∀ anchor : ℕ → ℝ, (∀ᶠ i in atTop, (Q.source.family.test i).workingAnchor + L ≤ anchor i) →
        TerminalReadsOn Q.source ell anchor cap L := by
  let last := packetLastBand C
  let R := P.working visit.parent
  have closed (i j : Fin m) (ij : i ≤ j) (used : j ∈ R.retainedJoins) : i ∈ R.retainedJoins := by
    rw [joins] at used ⊢
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ij.trans_lt (Finset.mem_filter.mp used).2⟩
  have fresh : last ∉ R.retainedJoins := by rw [joins]; simp [last]
  obtain ⟨shift, shift0, _, serve⟩ := visit.finish.advanceStrip rfl closed fixed 0
  let W := P.working visit.finish.answer
  let margin := terminalWorkingSourceMargin W.backstep W.safeIntervalLength
    D.uniform_forward_anchors.rateConstant old last.val
  let L : ℝ := max 3 (max (margin + shift) (1 + max 0 old + 4))
  refine ⟨L, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro Q state cap capPos earlierAngles anchor past
  rcases Q with ⟨Rold, family, coupled, window, certified⟩
  have req := state.request
  dsimp only at req
  subst Rold
  let first : TerminalWorkingPrefix D last ell := ⟨R, family, coupled, window, certified⟩
  obtain ⟨N, next, move⟩ := serve cap capPos family state.ready
  let index := fun q : ℕ => q + N
  let cofinal := tendsto_add_atTop_nat N
  let tail := family.reindexCofinal index cofinal
  have tailCert : D.uniform_forward_anchors.certified R tail := tails family certified state.ready.tracked N
  obtain ⟨tailPrefix, tailReq, tailSource, tailClock, _⟩ :=
    TerminalWorkingPrefix.exists_on_cofinal first state.ready.exact index cofinal tailCert
  rcases tailPrefix with ⟨Rtail, tailFamily, tailCoupled, tailWindow, tailKept⟩
  dsimp only at tailReq
  subst Rtail
  dsimp only at tailSource
  have sameTail : tailFamily = tail := eq_of_heq tailSource
  subst tailFamily
  let QP : TerminalWorkingPrefix D last ell := ⟨R, tail, tailCoupled, tailWindow, tailKept⟩
  have hzero : ∀ q, EarlierTerminalZero (QP.member q) (ell last) := fun _ => zero
  have hclock : ClockValuesAtMost QP.coupling.control.far.threshold old := by
    change ClockValuesAtMost tailCoupled.control.far.threshold old
    change tailCoupled.control.far.threshold = coupled.control.far.threshold at tailClock
    rw [tailClock]
    exact state.control
  have hangle j : next.controls.epsilon j ≤ R.maximumJoinEpsilon j := by
    rw [← next.controls.epsilon_fixed 0 j]
    exact (move.angles 0 j).trans ((family.family.test (index 0)).join_epsilon_guard j)
  have hlastCap : next.controls.epsilon last ≤ cap last := by
    rw [← next.controls.epsilon_fixed 0 last]
    exact move.fresh 0 last fresh
  have floor : next.StartFloor := Eventually.of_forall fun i => by
    rw [(next.family.test i).geometry_backstep]
    exact sub_le_self _ (by norm_num)
  obtain ⟨step, actualShift, sources⟩ := exists_capped_terminal_sources_atWorkingCut D QP hzero K compact room
    terminal next hangle hlastCap visit.finish.refines visit.finish.extension visit.finish.joins shift0
    move.successor move.rooms move.issued.exact floor move.expressions move.phase move.issued.certified
    hclock move.issued.clock move.estimates.1 move.rates.clockFree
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
  have readyTerminal := workingCutTerminalFamilyOn_of_sources QP hzero K compact room roomOfCoefficient
    step hclock sources (fun q => anchor (index q)) pastTail
  exact TerminalReadsOn.of_tail (terminalReadsOn_of_workingCutFamily QP hzero K _ cap (le_max_left _ _) oldEpsilon readyTerminal)

#print axioms TerminalPrefixAt.tail
#print axioms ScheduledTerminalVisit.readLast

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
