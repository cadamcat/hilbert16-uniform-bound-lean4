import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FinitePreparedLeavesCut
import Hilbert16.CleanRoom.Calculus.PositiveJointPoint
import Hilbert16.CleanRoom.Calculus.PositiveTerminalChain
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalChild
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalEarlier
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalEdge
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalPhase
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalRead
import Hilbert16.CleanRoom.Calculus.ScheduledWindowContinuation
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalTrackedCompose
import Hilbert16.CleanRoom.Calculus.TerminalTrackedLeaf
import Hilbert16.CleanRoom.Calculus.TerminalTrackedRead
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.TerminalRequestAt
import Hilbert16.Separation.UniformFamilies
/-! # Terminal leaves at the scheduled working cut

Compute the sum of the advances along the selected branch. A
smaller prescribed cap is imposed at the root and retained at all
subsequent levels. The final estimate is returned to the original
path at its original physical cut.
Source: `03-separation.tex:91–112,142–172,1065–1166,1211–1255,1335–1354`,
`04-calculus.tex:34–77,223–241,505–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}
  {P : ScheduledScalarData V.carrier C growth}
  {p : Fin m} {ell : Space m} {seed a : P.Answer}

set_option maxHeartbeats 5500000 in
theorem ScheduledPrefix.reachStrip (chain : ScheduledPrefix P seed ell p a)
    (joins : (P.working seed).retainedJoins = ∅)
    (zero : ∀ j c, c < ell j → ZeroSubtree C.tree (PacketLabel.child j (prefixCoefficients ell j) c))
    (tails : TrackedCertificatesOnTails V near D growth)
    (fixed : ∀ x ∈ chain.answers, [] ∈ (P.working x).derivatives → FixedWindowAdvance V near D P x) :
    (P.working a).retainedJoins = Finset.univ.filter (· < p) ∧
    (P.working a).ordinary.larger = (P.working seed).ordinary.larger ∧
    ∃ shift clock : ℝ, 0 ≤ shift ∧
      ∀ cap : Fin m → ℝ, (∀ j, 0 < cap j) →
      ∀ S : ControlledHistoryFamily D (P.working seed), TerminalStripAt V near growth S →
      ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell),
        TerminalPrefixAt V near growth (P.working a) clock Q ∧
        CofinalRoomAdvance S Q.source N shift ∧
        ∀ i j, (Q.source.family.test i).geometry.epsilon j ≤ cap j := by
  classical
  induction chain with
  | first root =>
    obtain ⟨shift, positive, start⟩ := root.startStrip joins
      (fixed root.answer (by simp [ScheduledPrefix.answers]) root.phase)
    refine ⟨?_, root.ordinary_eq, shift, 0, positive, start⟩
    rw [root.joins, firstLeafRootRequest_joins, joins]
    ext i
    simp [Fin.lt_def, C.firstBand_zero]
  | @advance j parent hp previous siblings along ih =>
    obtain ⟨held, room, shift, old, shift0, enter⟩ := ih (fun x mem =>
      fixed x (by simp only [ScheduledPrefix.answers, Finset.mem_insert, Finset.mem_union]; exact Or.inr (Or.inl mem)))
    obtain ⟨prior, prior0, pay⟩ := scheduledEarlierAt hp held tails siblings
      (fun c hc => fixed _ (by
        simp only [ScheduledPrefix.answers, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inr (ScheduledPrefix.sibling_mem j parent ell siblings hc))) (siblings c hc).phase)
      (fun c hc => zero j c hc.2) old
    obtain ⟨step, step0, advance⟩ := along.childStrip hp held tails
      (fixed _ (by simp [ScheduledPrefix.answers]) along.phase) old prior prior0
    let level : Fin m := ⟨j.val + 1, hp⟩
    let clock := workingChildClockBound old 0 0 prior
    refine ⟨?_, along.ordinary_eq.trans room, shift + step, clock, add_nonneg shift0 step0,
      fun cap pos S state => ?_⟩
    · rw [along.joins]
      change insert j (P.working parent).retainedJoins = _
      rw [held]
      ext l
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      change (l = j ∨ l.val < j.val) ↔ l.val < j.val + 1
      constructor
      · rintro (rfl | earlier)
        · exact Nat.lt_succ_self _
        · omega
      · intro earlier
        by_cases last : l.val = j.val
        · exact Or.inl (Fin.ext last)
        · exact Or.inr (by omega)
    obtain ⟨N, Q, ready, reached, angles⟩ := enter cap pos S state
    obtain ⟨M, T, U, tail, selected, bounds⟩ := pay Q ready
    obtain ⟨J, final, prepared, _, moved, smaller⟩ := advance T selected U bounds cap pos
    have result (ν : Space m) (eq : ν = ell) (next : TerminalWorkingPrefix D level ν)
        (paid : TerminalPrefixAt V near growth (P.working along.answer) clock next)
        (path : CofinalRoomAdvance T.source next.source J step)
        (lower : ∀ i l, (next.source.family.test i).geometry.epsilon l ≤
          (T.source.family.test (i + J)).geometry.epsilon l) :
        ∃ next : TerminalWorkingPrefix D level ell,
          TerminalPrefixAt V near growth (P.working along.answer) clock next ∧
          CofinalRoomAdvance S next.source (J + (M + N)) (shift + step) ∧
          ∀ i l, (next.source.family.test i).geometry.epsilon l ≤ cap l := by
      subst ν
      refine ⟨next, paid, (reached.on_working_prefix_tail tail).trans path, fun i l => ?_⟩
      exact (lower i l).trans ((tail.testField (fun t => t.geometry.epsilon l) (i + J)).trans_le
        (angles (i + J + M) l))
    exact ⟨_, result _ (Function.update_eq_self _ _) final prepared moved smaller⟩

def ScheduledTerminalVisit.answers {K : PacketCore Tag F n b} {carrier : FamilyCarrier K}
    {P : ScheduledScalarData carrier C growth} {seed : P.Answer}
    (visit : ScheduledTerminalVisit P seed ell) : Finset P.Answer := by
  classical
  exact insert visit.finish.answer visit.chain.answers

set_option maxHeartbeats 4000000 in
theorem ScheduledTerminalVisit.placed (visit : ScheduledTerminalVisit P seed ell)
    (joins : (P.working seed).retainedJoins = ∅)
    (zero : ∀ j c, c < ell j → ZeroSubtree C.tree (PacketLabel.child j (prefixCoefficients ell j) c))
    (tails : TrackedCertificatesOnTails V near D growth)
    (fixed : ∀ x ∈ visit.answers, [] ∈ (P.working x).derivatives → FixedWindowAdvance V near D P x)
    (K : Set (ComplexSpace n)) (compact : IsCompact K)
    (room : (P.working seed).ordinary.larger ⊆ K)
    (terminal : TerminalRoomAt C (packetLastBand C) ell (ell (packetLastBand C)) K) :
    ∃ lag : ℝ, 0 ≤ lag ∧ ∀ S : ControlledHistoryFamily D (P.working seed), TerminalStripAt V near growth S →
      TerminalLeafPlacementAtWorkingCut S ell lag := by
  classical
  obtain ⟨held, same, shift, clock, shift0, enter⟩ :=
    visit.chain.reachStrip joins zero tails (fun x mem => fixed x (Finset.mem_insert_of_mem mem))
  obtain ⟨L, nonneg, read⟩ := visit.readLast tails
    (fixed _ (Finset.mem_insert_self _ _) visit.finish.phase) held K compact (same ▸ room) terminal
    (fun c hc sign => coeff_update_eq_zero_of_zeroSubtree (zero _ c hc.2) sign) clock
  let R := P.working seed
  let lag := shift + L + R.backstep
  refine ⟨lag, add_nonneg (add_nonneg shift0 nonneg) R.backstep_nonnegative, ?_⟩
  intro S state sign j z low low0 past
  let cap := fun l => low l / 2
  have pos l : 0 < cap l := half_pos (low0 l)
  obtain ⟨N, Q, ready, reached, angles⟩ := enter cap pos S state
  have late : ∀ᶠ i in atTop, (Q.source.family.test i).workingAnchor + L ≤ (z (i + N)).re := by
    filter_upwards [(tendsto_add_atTop_nat N).eventually past] with i h
    rw [reached.anchor]
    change (S.family.test (i + N)).workingAnchor - R.backstep + lag ≤ (z (i + N)).re at h
    dsimp only [lag] at h
    linarith
  have final := read Q ready cap pos (fun l _ => angles 0 l) (fun i => (z (i + N)).re) late
  have answer : TerminalReadsOn S ell (fun i => (z i).re) cap L :=
    TerminalReadsOn.of_successor reached.path reached.lift reached.room final
  exact (answer.mono_distance (show L ≤ lag by dsimp [lag]; linarith [R.backstep_nonnegative])).leafAt sign j z low

#print axioms ScheduledPrefix.reachStrip
#print axioms ScheduledTerminalVisit.placed

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
