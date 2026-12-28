import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FirstLeafBackgroundDomains
import Hilbert16.CleanRoom.Calculus.PositiveTerminalChain
import Hilbert16.CleanRoom.Calculus.PreparedTerminalAdvanceCut
import Hilbert16.CleanRoom.Calculus.PreparedTerminalEndCut
import Hilbert16.CleanRoom.Calculus.PreparedTerminalPrefixCut
import Hilbert16.CleanRoom.Calculus.PreparedTerminalRootCut
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.CleanRoom.Calculus.TerminalRequestSchedule
import Hilbert16.CleanRoom.Calculus.TerminalTrackedCompose
import Hilbert16.CleanRoom.Calculus.TerminalTrackedLeafPlan
import Hilbert16.CleanRoom.Calculus.TerminalTrackedRead
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafItemRoom
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.Pending.ChildRequestRoomFits
import Hilbert16.Separation.Pending.TerminalRequestRoomFits
import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.TerminalRequestAt
import Hilbert16.Separation.UniformFamilies
/-! # Terminal comparison on a finite prepared chain

Source: `03-separation.tex:91–112,142–172,1065–1166,1211–1299,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.PreparedTerminalSuccessors

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} (P : PreparedTerminalSuccessors D)

set_option maxHeartbeats 8500000 in
/-- After a specified selected prefix, choose a common distance for the
remaining bands and the terminal window. -/
theorem leafAfterWorkingPrefix
    (ν : Retest.FlagExponent m)
    (zero : ∀ (p : Fin m) (a : ℝ), a < exponentCoordinates m ν p →
      ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) a))
    (K : Set (ComplexSpace n)) (compact : IsCompact K)
    (terminalRoom : TerminalRoomAt C (packetLastBand C) (exponentCoordinates m ν)
      (exponentCoordinates m ν (packetLastBand C)) K)
    (itemRoom : FirstLeafItemRoom C ν K)
    (p : Fin m) (answer : P.Answer) (clock : ℝ)
    (room : (P.request answer).ordinary.larger ⊆ K)
    (held : ∀ j ∈ (P.request answer).retainedJoins, j < p) :
    let ell := exponentCoordinates m ν
    ∃ L : ℝ, 0 ≤ L ∧ ∀ S : TerminalWorkingPrefix D p ell,
      P.WorkingPrefixAt answer clock S →
      ∀ cap : Fin m → ℝ, (∀ j, 0 < cap j) →
        (∀ i j, (S.source.family.test i).geometry.epsilon j ≤ cap j) →
      ∀ anchor : ℕ → ℝ,
        (∀ᶠ i in atTop, (S.source.family.test i).workingAnchor + L ≤ anchor i) →
      TerminalReadsOn S.source ell anchor cap L := by
  dsimp only
  let ell := exponentCoordinates m ν
  let finish (p : Fin m) (a : P.Answer) (clock L : ℝ) :=
    ∀ S : TerminalWorkingPrefix D p ell, P.WorkingPrefixAt a clock S →
      ∀ cap : Fin m → ℝ, (∀ j, 0 < cap j) → (∀ i j, (S.source.family.test i).geometry.epsilon j ≤ cap j) →
      ∀ anchor : ℕ → ℝ,
        (∀ᶠ i in atTop, (S.source.family.test i).workingAnchor + L ≤ anchor i) →
        TerminalReadsOn S.source ell anchor cap L
  have prepare : ∀ d : ℕ, ∀ p : Fin m, m - (p.val + 1) = d →
      ∀ a : P.Answer, ∀ clock : ℝ,
        (P.request a).ordinary.larger ⊆ K → (∀ j ∈ (P.request a).retainedJoins, j < p) →
      ∃ L : ℝ, 0 ≤ L ∧ finish p a clock L := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro p remain a clock room held
      let R := P.request a
      have closedRoom : closure R.ordinary.larger ⊆ K := closure_minimal room compact.isClosed
      by_cases hp : p.val + 1 < m
      · have childFits c (hc : c = ell p ∨ c ∈ earlierChildSet C p ell (ell p)) :
            OrdinaryRoomFits C R (childRequestAt C R p ell c 1 one_pos) :=
          childRequestAt_roomFits R hp ell c 1 one_pos closedRoom
            (by rcases hc with rfl | earlier; exacts [le_rfl, (Set.mem_Iio.mp earlier.2).le])
            (terminalRoom.2.2 p) (fun U hU => itemRoom.2.1 p hp c hc R 1 one_pos U hU)
        obtain ⟨a', shift, clock', shift0, clock0, joins, smaller, advance⟩ :=
          P.advanceAtWorkingCut a p ell hp clock held (fun c hc => zero p c (Set.mem_Iio.mp hc.2)) childFits
        let p' : Fin m := ⟨p.val + 1, hp⟩
        have below (j : Fin m) (hj : j ∈ (P.request a').retainedJoins) : j < p' := by
          rw [joins] at hj
          rcases Finset.mem_insert.mp hj with rfl | old
          · exact Fin.lt_def.mpr (by dsimp [p']; omega)
          · exact (held j old).trans (Fin.lt_def.mpr (by dsimp [p']; omega))
        have smallerDepth : m - (p'.val + 1) < d := by
          dsimp [p']
          omega
        obtain ⟨L, L0, read⟩ := ih _ smallerDepth p' rfl a' clock'
          (smaller.trans room) below
        refine ⟨L + shift, add_nonneg L0 shift0, ?_⟩
        intro S state cap capPos angles anchor past
        obtain ⟨N, Q, state', next, angle', _, inside⟩ := advance S state cap capPos
        have late : ∀ᶠ i in atTop, (Q.source.family.test i).workingAnchor + L ≤ anchor (i + N) := by
          filter_upwards [(tendsto_add_atTop_nat N).eventually past] with i h
          rw [(next i).2.1]
          change (S.source.family.test (i + N)).workingAnchor + (L + shift) ≤ anchor (i + N) at h
          linarith
        have terminal := read Q state' cap capPos (fun i j => (angle' i j).trans (angles (i + N) j))
          (fun i => anchor (i + N)) late
        exact (TerminalReadsOn.of_successor (fun i => (next i).1) (fun i => (next i).2.2) inside terminal).mono_distance
          (le_add_of_nonneg_right shift0)
      · have pLast : p = packetLastBand C := by
          apply Fin.ext
          have last := packetLastBand_last C
          have size := p.isLt
          omega
        subst p
        have fits : OrdinaryRoomFits C R
            (terminalRequestAt C R (packetLastBand C) ell (ell (packetLastBand C)) R.ordinary) :=
          terminalRequestAt_roomFits R ell R.ordinary closedRoom terminalRoom.1
            (terminalRoom.2.2 (packetLastBand C)) (itemRoom.2.2.1 R R.ordinary)
        obtain ⟨L, L0, terminal⟩ := P.terminalAtWorkingCut a ell K compact room terminalRoom
          (terminalRequestAt_extension R (packetLastBand C) ell held _ R.ordinary Subset.rfl Subset.rfl)
          fits clock
        refine ⟨L, L0, ?_⟩
        intro S state cap capPos angles anchor past
        exact terminal S state.request state.exact (fun c hc sign =>
            coeff_update_eq_zero_of_zeroSubtree (zero _ c (Set.mem_Iio.mp hc.2)) sign)
          state.control_clock state.family_clock state.admitted cap capPos (fun j _ => angles 0 j) anchor past
  exact prepare _ p rfl answer clock room held

set_option maxHeartbeats 6000000 in
/-- At the prepared starting answer, one distance serves the entire leaf
comparison on any exact joinless tracked family. -/
theorem leafAtWorkingCut
    (ν : Retest.FlagExponent m)
    (zero : ∀ (p : Fin m) (a : ℝ), a < exponentCoordinates m ν p →
      ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) a))
    (answer : P.Answer) (joinless : (P.request answer).retainedJoins = ∅)
    (K : Set (ComplexSpace n)) (compact : IsCompact K)
    (room : (P.request answer).ordinary.larger ⊆ K)
    (terminalRoom : TerminalRoomAt C (packetLastBand C) (exponentCoordinates m ν)
      (exponentCoordinates m ν (packetLastBand C)) K)
    (itemRoom : FirstLeafItemRoom C ν K) :
    let R := P.request answer
    let ell := exponentCoordinates m ν
    ∃ L : ℝ, 0 ≤ L ∧ ∀ S : ControlledHistoryFamily D R,
      ClockValuesAtMost S.family.threshold 0 →
      P.admits answer S →
      ∀ cap : Fin m → ℝ, (∀ j, 0 < cap j) → ∀ anchor : ℕ → ℝ,
        (∀ᶠ i in atTop, (S.family.test i).workingAnchor + L ≤ anchor i) →
        TerminalReadsOn S ell anchor cap L := by
  dsimp only
  let R := P.request answer
  let ell := exponentCoordinates m ν
  obtain ⟨a', shift, shift0, refines, joins, serve⟩ := P.rootAtWorkingCut answer ell joinless
    (fun U hu => (closure_minimal room compact.isClosed).trans (itemRoom.1 R U hu))
  let W := P.request a'
  have smaller : W.ordinary.larger ⊆ K := refines.2.2.2.2.2.2.2.2.2.2.2.2.1.trans room
  have noOld j (hj : j ∈ W.retainedJoins) : j < C.firstBand := by
    rw [show W.retainedJoins = ∅ from joins] at hj
    exact (Finset.notMem_empty j hj).elim
  obtain ⟨L, L0, read⟩ := P.leafAfterWorkingPrefix ν zero K compact terminalRoom itemRoom C.firstBand a' 0
    smaller noOld
  refine ⟨L + shift, add_nonneg L0 shift0, ?_⟩
  intro S clock₀ marked cap capPos anchor past
  obtain ⟨N, T, coupling, window, exact', cert, listedClock, after, controlClock, packetClock, _, same,
    familyClock, _, angles, laterHeld, inside⟩ :=
    serve cap capPos S clock₀ marked
  let Q : TerminalWorkingPrefix D C.firstBand ell :=
    ⟨W, T, coupling, window, cert⟩
  have state : P.WorkingPrefixAt a' 0 Q :=
    ⟨rfl, exact', listedClock, clockValuesAtMost_of_clockFree controlClock 0,
      clockValuesAtMost_of_clockFree packetClock 0, familyClock, fun _ => laterHeld⟩
  have late : ∀ᶠ i in atTop, (T.family.test i).workingAnchor + L ≤ anchor (i + N) := by
    filter_upwards [(tendsto_add_atTop_nat N).eventually past] with i h
    rw [after i]
    change (S.family.test (i + N)).workingAnchor + (L + shift) ≤ anchor (i + N) at h
    linarith
  have terminal := read Q state cap capPos angles (fun i => anchor (i + N)) late
  exact (TerminalReadsOn.of_successor (fun i => (same i).1) (fun i => (same i).2.2.1) inside terminal).mono_distance
    (le_add_of_nonneg_right shift0)

#print axioms leafAfterWorkingPrefix
#print axioms leafAtWorkingCut

end Hilbert16.CleanRoom.JointGrowth.PreparedTerminalSuccessors
