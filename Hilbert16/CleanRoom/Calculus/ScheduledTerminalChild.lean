import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PreparedTerminalEarlierCut
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalEdge
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalRead
import Hilbert16.CleanRoom.Calculus.ScheduledWindowContinuation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalPreciseWorkingChild
import Hilbert16.CleanRoom.Calculus.TerminalRootClock
import Hilbert16.CleanRoom.Calculus.TerminalTrackedAdvance
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The root and child couplings on scheduled strips

Each step fixes its displacement with the working request. Earlier
siblings pay their clock bounds before a smaller angle is requested.
The selected successor retains a cofinal tail of the actual paths.
Source: `03-separation.tex:91–112,142–172,1065–1116,1211–1255,1335–1354`,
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
  {p : Fin m} {ell : Space m} {a : P.Answer}

theorem ScheduledPhaseSelection.startStrip
    (root : ScheduledPhaseSelection P a (firstLeafRootRequest F (P.working a) ell))
    (joinless : (P.working a).retainedJoins = ∅)
    (fixed : FixedWindowAdvance V near D P root.answer) :
    ∃ shift : ℝ, 0 ≤ shift ∧
      ∀ cap : Fin m → ℝ, (∀ j, 0 < cap j) →
      ∀ S : ControlledHistoryFamily D (P.working a), TerminalStripAt V near growth S →
      ∃ (N : ℕ) (Q : TerminalWorkingPrefix D C.firstBand ell),
        TerminalPrefixAt V near growth (P.working root.answer) 0 Q ∧
        CofinalRoomAdvance S Q.source N shift ∧
        ∀ i j, (Q.source.family.test i).geometry.epsilon j ≤ cap j := by
  have none (j) : j ∉ (P.working a).retainedJoins := by simp [joinless]
  have noJoins : (P.working root.answer).retainedJoins = ∅ :=
    root.joins.trans ((firstLeafRootRequest_joins F (P.working a) ell).trans joinless)
  obtain ⟨shift, shift0, _, advance⟩ :=
    root.advanceStrip rfl (fun _ j _ h => (none j h).elim) fixed 0
  refine ⟨shift, shift0, fun cap pos S state => ?_⟩
  obtain ⟨N, next, step⟩ := advance cap pos S state
  obtain ⟨coupling, _, sameBounds, sameFar⟩ :=
    exists_uniform_root_coupling_on_bounds (D := D) (ell := ell) root.refines noJoins next step.issued.exact
  have farClock : coupling.control.far.threshold.ClockFree := sameFar.symm ▸ step.rates.clockFree
  have boundClock : coupling.coupled.bounds.threshold.ClockFree := by rw [sameBounds, ← sameFar]; exact farClock
  have window : 2 ≤ (P.working root.answer).collarWindowConstant :=
    (le_max_right (P.working a).collarWindowConstant (2 : ℝ)).trans root.paid.collar
  exact ⟨N, ⟨_, next, coupling, window, step.issued.certified⟩,
    ⟨rfl, step.issued, step.listed, clockValuesAtMost_of_clockFree farClock 0,
      clockValuesAtMost_of_clockFree boundClock 0⟩,
    CofinalRoomAdvance.of_successor N step.successor step.rooms, fun i j => step.fresh i j (none j)⟩

set_option maxHeartbeats 4500000 in
theorem ScheduledPhaseSelection.childStrip {c : ℝ}
    (child : ScheduledPhaseSelection P a (childRequestAt C (P.working a) p ell c 1 one_pos))
    (hp : p.val + 1 < m)
    (joins : (P.working a).retainedJoins = Finset.univ.filter (· < p))
    (tails : TrackedCertificatesOnTails V near D growth)
    (fixed : FixedWindowAdvance V near D P child.answer)
    (old earlier : ℝ) (earlier0 : 0 ≤ earlier) :
    ∃ shift : ℝ, 0 ≤ shift ∧
      ∀ Q : TerminalWorkingPrefix D p ell, TerminalPrefixAt V near growth (P.working a) old Q →
      ∀ U : WorkingEarlierUpgrades Q c,
        (∀ t (ht : t ∈ earlierChildSet C p ell c), max (clockValue (U t ht).far) (U t ht).lead ≤ earlier) →
      ∀ cap : Fin m → ℝ, (∀ j, 0 < cap j) →
      ∃ (N : ℕ) (T : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c)),
        let v := workingChildClockBound old 0 0 earlier
        TerminalPrefixAt V near growth (P.working child.answer) v T ∧
        (∀ h, ClockValuesAtMost (T.coupling.control.inner_proxies h).far.threshold v ∧
          (T.coupling.control.inner_proxies h).offset = 0) ∧
        CofinalRoomAdvance Q.source T.source N shift ∧
        ∀ i j, (T.source.family.test i).geometry.epsilon j ≤ (Q.source.family.test (i + N)).geometry.epsilon j := by
  classical
  let R := P.working a
  let W := P.working child.answer
  have closed (i j : Fin m) (ij : i ≤ j) (used : j ∈ R.retainedJoins) : i ∈ R.retainedJoins := by
    rw [joins] at used ⊢
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ij.trans_lt (Finset.mem_filter.mp used).2⟩
  have fresh : p ∉ R.retainedJoins := by rw [joins]; simp
  obtain ⟨shift, shift0, paid, advance⟩ := child.advanceStrip rfl closed fixed earlier
  obtain ⟨δ, δpos, δgap⟩ := childGapAt (C := C) p ell c
  refine ⟨shift, shift0, fun Q state U previous cap pos => ?_⟩
  obtain ⟨ε, epsPos, small⟩ := PreparedTerminalSuccessors.exists_working_child_epsilon U
  let precision (t : ℝ) := if ht : t ∈ earlierChildSet C p ell c then (5 / 8) * (U t ht).precision else 1
  obtain ⟨κ, kPos, kBelow⟩ := exists_pos_le_on (earlierChildSet_finite C p ell c) precision (by
    intro t ht
    simp only [precision, dite_eq_left ht]
    exact mul_pos (by norm_num) (U t ht).precision_positive)
  have payK (t : ℝ) (ht : t ∈ earlierChildSet C p ell c) : κ ≤ (5 / 8) * (U t ht).precision := by
    simpa only [precision, dite_eq_left ht] using kBelow t ht
  rcases Q with ⟨Rold, family, coupled, window, certified⟩
  have req := state.request
  dsimp only at req
  subst Rold
  let Q : TerminalWorkingPrefix D p ell := ⟨R, family, coupled, window, certified⟩
  obtain ⟨N, next, step⟩ := advance (fun j => min (cap j) ε) (fun j => lt_min (pos j) epsPos) family state.ready
  have smallAngle : next.geometry.epsilon p ≤ ε := by
    rw [← next.controls.epsilon_fixed 0 p]
    exact (step.fresh 0 p fresh).trans (min_le_right _ _)
  have back : W.backstep ≤ R.backstep + shift := by
    exact ((le_add_of_nonneg_right earlier0).trans paid).trans (le_add_of_nonneg_left R.backstep_nonnegative)
  have past t ht : W.backstep + (U t ht).lead ≤ shift :=
    (add_le_add_right ((le_max_right _ _).trans (previous t ht)) _).trans paid
  have clocks t ht : ClockValuesAtMost (U t ht).far earlier :=
    fun e he tuning => (le_clockValue he tuning).trans ((le_max_left _ _).trans (previous t ht))
  obtain ⟨coupling, collar, control, packet, proxies, _⟩ :=
    Q.couple_selected_successor c hp U ε epsPos small state.ready.exact N
      (tails family certified state.ready.tracked N) next one_pos child.refines child.extension child.joins
      smallAngle step.issued.exact step.successor back past step.expressions step.phase state.control state.packet
      (clockValuesAtMost_of_clockFree step.rates.clockFree 0) step.issued.clock clocks step.estimates.1
      next.controls.sideWeight next.controls.side_weight_bound δ δpos δgap κ kPos payK
  exact ⟨N, ⟨W, next, coupling, collar, step.issued.certified⟩,
    ⟨rfl, step.issued, step.listed, control, packet⟩, proxies,
    CofinalRoomAdvance.of_successor N step.successor step.rooms, step.angles⟩

#print axioms ScheduledPhaseSelection.startStrip
#print axioms ScheduledPhaseSelection.childStrip

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
