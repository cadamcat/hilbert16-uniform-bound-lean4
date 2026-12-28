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
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SelectedScalarLaterPrecision
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalTrackedAdvance
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.Calculus.WindowWorkingChildRate
import Hilbert16.CleanRoom.Calculus.WindowWorkingEarlierNumbers
import Hilbert16.CleanRoom.Calculus.WindowWorkingPrefixNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingDonorValues
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # Advance across a band with its numerical estimates fixed

The desired child is selected after the upgrades of the earlier children.
The numbers of every step are fixed before the input family.
Source: `03-separation.tex:91–112,1236–1264,1335–1392`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "H" => (P.windowTrackedHistories service regime within)

private theorem cast_preserves_coupling_numbers {D : PacketData C} {R : PacketRequest m n k b}
    {T : ControlledHistoryFamily D R} {p : Fin m} {ell ell' : Space m} (same : ell = ell')
    (Q : UniformCoupling (D := D) T p ell) {clock rate : ℝ}
    (control : ClockValuesAtMost Q.control.far.threshold clock)
    (bounds : ClockValuesAtMost Q.coupled.bounds.threshold clock)
    (precision : rate ≤ Q.coupled.sourcePrecision) :
    let next : UniformCoupling (D := D) T p ell' := same ▸ Q
    ClockValuesAtMost next.control.far.threshold clock ∧
      ClockValuesAtMost next.coupled.bounds.threshold clock ∧ rate ≤ next.coupled.sourcePrecision := by
  cases same
  exact ⟨control, bounds, precision⟩

set_option maxHeartbeats 6500000 in
/-- Advance to the prescribed coefficient after the ordered earlier-child upgrades. -/
theorem exists_window_working_advance_at_numbers_atPower (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (answer : P.answers.Answer) (p : Fin m) (ell : Space m) (hp : p.val + 1 < m)
    (O : OrdinaryRoom n b) (clock : ℝ) (clock0 : 0 ≤ clock)
    (side power σ : ℝ) (powerLow : 2 < power) (powerHigh : power ≤ V.power) (σ0 : 0 < σ)
    (eps cap : Fin m → ℝ) (eps0 : ∀ j, 0 < eps j) (cap0 : ∀ j, 0 < cap j)
    (keptEps : ∀ j ∈ (P.answers.working answer).retainedJoins, eps j ≤ (P.answers.working answer).maximumJoinEpsilon j)
    (zero : ∀ c ∈ earlierChildSet C p ell (ell p), ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (prepare : ∀ c, (c = ell p ∨ c ∈ earlierChildSet C p ell (ell p)) → ∀ ε : ℝ, 0 < ε →
      P.answers.PreciseLaterAt answer (childRequestAt C (P.answers.working answer) p ell c 1 one_pos)
        eps (fun j => min (cap j) ε))
    (windowService : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    let D := (H).datum regime later targets probes order coherence
    let R := P.answers.working answer
    let nextBand : Fin m := ⟨p.val + 1, hp⟩
    let nextPower := power
    ∃ (next : P.answers.Answer) (shift nextClock weight rate : ℝ) (angles : Fin m → ℝ),
      0 ≤ shift ∧ 0 ≤ nextClock ∧ 0 < rate ∧ (∀ j, 0 < angles j) ∧
      (P.answers.working next).retainedJoins = insert p R.retainedJoins ∧
      (P.answers.working next).ordinary.larger ⊆ R.ordinary.larger ∧
      (∀ j, angles j ≤ (P.answers.working next).maximumJoinEpsilon j) ∧
      ∀ P₀ : TerminalWorkingPrefix D p ell,
        WindowWorkingPrefixWithNumbers V near growth O R clock side power σ eps P₀ →
        ∃ (N : ℕ) (Q : TerminalWorkingPrefix D nextBand ell),
          WindowWorkingPrefixWithNumbers V near growth O (P.answers.working next) nextClock
            weight nextPower rate angles Q ∧ CofinalRoomAdvance P₀.source Q.source N shift := by
  dsimp only
  let D := (H).datum regime later targets probes order coherence
  let R := P.answers.working answer
  obtain ⟨earlierNumbers, earlierStep⟩ :=
    exists_window_working_earlier_at_numbers_atPower (within := within) later targets probes order coherence answer p ell hp (ell p)
      O clock clock0 side power σ powerLow powerHigh σ0 eps cap eps0 cap0 keptEps zero
      (fun c hc => prepare c (Or.inr hc)) windowService backgrounds
  obtain ⟨ε, κ, earlier, ε0, κ0, earlier0, pays⟩ :=
    exists_working_child_controls_before (D := D) (ell p) earlierNumbers
  obtain ⟨δ, δ0, gap⟩ := childGapAt (C := C) p ell (ell p)
  obtain ⟨next, shift, weight, rate, shift0, refines, joins, rate0, capFits, serve⟩ :=
    exists_window_working_child_on_precise_answer_atPower (within := within) later targets probes order coherence
      answer p ell (ell p) hp O 1 one_pos side eps cap eps0 cap0 keptEps ε κ ε0 κ0 δ δ0 gap
      clock earlier earlier earlier0 σ0 (prepare (ell p) (Or.inl rfl) ε ε0) windowService backgrounds
  let W := P.answers.working next
  let nextClock := workingChildClockBound clock 0 0 earlier
  let angles' j := if j ∈ R.retainedJoins then eps j
    else min (min (W.maximumJoinEpsilon j) (eps j / 2)) (min (cap j) ε)
  have nextClock0 : 0 ≤ nextClock := clock0.trans ((le_max_left _ _).trans (le_max_left _ _))
  have angle0 (j : Fin m) : 0 < angles' j := by
    dsimp [angles']
    split
    · exact eps0 j
    · exact lt_min (lt_min (W.maximumJoinEpsilon_positive j) (half_pos (eps0 j))) (lt_min (cap0 j) ε0)
  have room : W.ordinary.larger ⊆ R.ordinary.larger := refines.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨next, shift, nextClock, weight, rate, angles', shift0, nextClock0, rate0, angle0, joins, room, capFits, ?_⟩
  intro P₀ state
  obtain ⟨N, S, U, tail, hS, hU⟩ := earlierStep P₀ state
  obtain ⟨small, smallκ, clocks⟩ := pays U hU
  obtain ⟨strip, box, tracked, contains⟩ := hS.strips
  have oldClocks c hc : ClockValuesAtMost (U c hc).far earlier :=
    fun e member clock => (le_clockValue member clock).trans ((le_max_left _ _).trans (clocks c hc))
  have leads c hc : (U c hc).lead ≤ earlier := (le_max_right _ _).trans (clocks c hc)
  obtain ⟨M, T, coupling, window, exact', cert, listedClock, after, controlClock, packetClock, _, angles,
    actualWeight, _, _, rateBound, powerEq, ownClock, _, narrowTracked, narrowHeld, rooms⟩ :=
    serve S hS.request hS.exact hS.precision_bound hS.fixed_angles hS.side_bound
      hS.control_clock hS.packet_clock hS.family_clock U oldClocks leads small smallκ
      strip box tracked contains hS.marked power powerLow powerHigh hS.power_bound
  have sameEll : Function.update ell p (ell p) = ell := Function.update_eq_self _ _
  let coupling' : UniformCoupling (D := D) T (⟨p.val + 1, hp⟩ : Fin m) ell := sameEll ▸ coupling
  let Q : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ ell := ⟨W, T, coupling', window, cert⟩
  have numeric := cast_preserves_coupling_numbers sameEll coupling controlClock packetClock rateBound
  have reached : WindowWorkingPrefixWithNumbers V near growth O W nextClock weight power rate angles' Q :=
    ⟨rfl, exact', listedClock, numeric.1, numeric.2.1, ownClock, narrowHeld,
      ⟨strip.reindex (fun i => i + M), box, narrowTracked, contains⟩,
      angles, fun i => (actualWeight i).le, fun i => (powerEq i).ge, numeric.2.2⟩
  have step : CofinalRoomAdvance S.source Q.source M shift :=
    ⟨fun i => (after i).1, fun i => (after i).2.2, fun i => (after i).2.1, rooms⟩
  have parent : CofinalRoomAdvance P₀.source S.source N 0 := by
    simpa only [Nat.add_zero] using (CofinalRoomAdvance.refl P₀.source).on_working_prefix_tail tail
  refine ⟨M + N, Q, reached, ?_⟩
  simpa only [zero_add] using parent.trans step

#print axioms exists_window_working_advance_at_numbers_atPower

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
