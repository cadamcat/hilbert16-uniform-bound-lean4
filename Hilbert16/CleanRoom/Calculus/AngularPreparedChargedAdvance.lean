import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargedChild
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargedDonor
import Hilbert16.CleanRoom.Calculus.AngularPreparedNumericCharges
import Hilbert16.CleanRoom.Calculus.AngularPreparedNumericChild
import Hilbert16.CleanRoom.Calculus.AngularRetainedPieceSources
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixState
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalTrackedAdvance
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # Advancing the measured coupling

Once the earlier children have been upgraded, choose the next working
answer. Its seams use the numerical rate chosen before the family, and
its original pieces retain their exact provenance.
Source: 03-separation.tex:91–112,1065–1136,1335–1427.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}

private theorem cast_preserves_child_origins {R : PacketRequest m n k b}
    {T : ControlledHistoryFamily D R} {p : Fin m} {ell ell' : Space m} (same : ell = ell')
    (Q : UniformCoupling T p ell) (r : ℝ)
    (original : (∀ i sign, r ≤ (Q.coupled.packet i sign).joinPrecision) ∧
      ∀ i sign q, let j := (Q.coupled.packet i sign).sourceBand q
        PieceSourceOrigin T.bounds i sign j ⟨j.castSucc, prefixCoefficients ell j⟩
          ((Q.coupled.packet i sign).source q) ∨
        (min (r / 2) 1) ^ 2 ≤ ((Q.coupled.packet i sign).source q).precision *
          ((Q.coupled.packet i sign).source q).costLower) :
    let next : UniformCoupling T p ell' := same ▸ Q
    (∀ i sign, r ≤ (next.coupled.packet i sign).joinPrecision) ∧
      ∀ i sign q, let j := (next.coupled.packet i sign).sourceBand q
        PieceSourceOrigin T.bounds i sign j ⟨j.castSucc, prefixCoefficients ell' j⟩
          ((next.coupled.packet i sign).source q) ∨
        (min (r / 2) 1) ^ 2 ≤ ((next.coupled.packet i sign).source q).precision *
          ((next.coupled.packet i sign).source q).costLower := by
  cases same
  exact original

private theorem cast_preserves_coupling_clocks {R : PacketRequest m n k b}
    {T : ControlledHistoryFamily D R} {p : Fin m} {ell ell' : Space m} (same : ell = ell')
    (Q : UniformCoupling T p ell) (clock : ℝ)
    (control : ClockValuesAtMost Q.control.far.threshold clock)
    (bounds : ClockValuesAtMost Q.coupled.bounds.threshold clock) :
    let next : UniformCoupling T p ell' := same ▸ Q
    ClockValuesAtMost next.control.far.threshold clock ∧ ClockValuesAtMost next.coupled.bounds.threshold clock := by
  cases same
  exact ⟨control, bounds⟩

set_option maxHeartbeats 6500000 in
/-- Advance to the prescribed coefficient after the ordered earlier-child upgrades. -/
theorem exists_preparedWorkingAdvanceWithCharges
    (P : PreparedScalarAnswers V.carrier C growth)
    (chooseNext : P.PaysPreciseSuccessorsWithCharges D near) (certify : P.CertifiesTracked D near)
    (answer : P.Answer) (p : Fin m) (ell : Space m) (hp : p.val + 1 < m)
    (O : OrdinaryRoom n b) (clock : ℝ) (clock0 : 0 ≤ clock)
    (side power parentJoin : ℝ) (powerLow : 2 < power) (powerHigh : power ≤ V.power) (parentJoin0 : 0 < parentJoin)
    (eps cap : Fin m → ℝ) (eps0 : ∀ j, 0 < eps j) (cap0 : ∀ j, 0 < cap j)
    (keptEps : ∀ j ∈ (P.working answer).retainedJoins, eps j ≤ (P.working answer).maximumJoinEpsilon j)
    (numbers : ∀ c ∈ earlierChildSet C p ell (ell p), EarlierUpgradeNumbers)
    (charge : PacketAtom C → ℝ)
    (prepare : ∀ ε : ℝ, 0 < ε → P.PreciseLaterAtWithCharges answer
      (childRequestAt C (P.working answer) p ell (ell p) 1 one_pos) eps
      (fun l => min (cap l) ε) charge) :
    let R := P.working answer
    let nextBand : Fin m := ⟨p.val + 1, hp⟩
    ∃ (next : P.Answer) (shift nextClock weight rate : ℝ) (angles : Fin m → ℝ),
      0 ≤ shift ∧ 0 ≤ nextClock ∧ 0 < rate ∧ (∀ j, 0 < angles j) ∧
      (P.working next).retainedJoins = insert p R.retainedJoins ∧
      (P.working next).ordinary.larger ⊆ R.ordinary.larger ∧
      (∀ j, angles j ≤ (P.working next).maximumJoinEpsilon j) ∧
      ∀ P₀ : TerminalWorkingPrefix D p ell,
        WindowWorkingPrefixWithCharges V near growth O R clock side power parentJoin eps P₀ →
        ∀ U : WorkingEarlierUpgrades P₀ (ell p),
        (∀ c (hc : c ∈ earlierChildSet C p ell (ell p)), (numbers c hc).PaysWorking (U c hc)) →
        ∃ (N : ℕ) (Q : TerminalWorkingPrefix D nextBand ell),
          WindowWorkingPrefixWithCharges V near growth O (P.working next) nextClock weight power rate angles Q ∧
          CofinalRoomAdvance P₀.source Q.source N shift ∧
          HasAtomSourceCharge Q.source.bounds.toUniformPacketBounds charge ∧
          ∀ i sign q,
            let j := (Q.coupling.coupled.packet i sign).sourceBand q
            PieceSourceOrigin Q.source.bounds i sign j ⟨j.castSucc, prefixCoefficients ell j⟩
              ((Q.coupling.coupled.packet i sign).source q) ∨
            (min (rate / 2) 1) ^ 2 ≤ ((Q.coupling.coupled.packet i sign).source q).precision *
              ((Q.coupling.coupled.packet i sign).source q).costLower := by
  dsimp only
  let R := P.working answer
  obtain ⟨ε, κ, earlier, ε0, κ0, earlier0, pays⟩ :=
    exists_working_child_controls_before (D := D) (ell p) numbers
  obtain ⟨δ, δ0, gap⟩ := childGapAt (C := C) p ell (ell p)
  obtain ⟨next, shift, weight, rate, shift0, refines, joins, rate0, capFits, serve⟩ :=
    exists_preparedWorkingChildWithCharges P chooseNext certify
      answer p ell (ell p) hp O 1 one_pos side eps cap eps0 cap0 keptEps ε κ ε0 κ0 δ δ0 gap
      clock earlier earlier earlier0 parentJoin0 (prepare ε ε0)
  let W := P.working next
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
  intro P₀ hS U hU
  obtain ⟨small, smallκ, clocks⟩ := pays U hU
  obtain ⟨strip, box, tracked, contains⟩ := hS.strips
  have oldClocks c hc : ClockValuesAtMost (U c hc).far earlier :=
    fun e member clock => (le_clockValue member clock).trans ((le_max_left _ _).trans (clocks c hc))
  have leads c hc : (U c hc).lead ≤ earlier := (le_max_right _ _).trans (clocks c hc)
  obtain ⟨M, T, coupling, window, exact', cert, listedClock, after, controlClock, packetClock, _, angles,
    actualWeight, _, joined, origins, powerEq, ownClock, _, narrowTracked, narrowHeld, rooms, charges⟩ :=
    serve P₀ hS.request hS.exact hS.join_bound hS.fixed_angles hS.side_bound
      hS.control_clock hS.packet_clock hS.family_clock U oldClocks leads small smallκ
      strip box tracked contains hS.marked power powerLow powerHigh hS.power_bound
  have sameEll : Function.update ell p (ell p) = ell := Function.update_eq_self _ _
  let coupling' : UniformCoupling (D := D) T (⟨p.val + 1, hp⟩ : Fin m) ell := sameEll ▸ coupling
  let Q : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ ell := ⟨W, T, coupling', window, cert⟩
  have numeric := cast_preserves_coupling_clocks sameEll coupling nextClock controlClock packetClock
  have sources := cast_preserves_child_origins sameEll coupling rate ⟨joined, origins⟩
  have reached : WindowWorkingPrefixWithCharges V near growth O W nextClock weight power rate angles' Q :=
    ⟨rfl, exact', listedClock, numeric.1, numeric.2, ownClock, narrowHeld,
      ⟨strip.reindex (fun i => i + M), box, narrowTracked, contains⟩,
      angles, fun i => (actualWeight i).le, fun i => (powerEq i).ge, sources.1⟩
  have step : CofinalRoomAdvance P₀.source Q.source M shift :=
    ⟨fun i => (after i).1, fun i => (after i).2.2, fun i => (after i).2.1, rooms⟩
  exact ⟨M, Q, reached, step, charges, sources.2⟩

#print axioms exists_preparedWorkingAdvanceWithCharges

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
